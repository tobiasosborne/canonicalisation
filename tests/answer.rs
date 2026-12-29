use canonicalisation::answer::{
    Check, Convention, Exhausted, OrderEvidence, Outcome, Request, SparseAnswer, Strategy, Subject,
    Submission, Support, Word, WordError, check_sparse, open,
};
use canonicalisation::group::Permutation;
use canonicalisation::network::open::{Boundary, OpenKind, OpenNetwork, PortType};
use canonicalisation::network::{Exchange, Port, SlotGenerator, Wire};
use canonicalisation::order::Order;
use canonicalisation::sparse::{Graph, Labelling};
use canonicalisation::{Generator, Sign, coset};

fn g(p: &[usize], q: &[usize], negative: bool) -> Generator {
    Generator {
        positions: p.to_vec(),
        labels: q.to_vec(),
        negative,
    }
}

fn request(images: usize) -> Request {
    Request {
        node_budget: 1024,
        check: Some(Check::Complete {
            image_budget: images,
        }),
    }
}

fn answered<T>(outcome: Outcome<T>) -> T {
    match outcome {
        Outcome::Answer(x) => x,
        Outcome::Inconclusive(limit) => panic!("unexpected exhaustion {limit:?}"),
    }
}

#[test]
fn borrow_specialist_results_without_granting_evidence() {
    let moves = [g(&[1, 0], &[0, 1], true)];
    let solved = coset::canonicalise(&[1, 0], 2, &moves, 16).unwrap();
    let cert = coset::certify(&[1, 0], 2, &moves, 16).unwrap();
    let view = solved.canon();
    assert!(std::ptr::eq(view.representative(), solved.word()));
    assert!(std::ptr::eq(view.transporter(), solved.transporter()));
    assert!(std::ptr::eq(
        view.stabiliser_generators(),
        solved.stabiliser_generators()
    ));
    for view in [view, cert.canon()] {
        assert_eq!(view.convention(), Convention::Word);
        assert_eq!(view.coefficient().scalar(), Some(Sign::Negative));
        assert_eq!(view.evidence().checked_against(), None);
        assert_eq!(view.evidence().canonicality(), Support::Produced);
        assert_eq!(view.evidence().order(), OrderEvidence::Produced);
        let fibre = view.transports().unwrap();
        assert!(fibre.contains(&moves[0]).unwrap());
        assert!(!fibre.contains(&g(&[1, 0], &[0, 1], false)).unwrap());
        assert!(fibre.contains(&g(&[0], &[0, 1], false)).is_err());
    }
}

#[test]
fn guards_include_the_invisible_part_of_the_action() {
    let fixed = [g(&[0], &[0, 2, 1], false), g(&[0], &[0, 1, 2], true)];
    let problem = Word {
        input: &[0],
        label_count: 3,
        generators: &fixed,
    };
    let answer = answered(problem.solve(request(1)).unwrap());
    assert_eq!(answer.strategy(), Strategy::Fixed);
    let view = answer.canon();
    assert!(std::ptr::eq(view.stabiliser_generators(), &fixed[..]));
    assert_eq!(view.stabiliser_order().to_u128(), Some(4));
    assert_eq!(
        view.evidence().checked_against(),
        Some(Subject::Word(problem))
    );
    assert!(view.evidence().complete_replay());
    assert_eq!(view.coefficient().scalar(), Some(Sign::Zero));

    let flip = [g(&[1, 0], &[0, 1], true)];
    let problem = Word {
        input: &[1, 0],
        label_count: 2,
        generators: &flip,
    };
    let answer = answered(problem.solve(request(2)).unwrap());
    assert_eq!(answer.strategy(), Strategy::Involution);
    assert!(std::ptr::eq(answer.canon().transporter(), &flip[0]));
    assert_eq!(answer.canon().stabiliser_order(), Order::one());
    assert_eq!(answer.canon().coefficient().scalar(), Some(Sign::Negative));

    // Its effect on the input has period two, but the unused labels have
    // period three. The square is a hidden stabiliser generator.
    let coupled = [g(&[1, 0], &[0, 1, 3, 4, 2], true)];
    let problem = Word {
        input: &[1, 0],
        label_count: 5,
        generators: &coupled,
    };
    let answer = answered(problem.solve(request(2)).unwrap());
    assert_eq!(answer.strategy(), Strategy::Cosets);
    let view = answer.canon();
    assert_eq!(view.evidence().order(), OrderEvidence::Exact);
    assert_eq!(view.stabiliser_order().to_u128(), Some(3));
    assert!(view.transports().unwrap().contains(&coupled[0]).unwrap());
}

#[test]
fn an_untrusted_subgroup_only_certifies_what_it_exhibits() {
    let id = g(&[0, 1], &[0, 1], false);
    let moves = [g(&[1, 0], &[0, 1], true), g(&[0, 1], &[0, 1], true)];
    let problem = Word {
        input: &[1, 0],
        label_count: 2,
        generators: &moves,
    };
    let proposal = Submission {
        representative: &[0, 1],
        transporter: &moves[0],
        generators: &[],
        order: Order::one(),
        sign: Sign::Negative,
    };
    let partial = answered(problem.check(&proposal, Check::Witnesses).unwrap());
    let proof = partial.evidence();
    assert_eq!(proof.reachability(), Support::Checked);
    assert_eq!(proof.fixers(), Support::Checked);
    assert_eq!(proof.order(), OrderEvidence::LowerBound);
    assert_eq!(proof.canonicality(), Support::Claimed);
    assert_eq!(proof.completeness(), Support::Claimed);
    assert_eq!(proof.coefficient(), Support::Claimed);
    assert!(!proof.complete_replay());
    let complete = Check::Complete { image_budget: 2 };
    assert!(matches!(
        problem.check(&proposal, complete),
        Err(WordError::Coverage)
    ));
    let full = Submission {
        generators: &moves[1..],
        order: Order::from(2),
        sign: Sign::Zero,
        ..proposal
    };
    let partial = answered(problem.check(&full, Check::Witnesses).unwrap());
    assert_eq!(partial.evidence().coefficient(), Support::Checked);
    let confirmed = answered(problem.check(&full, complete).unwrap());
    assert!(confirmed.evidence().complete_replay());
    assert_eq!(confirmed.evidence().order(), OrderEvidence::Exact);
    // Replacing a proof by the same data without the odd generator of
    // the allowed group invalidates the submitted fixer.
    let other = Word {
        generators: &moves[..1],
        ..problem
    };
    assert!(matches!(
        other.check(&full, complete),
        Err(WordError::Fixer { index: 0 })
    ));
    let nonminimal = Submission {
        transporter: &id,
        representative: problem.input,
        ..full.clone()
    };
    assert!(matches!(
        problem.check(&nonminimal, complete),
        Err(WordError::Minimum)
    ));
    let bad_sign = Submission {
        sign: Sign::Positive,
        ..full.clone()
    };
    assert!(matches!(
        problem.check(&bad_sign, complete),
        Err(WordError::Sign)
    ));
    let bad_count = Submission {
        order: Order::one(),
        ..full.clone()
    };
    assert!(matches!(
        problem.check(&bad_count, complete),
        Err(WordError::Order)
    ));
    let bad_transport = Submission {
        transporter: &id,
        ..full.clone()
    };
    assert!(matches!(
        problem.check(&bad_transport, complete),
        Err(WordError::Transport)
    ));
    let invalid = g(&[2, 2], &[0, 1], false);
    let malformed = Submission {
        transporter: &invalid,
        ..full
    };
    assert!(matches!(
        problem.check(&malformed, complete),
        Err(WordError::Transport)
    ));
}

#[test]
fn exhaustion_is_explicit_and_never_waives_validation() {
    let no_nodes = Request {
        node_budget: 0,
        check: None,
    };
    let empty = Word {
        input: &[],
        label_count: 0,
        generators: &[],
    };
    assert!(matches!(
        empty.solve(no_nodes),
        Ok(Outcome::Inconclusive(Exhausted::Nodes { limit: 0 }))
    ));
    assert!(matches!(
        empty.solve(request(0)),
        Ok(Outcome::Inconclusive(Exhausted::Images { limit: 0 }))
    ));
    let invalid = Word {
        input: &[0],
        ..empty
    };
    assert!(matches!(
        invalid.solve(no_nodes),
        Err(WordError::InvalidAction(_))
    ));
    assert_eq!(
        answered(empty.solve(request(1)).unwrap())
            .canon()
            .representative(),
        &[]
    );
    let cycle = [g(&[1, 2, 0], &[0, 1, 2], false)];
    let problem = Word {
        input: &[2, 0, 1],
        label_count: 3,
        generators: &cycle,
    };
    assert!(matches!(
        problem.solve(no_nodes),
        Ok(Outcome::Inconclusive(Exhausted::Nodes { limit: 0 }))
    ));
    assert!(matches!(
        problem.solve(request(2)),
        Ok(Outcome::Inconclusive(Exhausted::Images { limit: 2 }))
    ));
    assert_eq!(
        answered(problem.solve(request(3)).unwrap())
            .canon()
            .representative(),
        &[0, 1, 2]
    );
}

#[test]
fn sparse_witnesses_cannot_claim_coverage() {
    let graph = Graph::new(vec![2, 2, 2], &[(0, 1), (1, 2)]).unwrap();
    let proposal = Labelling {
        image: vec![0, 1, 2],
        generators: Vec::new(),
        order: Order::one(),
    };
    let partial = check_sparse(&graph, &graph, &proposal).unwrap();
    assert_eq!(partial.evidence().canonicality(), Support::Claimed);
    assert_eq!(partial.evidence().completeness(), Support::Claimed);
    assert_eq!(partial.evidence().order(), OrderEvidence::LowerBound);
    assert_eq!(
        partial.evidence().checked_against(),
        Some(Subject::Sparse(&graph))
    );
    let fibre = partial.transports().unwrap();
    assert!(!fibre.contains(&[2, 1, 0]).unwrap());
    assert!(fibre.contains(&[0, 0, 0]).is_err());
    let solved = SparseAnswer::solve(&graph);
    assert!(std::ptr::eq(
        solved.canon().transporter(),
        solved.labelling().image.as_slice()
    ));
    let checked = solved.check().unwrap();
    assert_eq!(checked.stabiliser_order().to_u128(), Some(2));
    assert_eq!(checked.evidence().canonicality(), Support::Produced);
    assert_eq!(checked.evidence().order(), OrderEvidence::LowerBound);
    let t = checked.transporter();
    assert!(
        checked
            .transports()
            .unwrap()
            .contains(&[t[2], t[1], t[0]])
            .unwrap()
    );
    let corrupt = Labelling {
        order: Order::from(2),
        ..proposal.clone()
    };
    assert!(check_sparse(&graph, &graph, &corrupt).is_none());
    let wrong = Labelling {
        image: vec![1, 0, 2],
        ..proposal
    };
    assert!(check_sparse(&graph, &graph, &wrong).is_none());
}

#[test]
fn a_leg_exchange_and_an_invisible_odd_kernel_have_different_effects() {
    let kind = OpenKind {
        name: "A".into(),
        slots: vec![PortType::self_dual("x"); 2],
        slot_generators: vec![SlotGenerator {
            pushforward: vec![1, 0],
            negative: true,
        }],
        exchange: Exchange::Distinct,
    };
    let wires = [0, 1].map(|slot| Wire::External {
        port: Port::new(0, slot),
        label: slot,
    });
    let piece = OpenNetwork::new(vec![kind.clone()], &["A"], 2, &wires).unwrap();
    let free = answered(open(&piece, Boundary::Free, 16).unwrap());
    let id = Permutation::identity(2);
    let swap = Permutation::new(vec![1, 0]).unwrap();
    let view = free.canon();
    assert_eq!(view.convention(), Convention::Open(Boundary::Free));
    assert!(std::ptr::eq(view.stabiliser(), free.symmetry()));
    assert!(view.contains_transport(view.transporter()));
    assert_eq!(view.coefficient().scalar(), None);
    assert_eq!(view.coefficient().with_legs(&id), Some(Sign::Positive));
    assert_eq!(view.coefficient().with_legs(&swap), Some(Sign::Negative));
    let pinned = piece.analyse(Boundary::Pinned, 16).unwrap();
    assert_eq!(pinned.canon().coefficient().with_legs(&swap), None);
    assert!(matches!(
        open(&piece, Boundary::Free, 0),
        Ok(Outcome::Inconclusive(Exhausted::Nodes { limit: 0 }))
    ));

    let ghost = OpenKind {
        name: "G".into(),
        slots: vec![],
        slot_generators: vec![],
        exchange: Exchange::Exchangeable { negative: true },
    };
    let ghost_piece = OpenNetwork::new(vec![kind, ghost], &["A", "G", "G"], 2, &wires).unwrap();
    let analysis = ghost_piece.analyse(Boundary::Free, 32).unwrap();
    let view = analysis.canon();
    assert_eq!(view.stabiliser_order().to_u128(), Some(4));
    assert_eq!(view.stabiliser().kernel_order().to_u128(), Some(2));
    assert_eq!(view.coefficient().with_legs(&id), Some(Sign::Zero));
    assert_eq!(view.coefficient().with_legs(&swap), Some(Sign::Zero));
}

#[test]
fn fixed_alphabet_drops_only_points_fixed_by_every_generator() {
    // All of S_32 fixes this word. A dense chain on the 24,000 extra points
    // would retain one long inverse for every basic transversal.
    let input = [0; 32];
    let id = Generator {
        positions: (0..32).collect(),
        labels: (0..24_000).collect(),
        negative: false,
    };
    let mut swap = id.clone();
    swap.positions.swap(0, 1);
    let mut cycle = id.clone();
    cycle.positions.rotate_left(1);
    let mut hidden = id.clone();
    hidden.labels.swap(23_998, 23_999);
    hidden.negative = true;
    let moves = [swap, cycle, hidden];
    let order: Order = (1..=32).product();

    let word = Word {
        input: &input,
        label_count: 24_000,
        generators: &moves[..2],
    };
    let answer = answered(
        word.solve(Request {
            node_budget: 1,
            check: None,
        })
        .unwrap(),
    );
    assert_eq!(answer.strategy(), Strategy::Fixed);
    let view = answer.canon();
    assert_eq!(view.stabiliser_order(), order);
    let mut claim = view.submission();
    let check = Check::Complete { image_budget: 1 };
    assert!(
        answered(word.check(&claim, check).unwrap())
            .evidence()
            .complete_replay()
    );
    let fibre = view.transports().unwrap();
    assert!(fibre.contains(&moves[0]).unwrap());
    let mut outsider = moves[2].clone();
    outsider.negative = false;
    assert!(!fibre.contains(&outsider).unwrap());
    claim.transporter = &outsider;
    assert!(matches!(
        word.check(&claim, check),
        Err(WordError::Transport)
    ));
    claim.transporter = &id;
    claim.generators = std::slice::from_ref(&outsider);
    assert!(matches!(
        word.check(&claim, check),
        Err(WordError::Fixer { index: 0 })
    ));

    // The added generator moves only two unused labels and the sign. They
    // are now essential points even though the object orbit still has size one.
    let larger = Word {
        generators: &moves,
        ..word
    };
    let verified = answered(
        larger
            .solve(Request {
                node_budget: 1,
                check: Some(check),
            })
            .unwrap(),
    );
    let view = verified.canon();
    assert_eq!(view.coefficient().scalar(), Some(Sign::Zero));
    assert_eq!(view.stabiliser_order(), &order * &Order::from(2));
    assert_eq!(view.evidence().order(), OrderEvidence::Exact);
    let fibre = view.transports().unwrap();
    assert!(fibre.contains(&moves[2]).unwrap());
    assert!(!fibre.contains(&outsider).unwrap());
}
