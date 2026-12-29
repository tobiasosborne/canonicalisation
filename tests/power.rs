use canonicalisation::Sign;
use canonicalisation::coset;
use canonicalisation::power::{Fixer, Power};
use canonicalisation::protocol::parse_action;

#[test]
fn repeated_contraction_keeps_the_local_generators_and_all_exchanges() {
    let a = parse_action(include_str!("../examples/contraction.action")).unwrap();
    let base = coset::certify(&a.word, a.label_count, &a.generators, 100).unwrap();
    let power = Power::new(&base, 250_000, false);
    assert_eq!(power.representative(), (250_000, [0, 1, 0, 1].as_slice()));
    assert_eq!(power.transporter(), (250_000, base.transporter()));
    assert_eq!(power.group_order().to_string(), "8^250000 * 250000!");
    assert_eq!(power.stabiliser_order().to_string(), "2^250000 * 250000!");
    let generator = &base.stabiliser_generators()[0];
    assert_eq!(
        power.local(249_999, 0),
        Some(Fixer::Local {
            at: 249_999,
            generator
        })
    );
    assert_eq!(power.local(250_000, 0), None);
    assert_eq!(power.local(0, usize::MAX), None);
    assert_eq!(power.odd_fixer(), None);
    assert_eq!(power.swap(1, 1), None);
    assert_eq!(power.swap(250_000, 0), None);
    let exterior = Power::new(&base, 250_000, true);
    assert_eq!(exterior.sign(), Sign::Zero);
    assert_eq!(
        exterior.odd_fixer(),
        Some(Fixer::Swap {
            first: 0,
            second: 1,
            negative: true
        })
    );
}

#[test]
fn a_local_odd_fixer_needs_at_least_one_occurrence() {
    let a = parse_action("action-v1 0 0 1 -").unwrap();
    let base = coset::certify(&a.word, a.label_count, &a.generators, 10).unwrap();
    let empty = Power::new(&base, 0, true);
    assert_eq!(empty.sign(), Sign::Positive);
    assert_eq!(empty.odd_fixer(), None);
    let nonempty = Power::new(&base, usize::MAX, false);
    assert_eq!(nonempty.sign(), Sign::Zero);
    let Some(Fixer::Local { at: 0, generator }) = nonempty.odd_fixer() else {
        panic!("missing local sign change");
    };
    assert!(generator.negative);
}
