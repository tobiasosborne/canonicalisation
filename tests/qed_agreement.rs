//! Compare two independent algorithms by closed-loop number, including
//! all reducible sectors. Neither is used to populate the other.

use canonicalisation::order::Order;
use canonicalisation::qed::{Filter, Process};
use canonicalisation::qed_counts::{Boundary, LoopRule, counts_by_closed_loops};

#[test]
fn series_and_first_contact_agree() {
    for (f, p, depth) in [
        (0, 1, 4),
        (0, 2, 4),
        (0, 3, 4),
        (0, 6, 3),
        (1, 0, 4),
        (1, 1, 4),
        (1, 2, 4),
        (1, 5, 3),
        (2, 0, 3),
        (2, 3, 3),
        (3, 1, 2),
        (4, 0, 1),
    ] {
        let boundary = Boundary {
            fermion_lines: f,
            photons: p,
        };
        for (rule, filter) in [
            (LoopRule::All, Filter::ALL),
            (LoopRule::Furry, Filter::FURRY),
        ] {
            let analytic = counts_by_closed_loops(boundary, rule, depth).unwrap();
            for l in 0..=depth {
                let process = Process::new(f, p, l);
                let explicit = process.census(filter).unwrap();
                for (proper, rows) in [(false, analytic.connected()), (true, analytic.proper())] {
                    let mut histogram = vec![Order::zero(); rows[l].len()];
                    for (sector, mass) in explicit.rows() {
                        assert_eq!(sector.order, 1);
                        if !proper || sector.one_pi {
                            histogram[sector.cycles.len()] += &mass.total();
                        }
                    }
                    assert_eq!(histogram, rows[l], "{process:?} {rule:?} proper={proper}");
                }
            }
        }
    }
}

#[test]
fn high_orders_without_label_expansion() {
    let boundary = Boundary {
        fermion_lines: 1,
        photons: 2,
    };
    let analytic = counts_by_closed_loops(boundary, LoopRule::All, 9).unwrap();
    for (l, expected) in [
        (6, 4109160_u64),
        (7, 90456912),
        (8, 2137892400),
        (9, 54109705824),
    ] {
        let mut total = Order::zero();
        for n in &analytic.proper()[l] {
            total += n;
        }
        assert_eq!(total, expected.into());
    }
    assert_eq!(
        Process::new(1, 2, 6)
            .census(Filter::ONE_PI)
            .unwrap()
            .total(),
        4109160.into()
    );
}
