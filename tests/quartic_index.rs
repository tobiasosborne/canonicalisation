use canonicalisation::quartic::{Atlas, AtlasReader, Key, Position, Topology, sample_rank, visit};
use std::cmp::Reverse;
use std::io::Cursor;

#[test]
fn ranked_order_and_all_inverse_laws() {
    for n in 0..=if cfg!(debug_assertions) { 5 } else { 7 } {
        // Sort uncompressed triangles, solve each block by frequency traversal.
        let mut original = Vec::new();
        visit(n, |g| {
            original.push(Reverse(g.triangle().collect::<Vec<_>>()))
        })
        .unwrap();
        original.sort_unstable();
        let atlas = Atlas::build(n).unwrap();
        assert_eq!(atlas.degree(), n);
        assert_eq!(atlas.len(), original.len());
        let mut file = vec![];
        atlas.write(&mut file).unwrap();
        assert_eq!(file.len(), 9 + (n + 4) * atlas.len());
        let checked = Atlas::verify(file.as_slice()).unwrap();
        assert!(atlas.entries().eq(checked.entries()));
        let mut reader = AtlasReader::open_trusted(Cursor::new(&file)).unwrap();
        assert_eq!(reader.len(), atlas.len());
        assert_eq!(reader.dimension(), atlas.dimension());
        let mut first = 0;
        for (i, (key, range)) in atlas.entries().enumerate() {
            assert_eq!(key.as_bytes().len(), n);
            assert_eq!(Key::from_bytes(key.as_bytes()).unwrap(), key);
            let graph = Topology::from_triangle(n, &original[i].0).unwrap();
            assert_eq!(graph.key(), key);
            assert_eq!(atlas.rank(key), Some(i));
            assert_eq!(atlas.entry(i), Some((key, range.clone())));
            assert_eq!(reader.rank(key).unwrap(), Some(i));
            let (g, r) = reader.entry(i).unwrap().unwrap();
            assert_eq!(g.mates(), graph.mates());
            assert_eq!(r, range);
            assert_eq!(g.symmetry_factor().numerator, 1);
            assert_eq!(g.symmetry_factor().denominator as u128, graph.flag_order());
            let basis = graph.curvature_basis();
            assert_eq!(range, first..first + basis.dimension());
            first = range.end;
            for (local, rank) in range.enumerate() {
                let position = Position { key, local };
                assert_eq!(atlas.position(rank), Some(position));
                assert_eq!(reader.position(rank).unwrap(), Some(position));
                assert_eq!(reader.basis_rank(position).unwrap(), Some(rank));
                assert_eq!(atlas.basis_rank(position), Some(rank));
                assert_eq!(position.resolve().unwrap().1, basis.elements()[local]);
                let (g, j, e) = reader.basis(rank).unwrap().unwrap();
                assert_eq!(g.key(), key);
                assert_eq!(j, local);
                assert_eq!(e, basis.elements()[local]);
            }
            assert!(
                atlas
                    .basis_rank(Position {
                        key,
                        local: basis.dimension()
                    })
                    .is_none()
            );
            assert!(
                atlas
                    .basis_rank(Position {
                        key,
                        local: usize::MAX
                    })
                    .is_none()
            );
        }
        assert_eq!(first, atlas.dimension());
        assert!(atlas.entry(atlas.len()).is_none());
        assert!(atlas.position(first).is_none());
        assert!(reader.entry(atlas.len()).unwrap().is_none());
        assert!(reader.basis(first).unwrap().is_none());
        let other = Key::from_bytes(if n > 0 { &[] } else { &[0] }).unwrap();
        assert!(atlas.rank(other).is_none());
        assert!(reader.rank(other).unwrap().is_none());
    }
}

#[test]
fn all_degree_two_byte_strings_have_exactly_three_valid_keys() {
    let keys: Vec<_> = (0..=u16::MAX)
        .filter_map(|x| Key::from_bytes(&x.to_be_bytes()).ok())
        .map(|k| k.as_bytes().to_vec())
        .collect();
    assert_eq!(keys, [vec![0, 0x11], vec![1, 0x11], vec![0x11, 0x11]]);
    assert!(Key::from_bytes(&[0; 13]).is_err());
    assert!(Atlas::build(13).is_err());
}

#[test]
fn every_bit_of_the_small_directory_is_checked() {
    let mut file = Vec::new();
    Atlas::build(3).unwrap().write(&mut file).unwrap();
    // Exclude the degree byte, as changing it can request a large atlas.
    for i in (0..file.len()).filter(|&i| i != 8) {
        for j in 0..8 {
            file[i] ^= 1 << j;
            assert!(Atlas::verify(file.as_slice()).is_err());
            file[i] ^= 1 << j;
        }
    }
    assert!(Atlas::verify(&file[..file.len() - 1]).is_err());
    file.push(0);
    assert!(Atlas::verify(file.as_slice()).is_err());
    assert!(AtlasReader::open_trusted(Cursor::new(&file)).is_err());
    file.pop();
    file[8] = 13;
    assert!(Atlas::verify(file.as_slice()).is_err());
    file[8] = 3;
    // A forged interior offset with the same final dimension.
    file[12] ^= 1;
    let mut reader = AtlasReader::open_trusted(Cursor::new(&file)).unwrap();
    assert!(reader.entry(0).is_err());
    assert!(Atlas::verify(file.as_slice()).is_err());
}

#[test]
fn sampling_cuts_off_exactly_the_incomplete_residue_block() {
    assert_eq!(sample_rank(0, 100), None);
    for m in 1..=503 {
        let start = ((1u128 << 64) % m as u128) as u64;
        for word in 0..start {
            assert_eq!(sample_rank(m, word), None);
        }
        let mut histogram = vec![0; m];
        for word in start..start + 3 * m as u64 {
            histogram[sample_rank(m, word).unwrap()] += 1;
        }
        assert_eq!(histogram, vec![3; m]);
        assert_eq!(sample_rank(m, u64::MAX), Some(m - 1));
    }
}

#[test]
fn extreme_degree_twelve_blocks() {
    // At twelve disjoint double loops the full flag stabiliser exceeds u64.
    let loops = Key::from_bytes(&std::array::from_fn::<_, 12, _>(|i| 17 * i as u8))
        .unwrap()
        .topology();
    assert_eq!(loops.components(), 12);
    assert_eq!(loops.flag_order(), 8u128.pow(12) * 479_001_600);
    assert!(loops.flag_order() > u128::from(u64::MAX));
    assert_eq!(
        loops.symmetry_factor().denominator as u128,
        loops.flag_order()
    );
    assert_eq!(loops.curvature_dimension(), 1);
    assert_eq!(loops.curvature_basis().ordinary_masks(), [4095]);

    // Diagram 2,895,469 has no flag symmetry. Its 4,096 binary words
    // are a tensor product basis before any graph action.
    let key = Key::from_bytes(&[
        0x12, 0x34, 0x23, 0x53, 0x67, 0x56, 0x87, 0x98, 0xaa, 0xb9, 0xba, 0xbb,
    ])
    .unwrap();
    let graph = key.topology();
    assert_eq!(graph.flag_order(), 1);
    assert!(graph.flag_generators().is_empty());
    assert_eq!(graph.curvature_dimension(), 4096);
    let b = graph.curvature_basis();
    assert_eq!(b.dimension(), 4096);
    assert!(Position { key, local: 4095 }.resolve().is_some());
    assert!(Position { key, local: 4096 }.resolve().is_none());
    if !cfg!(debug_assertions) {
        let ordinary = b.ordinary_basis();
        assert!(ordinary.masks().iter().copied().eq(0..4096));
        // At every vertex e₂ = −e₀ − e₁, and the twelve minus signs cancel.
        let coefficients = ordinary.coordinates(&[2; 12]).unwrap().unwrap();
        assert_eq!(coefficients.len(), 4096);
        assert!(
            coefficients
                .iter()
                .all(|q| q.numerator == 1 && q.denominator == 1)
        );
    }
}
