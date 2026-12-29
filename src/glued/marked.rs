//! Restrict a full flag group to one ordered cut. Only vertex permutations
//! move the cut. The whole edge kernel survives unchanged.

use super::{inverse, piece};
use crate::group::{Permutation, StabilizerChain};

pub(super) fn vertices(g: &[usize]) -> Vec<usize> {
    g.chunks_exact(4).map(|row| row[0] / 4).collect()
}

fn push(mask: usize, p: &[usize]) -> usize {
    let mut image = 0;
    for (i, &j) in p.iter().enumerate() {
        image |= ((mask >> i) & 1) << j;
    }
    image
}

/// Generator coordinates here are those of the canonical topology.
pub(super) fn restrict(
    mates: &[usize],
    generators: &[Vec<usize>],
    cut: usize,
) -> (u128, Vec<Vec<usize>>) {
    let n = mates.len() / 4;
    let id: Vec<_> = (0..n).collect();
    let mut kernel = Vec::new();
    let mut moves = Vec::new();
    for g in generators {
        let p = vertices(g);
        if p == id {
            kernel.push(g.clone());
        } else {
            moves.push(p);
        }
    }
    if moves.iter().all(|p| push(cut, p) == cut) {
        return (1, generators.to_vec());
    }
    // A transversal of the orbit of this colouring. Nothing here scales
    // with the number of flag permutations or of labelled pairings.
    let mut seen = vec![usize::MAX; 1 << n];
    let mut states = vec![(cut, id.clone(), id.clone())];
    seen[cut] = 0;
    let mut head = 0;
    let mut schreier = Vec::new();
    while head < states.len() {
        for p in &moves {
            let image = push(states[head].0, p);
            let via = states[head].1.iter().map(|&v| p[v]);
            if seen[image] == usize::MAX {
                seen[image] = states.len();
                let forward: Vec<_> = via.collect();
                let back = inverse(&forward);
                states.push((image, forward, back));
            } else {
                let back = &states[seen[image]].2;
                let loop_at_cut: Vec<_> = via.map(|v| back[v]).collect();
                if loop_at_cut != id {
                    schreier.push(Permutation::new(loop_at_cut).expect("permutation product"));
                }
            }
        }
        head += 1;
    }
    // Keep a strong generating set for replay. Any lift of a vertex
    // generator suffices once the edge kernel is included.
    let chain = StabilizerChain::build(n, &schreier).expect("common degree");
    kernel.extend(
        chain
            .strong_generators()
            .map(|p| piece::lift(mates, p.images())),
    );
    (states.len() as u128, kernel)
}
