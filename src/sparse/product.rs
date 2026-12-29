//! Two exact factorizations. A colour-preserving graph isomorphism maps
//! connected components onto components and twin classes onto twin classes.

use super::{Graph, Labelling, inverse, ir};
use crate::order::Order;

/// Add a transposition and, when needed, a long cycle on equal blocks.
fn symmetric(
    n: usize,
    count: usize,
    generators: &mut Vec<Vec<usize>>,
    mut send: impl FnMut(&mut [usize], usize, usize),
) {
    for k in [2, count] {
        if count < 2 {
            break;
        }
        let mut p: Vec<_> = (0..n).collect();
        for i in 0..k {
            send(&mut p, i, (i + 1) % k);
        }
        generators.push(p);
        if count == 2 {
            break;
        }
    }
}

struct Piece {
    graph: Graph,
    /// Original vertices listed in the canonical order of the component.
    vertices: Vec<usize>,
    /// Component generators, in that same order.
    generators: Vec<Vec<usize>>,
}

pub(super) fn components(graph: &Graph) -> Option<Labelling> {
    let n = graph.len();
    let mut local = vec![usize::MAX; n];
    let mut pieces = Vec::new();
    let mut order = Order::one();
    for root in 0..n {
        if local[root] != usize::MAX {
            continue;
        }
        let mut nodes = vec![root];
        local[root] = 0;
        let mut head = 0;
        while let Some(&v) = nodes.get(head) {
            head += 1;
            for &x in &graph.adj[v] {
                if local[x] == usize::MAX {
                    local[x] = nodes.len();
                    nodes.push(x);
                }
            }
        }
        if nodes.len() == n {
            return None;
        }
        let subgraph = Graph {
            colours: nodes.iter().map(|&v| graph.colours[v]).collect(),
            adj: nodes
                .iter()
                .map(|&v| {
                    let mut row: Vec<_> = graph.adj[v].iter().map(|&x| local[x]).collect();
                    row.sort_unstable();
                    row
                })
                .collect(),
        };
        let lab = subgraph.connected();
        order = &order * &lab.order;
        let original = inverse(&lab.image);
        let generators = lab
            .generators
            .iter()
            .map(|p| original.iter().map(|&i| lab.image[p[i]]).collect())
            .collect();
        pieces.push(Piece {
            graph: subgraph.relabel(&lab.image).unwrap(),
            vertices: original.into_iter().map(|i| nodes[i]).collect(),
            generators,
        });
    }
    pieces.sort_unstable_by(|a, b| a.graph.cmp(&b.graph));
    let mut generators = Vec::new();
    for class in pieces.chunk_by(|x, y| x.graph == y.graph) {
        for k in 2..=class.len() {
            order *= k;
        }
        // Conjugating one component's generators by block permutations
        // recovers the independent copies on every other component.
        let first = &class[0];
        for g in &first.generators {
            let mut p: Vec<_> = (0..n).collect();
            for (&v, &i) in first.vertices.iter().zip(g) {
                p[v] = first.vertices[i];
            }
            generators.push(p);
        }
        symmetric(n, class.len(), &mut generators, |p, i, j| {
            for (&x, &y) in class[i].vertices.iter().zip(&class[j].vertices) {
                p[x] = y;
            }
        });
    }
    let mut vertices: Vec<_> = pieces.into_iter().flat_map(|p| p.vertices).collect();
    vertices.sort_by_key(|&v| graph.colours[v]);
    Some(Labelling {
        image: inverse(&vertices),
        generators,
        order,
    })
}

/// Vertices are twins if their transposition preserves the graph. They have
/// either equal open or equal closed neighbourhoods (and equal colours).
pub(super) fn twins(g: &Graph) -> Option<Labelling> {
    let n = g.len();
    let mut classes = Vec::<Vec<usize>>::new();
    let mut index = vec![usize::MAX; n];
    let mut vertices: Vec<_> = (0..n).collect();
    let mut closed = Vec::new();
    for adjacent in [false, true] {
        let rows = if adjacent {
            vertices.retain(|&v| index[v] == usize::MAX);
            closed.resize_with(n, Vec::new);
            for &v in &vertices {
                let row = &g.adj[v];
                let i = row.partition_point(|&x| x < v);
                closed[v].extend_from_slice(&row[..i]);
                closed[v].push(v);
                closed[v].extend_from_slice(&row[i..]);
            }
            &closed
        } else {
            &g.adj
        };
        let key = |&v: &usize| (g.colours[v], &rows[v]);
        vertices.sort_unstable_by_key(key);
        for class in vertices.chunk_by(|x, y| key(x) == key(y)) {
            if adjacent || class.len() > 1 {
                for &v in class {
                    index[v] = classes.len();
                }
                classes.push(class.to_vec());
            }
        }
    }
    if classes.len() == n {
        return None;
    }
    let keys: Vec<_> = classes
        .iter()
        .map(|row| {
            let v = row[0];
            (
                g.colours[v],
                row.len(),
                row.len() > 1 && g.adj[v].binary_search(&row[1]).is_ok(),
            )
        })
        .collect();
    let mut alphabet = keys.clone();
    alphabet.sort_unstable();
    alphabet.dedup();
    let quotient = Graph {
        colours: keys
            .iter()
            .map(|k| alphabet.binary_search(k).unwrap())
            .collect(),
        adj: classes
            .iter()
            .enumerate()
            .map(|(i, row)| {
                let mut others: Vec<_> = g.adj[row[0]]
                    .iter()
                    .map(|&v| index[v])
                    .filter(|&j| j != i)
                    .collect();
                others.sort_unstable();
                others.dedup();
                others
            })
            .collect(),
    };
    let lab = ir::solve(&quotient);
    let mut order = lab.order;
    let mut generators = Vec::new();
    for p in &lab.generators {
        let mut lift = vec![0; n];
        for (i, &j) in p.iter().enumerate() {
            for (&x, &y) in classes[i].iter().zip(&classes[j]) {
                lift[x] = y;
            }
        }
        generators.push(lift);
    }
    let mut seen = vec![false; classes.len()];
    for (i, row) in classes.iter().enumerate() {
        for k in 2..=row.len() {
            order *= k;
        }
        if row.len() == 1 || seen[i] {
            continue;
        }
        symmetric(n, row.len(), &mut generators, |p, x, y| p[row[x]] = row[y]);
        let mut todo = vec![i];
        seen[i] = true;
        while let Some(x) = todo.pop() {
            for p in &lab.generators {
                if !seen[p[x]] {
                    seen[p[x]] = true;
                    todo.push(p[x]);
                }
            }
        }
    }
    let vertices: Vec<_> = inverse(&lab.image)
        .into_iter()
        .flat_map(|i| classes[i].iter().copied())
        .collect();
    Some(Labelling {
        image: inverse(&vertices),
        generators,
        order,
    })
}
