//! An additional vertex invariant for two-colour incidence graphs.
//!
//! Count nonidentity elations by centre and by axis. We need *all* such
//! maps for the counts to be invariant, but do not assume they generate
//! the collineation group. Ordinary refinement and search finish the job.

use super::{Graph, Labelling, ir};

struct Plane<'a> {
    g: &'a Graph,
    points: Vec<usize>,
    lines: Vec<usize>,
    // Join for two distinct points, meet for two distinct lines.
    cross: Vec<usize>,
}

impl<'a> Plane<'a> {
    fn recognise(g: &'a Graph) -> Option<Self> {
        // Bound the cost of the optional invariant independently of the
        // size of a general graph. No such restriction on the IR path.
        let k = g.adj.first()?.len();
        if !(3..=25).contains(&k) || g.len() != 2 * (k * (k - 1) + 1) {
            return None;
        }
        let lo = *g.colours.iter().min()?;
        let hi = *g.colours.iter().max()?;
        let (points, lines): (Vec<_>, Vec<_>) = (0..g.len()).partition(|&x| g.colours[x] == lo);
        if points.len() != lines.len() || lines.iter().any(|&x| g.colours[x] != hi) {
            return None;
        }
        let mut cross = vec![usize::MAX; g.len() * g.len()];
        for (x, row) in g.adj.iter().enumerate() {
            if row.len() != k || row.iter().any(|&y| g.colours[x] == g.colours[y]) {
                return None;
            }
            for &u in row {
                for &v in row {
                    if u != v {
                        let entry = &mut cross[u * g.len() + v];
                        if *entry != usize::MAX {
                            return None;
                        }
                        *entry = x;
                    }
                }
            }
        }
        // Every pair occurs exactly once by the parameter identity.
        Some(Self {
            g,
            points,
            lines,
            cross,
        })
    }

    fn join(&self, x: usize, y: usize) -> usize {
        self.cross[x * self.g.len() + y]
    }

    // Given a -> d, project x along its ray through the centre. The
    // intersection of ax with the axis is fixed, so its join with d is
    // the image of ax. Here x is off the axis and off the ray of a.
    fn project(&self, axis: usize, a: usize, d: usize, x: usize, ray: usize) -> usize {
        self.join(ray, self.join(d, self.join(axis, self.join(a, x))))
    }

    fn marks(&self) -> Vec<usize> {
        let mut marks = vec![0; self.g.len()];
        let adj = &self.g.adj;
        let mut p: Vec<_> = (0..self.g.len()).collect();
        let mut seen = vec![false; self.g.len()];
        for &c in &self.points {
            for &axis in &adj[c] {
                let mut rays = adj[c].iter().copied().filter(|&r| r != axis);
                let u = rays.next().unwrap();
                let v = rays.next().unwrap();
                let off = |r: usize| adj[r].iter().copied().filter(|&x| x != c);
                let mut choices = off(u);
                let a = choices.next().unwrap();
                let b = off(v).next().unwrap();
                // If a stays put, the projection rule first fixes v and
                // then every point. Otherwise try every possible image.
                'candidate: for d in choices {
                    let e = self.project(axis, a, d, b, v);
                    // Test the same projection constraint on the two rays
                    // before extending. The sample only rejects candidates.
                    for x in off(u).skip(1).take(3) {
                        let px = self.project(axis, b, e, x, u);
                        for y in off(v).skip(1).take(4) {
                            let py = self.project(axis, a, d, y, v);
                            if self.join(axis, self.join(x, y))
                                != self.join(axis, self.join(px, py))
                            {
                                continue 'candidate;
                            }
                        }
                    }
                    seen.fill(false);
                    for &x in &self.points {
                        p[x] = if x == c || self.join(c, x) == axis {
                            x
                        } else if self.join(c, x) == u {
                            self.project(axis, b, e, x, u)
                        } else {
                            self.project(axis, a, d, x, self.join(c, x))
                        };
                        if std::mem::replace(&mut seen[p[x]], true) {
                            continue 'candidate;
                        }
                    }
                    for &line in &self.lines {
                        let row = &adj[line];
                        let x = p[row[0]];
                        let line_image = self.join(x, p[row[1]]);
                        for &y in &row[2..] {
                            if self.join(x, p[y]) != line_image {
                                continue 'candidate;
                            }
                        }
                    }
                    marks[c] += 1;
                    marks[axis] += 1;
                }
            }
        }
        marks
    }
}

pub(super) fn solve(graph: &Graph) -> Option<Labelling> {
    let plane = Plane::recognise(graph)?;
    Some(ir::marked(graph, &plane.marks()))
}
