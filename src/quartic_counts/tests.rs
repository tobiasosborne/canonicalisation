use super::*;

fn strings(values: &[Natural]) -> Vec<String> {
    values.iter().map(Natural::to_string).collect()
}

#[test]
fn engine_agrees_with_class_sum() {
    for vertex in [
        Vertex::SCALAR,
        Vertex::RIEMANN,
        Vertex::SCALAR.without_loops(),
        Vertex::WEYL,
    ] {
        let result = counts(&vertex, 9).unwrap();
        let expected: Vec<Natural> = (0..=9).map(|n| count_by_classes(&vertex, n)).collect();
        assert_eq!(strings(result.all()), strings(&expected), "{vertex:?}");
        println!(
            "{:?}\n{:?}",
            strings(result.all()),
            strings(result.connected())
        );
    }
}
