use canonicalisation::crossed::models::*;
use canonicalisation::crossed::*;

#[test]
fn all_choices() {
    for signs in Signs::all() {
        let r = toric_duality(signs).verify();
        assert!(r.holds(), "{signs:?}\n{r}");
        println!("{r}");
    }
    for w in 0..4 {
        for t in [false, true] {
            let r = toric_unpermuted(w, t).unwrap().verify();
            assert!(r.holds(), "{w} {t}\n{r}");
        }
    }
    for t in [false, true] {
        let r = order_two_layer(t).verify();
        assert!(r.holds(), "{t}\n{r}");
    }
}
