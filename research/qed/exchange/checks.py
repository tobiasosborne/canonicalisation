"""Small independent checks, UV counterexamples and exact saved inputs."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

import exchange as impl
from predictions import BLIND


def momentum(n):
    path = impl.ROOT / "masters" / f"z{n}.first.json"
    values = json.loads(path.read_text())["ABAB"]["overGammaCubed"]
    return tuple(map(Q,(values["-2"]["1"],values["-1"]["1"],
                        values["0"]["1"],values["0"]["zeta3"])))


def saved():
    rows = {}
    for n,line in enumerate(Path(__file__).with_name("bare.txt").read_text().splitlines(),2):
        fields = line.split()
        row = tuple(map(Q,fields[1:]))
        if len(row)!=4 or line!=" ".join(map(str,(n,*row))):
            raise ArithmeticError(f"malformed row at n={n}")
        if n in BLIND and row!=tuple(map(Q,BLIND[n]["X"].split())):
            raise ArithmeticError(f"changed reference at n={n}")
        rows[n] = row
    if len(rows)<7:
        raise ArithmeticError("missing crossed predictions")
    return rows


def verify(rows,limit):
    expected = saved()
    if set(rows)!=set(range(2,limit+1)):
        raise ArithmeticError("incomplete range")
    for n,row in rows.items():
        if n<=3 and row!=momentum(n):
            raise ArithmeticError(f"momentum mismatch at n={n}")
        if row!=expected[n]:
            raise ArithmeticError(f"series mismatch at n={n}")


class Checks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = impl.batch(LIMIT)

    def test_exact(self):
        verify(self.rows,LIMIT)
        damaged = self.rows.copy()
        damaged[2] = tuple(v+int(i==2) for i,v in enumerate(damaged[2]))
        with self.assertRaisesRegex(ArithmeticError,"momentum"):
            verify(damaged,LIMIT)
        with self.assertRaisesRegex(ArithmeticError,"incomplete"):
            verify({},LIMIT)

    def test_phase(self):
        # Integrate D^(-2) at C^0 for the contact. On A=1 the simplex has volume 1/6.
        self.assertEqual(impl.contact(2,0,(0,0,0,0,0,0)),Q(1,6))
        edges = impl.edge_rows(4)
        inputs = [impl.source("X",n,edges,2) for n in range(3)]
        self.assertEqual([impl.reduce_phase(k,2,inputs)[0] for k in range(3)],
                         [Q(-32,21),Q(91936,11025),Q(-401504,59535)])
        with patch.object(impl,"contact",return_value=0):
            damaged = impl.crossed(2,inputs)
        self.assertEqual(damaged[:2],self.rows[2][:2])
        self.assertNotEqual(damaged[2]+4*Q(422,405),self.rows[2][2])

    def test_uv(self):
        edges = impl.edge_rows(4)
        lower = impl.lower(2,edges)
        self.assertEqual(lower,{-1:Q(16,5),0:Q(12,5),1:Q(-754,135)})
        self.assertEqual(-16*16*impl.sunset_table(2)[2][1][2]-lower[1],Q(-422,405))
        wrong = lower.copy()
        wrong[0] += 1
        with patch.object(impl,"lower",return_value=wrong):
            with self.assertRaisesRegex(ArithmeticError,"unmatched sunset"):
                impl.batch(2)
        for n in (1,2.0,True):
            with self.assertRaises(ValueError):
                impl.batch(n)

    def test_symmetry(self):
        edges = impl.edge_rows(4)
        actual = impl.source("X",2,edges,2)
        with patch.object(impl,"folded",impl.traces):
            self.assertEqual(actual,impl.source("X",2,edges,2))

    def test_faces(self):
        # Enumerate shrinking sets from the raw minors, before any folding.
        all_legs = set(range(6))
        possible = set()
        for bits in range(1,64):
            S = {i for i in all_legs if bits>>i & 1}
            degree = min(len(S-set(sel)) for _,g,sel in impl.minors("X") if g==0)
            for _,pairs in impl.spin_routes("X"):
                val = len(S)-(2+len(pairs))*degree
                for i,j,q in pairs:
                    val += min(len(S-set(sel)-{i,j})
                               for _,g,sel in impl.minors("X",(i,j)) if q or not g)
                if {0,1,2,3} <= S:
                    # At order b^4 every explicit flux or spin coefficient
                    # supplies the missing four powers.
                    val += 4
                self.assertGreaterEqual(val,0)
                if val==0:
                    possible.add(tuple(sorted(S)))
        triangles = {(0,1,4),(2,3,4),(1,2,5),(0,3,5)}
        pentads = {tuple(sorted(all_legs-{i})) for i in range(4)}
        self.assertEqual(possible,triangles|pentads)

    def test_face_model(self):
        # The support formulas assumed by Faces.lean, against the signed minors.
        def cost(orders,mark=None,phase=False):
            skip = set(mark or ())
            return min(sum(orders[i] for i in range(6) if i not in skip and i not in tree)
                       for _,g,tree in impl.minors("X",mark) if bool(g)==phase)
        wrong = Counter()
        for orders in product(range(2),repeat=6):
            a,b,c,d,u,v = orders
            cubic = min(a+b+min(c,d),c+d+min(a,b))
            self.assertEqual(cost(orders),min(u+v+min(a,b,c,d),v+min(a,b)+min(c,d),
                                              u+min(a,d)+min(b,c),cubic))
            self.assertEqual(cost(orders,phase=True),u+v+cubic)
            for i,j,r,s,x,y in [(0,1,c,d,u,v),(2,3,a,b,u,v),(1,2,d,a,v,u),
                                (0,3,b,c,v,u),(0,2,b,d,u,v),(1,3,a,c,u,v)]:
                marked = cost(orders,(i,j))
                model = min(x+y,r+s)
                if j-i!=2:
                    wrong["closing photon"] += marked!=min(model,x+min(r,s))
                    wrong["dropped term"] += marked!=model
                    model = min(model,y+min(r,s))
                self.assertEqual(marked,model)
                self.assertEqual(cost(orders,(i,j),True),x+y+min(r,s))
        # Exchanging the two photons or forgetting a tree must be visible.
        self.assertTrue(all(wrong[k] for k in ("closing photon","dropped term")))


if __name__=="__main__":
    LIMIT = 6 if "--full" in sys.argv else 2
    if "--full" in sys.argv:
        sys.argv.remove("--full")
    if "--regenerate" in sys.argv:
        LIMIT = max(saved())
        sys.argv.remove("--regenerate")
    unittest.main()
