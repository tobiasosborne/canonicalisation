"""Replay the three-coordinate reduction and reject corrupted inputs."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

from checks import saved
import generate
import hundred
import simplex as sx
import stream
from exchange import edge_rows, lower, minors


class ScalarChecks(unittest.TestCase):
    def test_archive(self):
        parts=Path(__file__).with_name("hundred.parts").read_text()
        row=hundred.check(parts)
        text=(hundred.HERE.parent/"matching/streamed.csv").read_text().splitlines()[1:]
        stream={int(n):tuple(map(Q,v)) for n,*v in (t.split(",") for t in text)}
        self.assertEqual(list(stream),list(range(2,51)))
        self.assertEqual(stream[50],row[:3])
        self.assertTrue(all(stream[n]==v[:3] for n,v in saved().items()))
        hundred.check_poles(stream)
        hundred.check_poles({**saved(),50:row})
        for n in (2,35,50):
            with self.assertRaisesRegex(ArithmeticError,"pole check"):
                hundred.check_poles({n:(stream[n][0],stream[n][1]+1)})
        with self.assertRaisesRegex(ArithmeticError,"pole check"):
            hundred.check_poles({2:(Q(0),Q(0))})
        with self.assertRaisesRegex(ArithmeticError,"three ranks"):
            hundred.check(parts.split("\n",1)[1])
        rows=parts.splitlines(keepends=True)
        with self.assertRaisesRegex(ArithmeticError,"changed 100-photon"):
            hundred.check("".join(rows[:-1])+hundred.line(-Q(rows[-1])))

    def test_rows(self):
        # No access to the separately supplied periods on this path.
        with patch.object(generate,"periods",side_effect=AssertionError):
            data=dict(generate.generate(BINARY,range(2,9),mode="both"))
            z=dict(generate.generate(BINARY,[3],True,"zeta"))
        self.assertEqual(data,saved())
        self.assertEqual(z[3],data[3][-1:])
        self.assertEqual(dict(generate.generate(BINARY,[2],True))[2],data[2])

    def test_stream(self):
        rows=[" ".join(map(str,(n,*v)))+"\n" for n,v in generate.generate(BINARY,[2,3,4])]
        with patch("builtins.print"):
            stream.compare(rows,["2","3","4"])
            changed=rows[:2]+[rows[2].replace(" ","  ",1)]
            for lines,orders in ((rows,["2","3"]),(rows[:2],["2","3","4"]),
                                 (rows[1:],["2","3","4"]),(changed,["2","3","4"])):
                with self.assertRaises(ArithmeticError):
                    stream.compare(lines,orders)
        self.assertEqual(stream.stored()["50"]+"\n",
                         Path(__file__).with_name("hundred.txt").read_text())

    def test_lower(self):
        edges=edge_rows(6)
        for n in (2,3):
            old=lower(n,edges)
            self.assertEqual(sx.fast_lower(n,edges),[old[i] for i in (-1,0,1)])

    def test_malformed(self):
        data=sx.inputs_text(2,0)
        broken=data.splitlines()
        broken[1]="0 0 0"
        for text,reason in [("\n".join(broken)+"\n","vertex normalisation"),
                            (data,"missing regulator rows"),(data+"1 0\nx\n","trailing data")]:
            child=subprocess.run([BINARY],input=text,text=True,capture_output=True)
            self.assertNotEqual(child.returncode,0)
            self.assertIn(reason,child.stderr)
        for values in ([2,2],[True],[51]):
            with self.assertRaises(ValueError):
                list(generate.generate(BINARY,values))

    def test_finite_mutation(self):
        expected=saved()[2]
        orig=sx.mass
        def damaged(n,k):
            scale,row=orig(n,k)
            if k==0:
                row[-1]+=scale
            return scale,row
        with patch.object(sx,"mass",damaged):
            row=dict(generate.generate(BINARY,[2],mode="both"))[2]
        # The unit crossed integral has zero rational projection and
        # residue 2 zeta(3). The changed seed therefore moves only zeta.
        self.assertEqual(row[:3],expected[:3])
        self.assertEqual(row[3]-expected[3],-32*6*3*2)
        original_lower=sx.fast_lower
        def damaged_lower(n,edges):
            values=original_lower(n,edges)
            values[2]+=1
            return values
        with patch.object(sx,"fast_lower",damaged_lower):
            row=dict(generate.generate(BINARY,[2],mode="both"))[2]
        self.assertEqual(row[:2],expected[:2])
        self.assertEqual(row[2]-expected[2],4)
        self.assertEqual(row[3],expected[3])

    def test_face_bound(self):
        # Clipping each exponent at 4 preserves every predicate below.
        for k in range(3):
            for p in range(k+1):
                for q in range(p,k+1):
                    for bits in range(1,63):
                        S={i for i in range(6) if bits>>i & 1}
                        if {0,1,2,3} <= S:
                            continue
                        loop=min(len(S-set(sel)) for _,g,sel in minors("X") if not g)
                        val=len(S)+(k-p)*(4 in S)+(k-q)*(5 in S)-(k+2)*loop
                        if val>0:
                            continue
                        for i,j,l in product(range(5),repeat=3):
                            if (i<p or l<q or i+j<q or j+l<p or
                                min(i+j,i+l,j+l)<p+q):
                                continue
                            if p==q==2 and min(i,j,l)==0:
                                continue
                            power=val+sum((0,i,j,l)[a] for a in S if a<4)
                            self.assertGreater(power,0,(S,k,p,q,i,j,l))

    def test_vertex(self):
        # Direct truncated power times inverse at the simplex vertex.
        n=8
        one=[Q(1)]+[Q(0)]*n
        atanh=[Q(1,2*i+1) for i in range(n+1)]
        for k in range(3):
            scale,row=sx.mass(n,k)
            v=[Q(c,scale) for c in row]
            for _ in range(2*n-k):
                v=sx.truncated(v,atanh,n+1)
            self.assertEqual(v,one)


if __name__=="__main__":
    BINARY=Path(sys.argv.pop(1)).resolve()
    unittest.main()
