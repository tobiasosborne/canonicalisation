"""One exact raw X row per requested order, using the scalar stream."""
import argparse
import csv
from fractions import Fraction as Q
from pathlib import Path
import subprocess

from simplex import edge_text, inputs_text, lower_difference, ref

HERE = Path(__file__).resolve().parent


def periods():
    """Only zeta3 is read from the separate projected calculation."""
    values = {}
    with (HERE.parent/"crossed/coefficients.csv").open() as f:
        for i,row in enumerate(csv.DictReader(f),2):
            n=int(row["n"])
            s=Q(row["X_zeta3"])
            if n!=i or 8*Q(row["G_lead"])+7*Q(row["B_lead"])!=s:
                raise ArithmeticError(f"inconsistent period at order {n}")
            values[n]=s
    return values


def rank(binary,n,k,edges,split=False):
    data=inputs_text(n,k)+'\n'.join(edge_text(n,k,edges))+'\n'
    values=[Q(0)]*4
    for gap in (range(k+1) if split else [-1]):
        line=subprocess.check_output([binary,str(gap)],input=data,text=True).split()
        if len(line)!=7 or tuple(map(int,line[:3]))!=(n,k,gap):
            raise ArithmeticError("incomplete or mislabelled scalar stream")
        for i,v in enumerate(line[3:]):
            values[i]+=Q(v)
    return values


def generate(binary,indices,split=False):
    indices=list(indices)
    z=periods()
    if not indices or any(type(i)!=int or i not in z for i in indices):
        raise ValueError(f"expected integer orders 2..{max(z)}")
    if len(set(indices))!=len(indices):
        raise ValueError("duplicate order")
    lower=ref.sunset_table(max(indices))
    edges=ref.edge_rows(2*max(indices))
    for n in indices:
        result=[Q(0)]*4
        for k in range(3):
            values=rank(binary,n,k,edges,split)
            if values[0]:
                raise ArithmeticError(f"cubic pole at n={n}, k={k}")
            for i,v in enumerate(values):
                result[i]+=v
        result[3]+=lower_difference(n,edges,lower)
        yield n,(*result[1:],z[n])


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary",type=Path)
    cli.add_argument("indices",nargs="+",type=int)
    cli.add_argument("--split",action="store_true",help="separate the photon power differences")
    args=cli.parse_args()
    for n,values in generate(args.binary.resolve(),args.indices,args.split):
        print(n,*values,flush=True)
