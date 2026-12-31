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


def rank(binary,n,k,edges,split=False,mode="rational"):
    data=inputs_text(n,k)+'\n'.join(edge_text(n,k,edges))+'\n'
    values=[Q(0)]*(8 if mode=="both" else 4)
    for gap in (range(k+1) if split else [-1]):
        lines=subprocess.check_output([binary,str(gap),mode],input=data,text=True).splitlines()
        if len(lines)*4!=len(values):
            raise ArithmeticError("incomplete projection")
        for j,text in enumerate(lines):
            line=text.split()
            if len(line)!=7 or tuple(map(int,line[:3]))!=(n,k,gap):
                raise ArithmeticError("incomplete or mislabelled scalar stream")
            for i,v in enumerate(line[3:]):
                values[i+4*j]+=Q(v)
    return values


def generate(binary,indices,split=False,mode="rational"):
    indices=list(indices)
    if mode not in ("rational","zeta","both"):
        raise ValueError("invalid projection")
    if not indices or any(type(i)!=int or not 2<=i<=50 for i in indices):
        raise ValueError("expected integer orders 2..50")
    if len(set(indices))!=len(indices):
        raise ValueError("duplicate order")
    z=periods() if mode=="rational" else None
    lower=ref.sunset_table(max(indices)) if mode!="zeta" else None
    edges=ref.edge_rows(2*max(indices))
    for n in indices:
        result=[Q(0)]*(8 if mode=="both" else 4)
        for k in range(3):
            values=rank(binary,n,k,edges,split,mode)
            if any(values[::4]):
                raise ArithmeticError(f"cubic pole at n={n}, k={k}")
            for i,v in enumerate(values):
                result[i]+=v
        if mode!="rational" and any(result[-4:-1]):
            raise ArithmeticError(f"zeta pole at n={n}")
        if mode=="zeta":
            yield n,(result[-1],)
        else:
            result[3]+=lower_difference(n,edges,lower)
            yield n,(*result[1:4],z[n] if mode=="rational" else result[7])


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary",type=Path)
    cli.add_argument("indices",nargs="+",type=int)
    cli.add_argument("--split",action="store_true",help="separate the photon power differences")
    choice=cli.add_mutually_exclusive_group()
    choice.add_argument("--independent",action="store_true",help="compute both channels from the scalar streams")
    choice.add_argument("--zeta",action="store_true",help="compute only n and the multiplier of zeta(3) from the stream")
    args=cli.parse_args()
    mode="both" if args.independent else "zeta" if args.zeta else "rational"
    for n,values in generate(args.binary.resolve(),args.indices,args.split,mode):
        print(n,*values,flush=True)
