"""Independent moments via rotations of a random four-plane and a two-sphere.

Only three external vector labels are used, so every projected four-volume
vanishes. No delta-pairing expansion or orbit coefficients are used here.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations


def pair(i,j):
    return (i,j) if i<=j else (j,i)


def dots(*items):
    return tuple(sorted(items))


@cache
def pairings(labels):
    if not labels:
        return ((),)
    out = set()
    for j in range(1,len(labels)):
        if j>1 and labels[j]==labels[j-1]:
            continue
        for rest in pairings(labels[1:j]+labels[j+1:]):
            out.add(dots((labels[0],labels[j]),*rest))
    return tuple(sorted(out))


def solve(matrix):
    """Gaussian elimination of an exact augmented system."""
    for i in range(len(matrix)):
        pivot = next(j for j in range(i,len(matrix)) if matrix[j][i])
        matrix[i],matrix[pivot] = matrix[pivot],matrix[i]
        scale = matrix[i][i]
        matrix[i] = [Q(x,scale) for x in matrix[i]]
        for j,row in enumerate(matrix):
            if j!=i and row[i]:
                matrix[j] = [x-row[i]*y for x,y in zip(row,matrix[i])]
    return [row[-1] for row in matrix]


class Rotations:
    def __init__(self,d,gram):
        self.d = d
        self.gram = gram
        self.moments = {():Q(1)}

    def projected(self,edges):
        if edges not in self.moments:
            labels = tuple(sorted(x for e in edges for x in e))
            basis = pairings(labels)
            matrix = []
            for product in basis:
                row = defaultdict(int)
                row[product] = self.d*len(product)
                rhs = Q(0)
                for t,e in enumerate(product):
                    rest = product[:t]+product[t+1:]
                    rhs += 4*self.gram[e]*self.projected(rest)
                for t,u in combinations(range(len(product)),2):
                    i,j = product[t]
                    k,l = product[u]
                    rest = product[:t]+product[t+1:u]+product[u+1:]
                    for a,b in ((pair(i,k),pair(j,l)),(pair(i,l),pair(j,k))):
                        row[dots(a,b,*rest)] += 2
                        rhs += self.gram[a]*self.projected(dots(b,*rest))
                        rhs += self.gram[b]*self.projected(dots(a,*rest))
                matrix.append([row[k] for k in basis]+[rhs])
            self.moments.update(zip(basis,solve(matrix)))
        return self.moments[edges]

    @cache
    def conditional(self,js,ps):
        if not js:
            return self.projected(ps)
        (i,j),rest = js[0],js[1:]
        value = Q(0)
        for t,(k,l) in enumerate(rest):
            left = rest[:t]+rest[t+1:]
            value += self.conditional(left,dots(pair(i,k),pair(j,l),*ps))
            value -= self.conditional(left,dots(pair(i,l),pair(j,k),*ps))
        return value/(len(js)+1)

    def evaluate(self,marked):
        js = tuple((i,j) for i,j,h in marked if h==1)
        ps = tuple((i,j) for i,j,h in marked if h==2)
        return (-1)**len(ps)*self.conditional(js,ps)
