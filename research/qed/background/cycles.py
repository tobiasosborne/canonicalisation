"""Small normal equations from two partial contractions, with open-path recursion.

Independent of the full Gram matrix in angular.py. A cycle lists the lengths of
the J chains between successive delta edges. A length-two chain is J² = -P.
"""

from collections import defaultdict
from functools import cache, lru_cache
from math import gcd
from itertools import permutations

from angular import cancel, determinant, divide, plus, scale, times


def partitions(n, least=2):
    if n==0:
        yield ()
    for k in range(least,n+1,2):
        for rest in partitions(n-k,k):
            yield (k,)+rest


def diagram(cycles):
    """Expand positively directed cycles into a list of colors and delta mates."""
    colors, mate = [], []
    for cycle in cycles:
        start = len(mate)
        for h in cycle:
            colors.append(h)
            i = len(mate)
            mate.extend((i-1,i+2))
        mate[start],mate[-1] = len(mate)-1,start
    return colors,mate


def open_pair(mate,i):
    a,b = i,mate[i]
    mate[a]=mate[b]=-1
    return a,b


def restore(mate, pair):
    """Find all matchings that give mate when pair is contracted."""
    i,j = pair
    out = mate.copy()
    out[i],out[j] = j,i
    yield 1,out
    for a,b in enumerate(mate):
        if b>=0:
            out=mate.copy()
            out[i],out[a],out[j],out[b] = a,i,b,j
            yield 0,out


@cache
def necklace(word):
    forward = min(word[i:]+word[:i] for i in range(len(word)))
    rev = word[::-1]
    backward = min(rev[i:]+rev[:i] for i in range(len(word)))
    sign = (-1)**sum(word)
    if forward==backward and sign<0:
        return 0,()
    return (sign,backward) if backward<forward else (1,forward)


def classify(colors,mate):
    seen, cycles, sign = set(), [], 1
    for i in range(len(mate)):
        if i in seen:
            continue
        j, word = i, []
        while j not in seen:
            h = colors[j//2]
            word.append(h)
            if j%2:
                sign *= (-1)**h
            seen.update((j,j^1))
            j = mate[j^1]
        s, cycle = necklace(tuple(word))
        if not s:
            return 0,()
        sign *= s
        cycles.append(cycle)
    return sign,tuple(sorted(cycles))


def primitive(p):
    if not p:
        return p
    c = gcd(*p)*(1 if p[-1]>0 else -1)
    return tuple(x//c for x in p)


def poly_gcd(a,b):
    while b:
        while a and len(a)>=len(b):
            a = plus(scale(a,b[-1]),(0,)*(len(a)-len(b))+scale(b,-a[-1]))
            a = primitive(a)
        a,b = b,a
    return primitive(a)


@cache
def system(n,rank=4):
    if not n:
        return (1,),{():(1,)}
    smaller, coeff = system(n-2,rank)
    shapes = list(partitions(n))
    matrix, rhs = [], []
    for shape in shapes:
        # Remove J² in a 2-cycle or collapse J³ along a longer cycle.
        colors,mate = diagram([(1,)*k for k in shape])
        a = open_pair(mate,1)
        b = open_pair(mate,3)
        row = defaultdict(tuple)
        for loops1,partial in restore(mate,a):
            for loops2,full in restore(partial,b):
                sign,cycles = classify(colors,full)
                if sign:
                    key = tuple(map(len,cycles))
                    row[key] = plus(row[key],(0,)*(loops1+loops2)+(sign,))
        matrix.append([row[k] for k in shapes])
        k = shape[0]
        if k==2:
            rhs.append(scale(coeff[shape[1:]],-rank))
        else:
            rhs.append(scale(coeff[(k-2,)+shape[1:]],-1))
    den = times(determinant(matrix),smaller)
    if not den:
        raise ArithmeticError('singular two-contraction system')
    nums = [determinant([row[:j]+[r]+row[j+1:] for row,r in zip(matrix,rhs)])
            for j in range(len(shapes))]
    nums,den = cancel(nums,den,n)
    common = den
    for p in nums:
        common = poly_gcd(common,p)
    return divide(den,common),{s:divide(p,common) for s,p in zip(shapes,nums)}


@cache
def mixed(cycles,rank=4):
    """Uncontract one internal edge of J², using the same denominator throughout."""
    for i,word in enumerate(cycles):
        if 2 not in word:
            continue
        j = word.index(2)
        split = word[:j]+(1,1)+word[j+1:]
        colors,mate = diagram((split,)+cycles[:i]+cycles[i+1:])
        pair = open_pair(mate,2*j+1)
        ans = ()
        for loops,full in restore(mate,pair):
            sign,key = classify(colors,full)
            if sign:
                p = mixed(key,rank)
                if p:
                    ans = plus(ans,(0,)*loops+scale(p,sign))
        return ans
    shape = tuple(map(len,cycles))
    return system(sum(shape),rank)[1][shape]


@cache
def pair_key(a,b):
    return (a,b) if a<=b else (b,a)


@lru_cache(maxsize=6000)
def paths(a,b,word,rest,closed,rank=4):
    """Extend from endpoint b or close the current oriented path."""
    result = defaultdict(tuple)
    sign,cycle = necklace(word)
    if sign:
        done = tuple(sorted(closed+(cycle,)))
        if rest:
            i,j,h = rest[0]
            table = paths(i,j,(h,),rest[1:],done,rank)
        else:
            table = {():mixed(done,rank)}
        dot = pair_key(a,b)
        for dots,p in table.items():
            result[tuple(sorted(dots+(dot,)))] = scale(p,sign)
    for k,(i,j,h) in enumerate(rest):
        rem = rest[:k]+rest[k+1:]
        for x,y,s in ((i,j,1),(j,i,(-1)**h)):
            dot = pair_key(b,x)
            for dots,p in paths(a,y,word+(h,),rem,closed,rank).items():
                key = tuple(sorted(dots+(dot,)))
                result[key] = plus(result[key],scale(p,s))
    return {k:v for k,v in result.items() if v}


@cache
def denominator(order,rank=4):
    den = (1,)
    for n in range(2,order+1,2):
        (factor,),_ = cancel([system(n,rank)[0]],den,n)
        den = times(den,factor)
    return den


@cache
def base_average(dots,order,rank=4):
    if not dots:
        return {():denominator(order,rank)}
    n = sum(h for _,_,h in dots)
    if n%2:
        return {}
    if n>order:
        raise ValueError('too many field factors')
    coeff = divide(denominator(order,rank),system(n,rank)[0])
    i,j,h = dots[0]
    return {key:times(p,coeff) for key,p in paths(i,j,(h,),dots[1:],(),rank).items()}

@cache
def average(dots,order,rank=4):
    """Reuse the orbit of a dot monomial under permutations of its ≤4 labels."""
    labels = sorted({i for a,b,h in dots for i in (a,b)})
    best = None
    for perm in permutations(labels):
        inv = {old:i for i,old in enumerate(perm)}
        candidate = tuple(sorted((min(inv[a],inv[b]),max(inv[a],inv[b]),h)
                                 for a,b,h in dots))
        if best is None or candidate<best:
            best,back = candidate,perm
            sign = (-1)**sum(h for a,b,h in dots if inv[a]>inv[b])
    return {tuple(sorted(pair_key(back[i],back[j]) for i,j in pairs)):scale(p,sign)
            for pairs,p in base_average(best,order,rank).items()}
