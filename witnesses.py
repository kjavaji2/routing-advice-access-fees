"""Exact finite constructions for the sharp interval. Standard library only."""
from fractions import Fraction as F
from itertools import product

def fill(mass, bins, cap):
    assert 0 <= mass <= bins*cap
    return [max(0, min(cap, mass-i*cap)) for i in range(bins)]

def build(m,r,b,c,o,h,high):
    # Each atom contains a mass, a retained winner, a gated winner, a message.
    # None denotes no winner. Every nonempty winner earns 1.
    f=h-o
    atoms=[]
    def add(x,j,g,msg):
        assert x>=0
        if x:
            atoms.append((x,j,g,msg))
    if high:
        s = min((min(r*c,h)-f)/m,(o-b)/(m-1)) if m>1 else F(0)
        a=f+m*s
        for g,x in enumerate(fill(a,r,c)):
            if not x:
                continue
            add(x*f/a,None,g,('gate',g))
            for j in range(m):
                add(x*s/a,j,g,('gate',g))
        pad=max(0,c-a)
        for j,x in enumerate(fill(h-a,m,b-s)):
            y=min(x,pad)
            add(y,j,0,('local',j))
            add(x-y,j,None,('local',j))
            pad-=y
        assert not pad
    else:
        for g,x in enumerate(fill(f,r,c)):
            add(x,None,g,('exclusive',g))
        pad=max(0,c-f)
        for j,x in enumerate(fill(o,m,b)):
            y=min(x,pad)
            add(y,j,0,('local',j))
            add(x-y,j,None,('local',j))
            pad-=y
        assert not pad
    add(1-h,None,None,('empty',0))
    assert sum(x for x,*_ in atoms)==1
    def value(restricted,source):
        cells={}
        for i,(x,j,g,sig) in enumerate(atoms):
            key={'blind':0,'full':i,'message':sig}[source]
            row=cells.setdefault(key,[F(0)]*(m+r))
            if j is not None:
                row[j]+=x
            if not restricted and g is not None:
                row[m+g]+=x
        return sum(max(row) for row in cells.values())
    B,C,O,H,X,Y=[value(d,z) for z in ('blind','full','message') for d in (True,False)]
    assert (B,C,O,H)==(b,c,o,h)
    U=min(h-b, ((m-1)*r*c+f)/m)
    L=max(c-b,f)
    if high:
        assert X==h-U and Y==h
        for cost in (0,U/2,1):
            assert max(Y,h-cost)-max(X,o-cost)==min(U,f+cost)
    else:
        # Fixed replacement by the first fallback bounds EVERY signal, not just a named policy.
        assert sum(x for x,j,g,s in atoms if g is not None and j!=0)==L

if __name__=="__main__":
    n=0
    for m,r in product(range(1,5),repeat=2):
        grid=[F(i,7) for i in range(8)]
        for b,c,o,h in product(grid,repeat=4):
            if b<=o<=m*b and b<=c<=h and o<=h and h-o<=r*c:
                for high in (False,True):
                    build(m,r,b,c,o,h,high)
                n+=1
    print(n,'feasible specifications, both endpoints passed. Includes m=1 and zero masses.')
