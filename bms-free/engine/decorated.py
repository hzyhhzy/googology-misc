"""Normalization of ordinary two-row BM4 with private third-row peaks.

The bit is part of the rewriting system. See private-peaks.zh-CN.md for
the lower representation and decorated.zh-CN.md for the proof. The tree
DAG can be inspected without expanding the potentially long output.
"""
from __future__ import annotations

from dataclasses import dataclass
from parents import Row, depths, natural, standard, expand
from private_peaks import compress


@dataclass(frozen=True,slots=True)
class Tree:
    key: tuple[int,int]
    children: tuple[int,...]
    size: int


class Forest:
    def __init__(self):
        self.nodes=[]
        self.ids={}
        self.roots=()

    def make(self,key,children):
        old=self.ids.get((key,children))
        if old is not None:
            return old
        i=len(self.nodes)
        size=1+int(key[1])+sum(self.nodes[j].size for j in children)
        self.nodes.append(Tree(key,children,size))
        self.ids[key,children]=i
        return i

    def compare(self,a,b):
        """Lexicographic order of preorder words. Equal subtrees have equal IDs."""
        while a!=b:
            for u,v in zip(a,b):
                if u!=v:
                    x,y=self.nodes[u],self.nodes[v]
                    if x.key!=y.key:
                        return (x.key>y.key)-(x.key<y.key)
                    a,b=x.children,y.children
                    break
            else:
                return (len(a)>len(b))-(len(a)<len(b))
        return 0

    def plus(self,a,x):
        lo,hi=0,len(a)
        while lo<hi:
            i=(lo+hi)//2
            if self.compare((a[i],),(x,))<0:
                hi=i
            else:
                lo=i+1
        return a[:lo]+(x,)

    @property
    def width(self):
        return sum(self.nodes[j].size for j in self.roots)

    def columns(self):
        """Generate ordinary three-row numerical columns, including private leaves."""
        stack=[(i,0) for i in reversed(self.roots)]
        while stack:
            i,d=stack.pop()
            node=self.nodes[i]
            k,b=node.key
            yield d,k,0
            for _ in range(b):
                yield d+1,k+1,1
            stack.extend((j,d+1) for j in reversed(node.children))

    def addresses(self,limit=None):
        if limit is not None and self.width>limit:
            raise OverflowError(f'output has {self.width} columns')
        return natural(tuple(self.columns()))


def scan(q: Row,bits,*,check=True):
    """q in two-row parent addresses. Returns a shared forest."""
    t=depths(q)
    if len(q)!=len(bits) or check and (any(len(c)!=2 for c in q) or natural(t)!=q or
                                       any(not isinstance(b,int) or b<0 for b in bits)):
        raise ValueError('expected an ordinary two-row table and a nonnegative multiplicity per position')
    return _sweep(t,bits,False)


def _sweep(t,bits,peaks,weights=None):
    data=Forest()
    path=[]
    flags=[0]*len(t)
    children=[() for _ in t]
    for z,c in enumerate(t):
        d,k=c[:2]
        target=peaks and peaks[z][2]
        changed=set()
        if target:
            i=target-1
            path[t[i][0]+1:]=[]
            assert path[-1]==i
            k=t[i][1]
            power=weights[z] if weights is not None else 1
            if flags[i]>=power:
                atom=data.make((k+1,power),())
                children[i]=data.plus(children[i],atom)
            else:
                flags[i]=power
                children[i]=()
        else:
            i=z
            path[d:]=[i]
            flags[i]=int(bits[i]) if bits else 0
        if flags[i]:
            level=k
            for v in reversed(path[:-1]):
                h=t[v][1]
                if h<=level:
                    if flags[v]>=flags[i]:
                        break
                    flags[v]=flags[i]
                    changed.add(v)
                    level=h
        # Each key keeps the nearest occurrence with no smaller key in between.
        visible={}
        keys=[]
        x=None
        for v in reversed(path):
            key=(t[v][1],flags[v])
            if v in changed:
                children[v]=()
            elif v!=i:
                c=data.plus(children[v],x)
                back=visible.get(key,())
                children[v]=back if data.compare(c,back)<0 else c
            x=data.make(key,children[v])
            while keys and keys[-1]>key:
                del visible[keys.pop()]
            if key not in visible:
                keys.append(key)
            visible[key]=children[v]
        data.roots=data.plus(data.roots,x)
    return data


def nested_scan(p: Row,*,check=True):
    """All ordinary three-row inputs below 000 111 111, including nested peaks."""
    if check:
        from private_peaks import obstruction
        if (p and len(p[0])!=3) or natural(depths(p))!=p or obstruction(p):
            raise ValueError('expected an ordinary three-row input below the two-peak bound')
    return _sweep(depths(p),None,p)


def below(p: Row,*,verify=True):
    """Return a normal form up to the bound, or None on a strictly larger input."""
    if not p:
        return ()
    if len(p[0])!=3 or natural(depths(p))!=p:
        return None
    from private_peaks import compare, bound
    result=compare(p,assume_ordinary=True)
    if result==0:
        return bound(3)
    if result!=-1:
        return None
    y=nested_scan(p,check=False).addresses()
    if verify:
        assert standard(y) and canonical(*compress(y))
    return y

COUNT_BOUND=((0,0,0),(1,1,1),(2,0,0))


def open_peak(p: Row):
    """First later return into the interior, if any. Three ordinary rows."""
    return next((i for i in range(1,len(p))
                 if p[i-1][2] and p[i][0]>p[i-1][2]),None)


def count_compare(p: Row,*,check=True):
    if check and ((p and len(p[0])!=3) or natural(depths(p))!=p):
        raise ValueError('expected an ordinary three-row table')
    if open_peak(p) is None:
        return -1
    return 0 if open_peak(expand(p,1)) is None else 1


def weights(p: Row):
    """Lengths of nested chains of peaks using row 2. No ordinal calls."""
    levels=[0]*(len(p)+1)
    result=[0]*len(p)
    for i,(_,_,u) in enumerate(p):
        if u:
            w=levels[u]+1
            result[i]=w
            while u:
                levels[u]=max(levels[u],w)
                u=p[u-1][1]
    return result


def count_scan(p: Row,*,check=True):
    if check and count_compare(p)>=0:
        raise ValueError('not strictly below 000 111 200')
    return _sweep(depths(p),None,p,weights(p))


def counted(p: Row,*,verify=True):
    side=count_compare(p)
    if side>0:
        return None
    if side==0:
        return COUNT_BOUND
    y=count_scan(p,check=False).addresses()
    if verify:
        assert standard(y)
    return y


def canonical(q: Row,bits):
    """Local order and return test on the lower table."""
    t=depths(q)
    if len(q)!=len(bits) or any(len(c)!=2 for c in t) or natural(t)!=q:
        return False
    key=tuple((k,int(b)) for (_,k),b in zip(t,bits))
    data=Forest()
    children=[[] for _ in range(len(q)+1)]
    positive=[() for _ in range(len(q)+1)]
    for i in range(len(q),-1,-1):
        c=tuple(reversed(children[i]))
        if any(data.compare((a,),(b,))<0 for a,b in zip(c,c[1:])):
            return False
        if not i:
            continue
        j=key[i-1]
        positive[i]=tuple(v for v in c if data.nodes[v].key>j)
        children[q[i-1][0]].append(data.make(j,c))
    for i,(p,_) in enumerate(q,1):
        j=key[i-1]
        if j[1]:
            u=p
            while u:
                k,b=key[u-1]
                if k<=j[0]:
                    if b<j[1]:
                        return False
                    break
                u=q[u-1][0]
        u=p
        while u and key[u-1]>j:
            u=q[u-1][0]
        if u and key[u-1]==j:
            z=data.compare(positive[u],positive[i])
            if z<0 or z==0 and u!=p:
                return False
    return True


def normalize(p: Row,*,verify=True):
    """Three-row parent table with private leaves. Return None outside the domain."""
    if not p:
        return ()
    if len(p[0])!=3:
        return None
    pair=compress(p)
    if pair is None or natural(depths(p))!=p:
        return None
    y=scan(*pair,check=False).addresses()
    if verify:
        assert standard(y) and canonical(*compress(y))
    return y
