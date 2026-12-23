"""Compare the two interval registers to literal low words with C tests."""
from collections import Counter
from random import Random
from free_critical import *
from free_events import MARK,TICK,Z,M,query,join,atom,data,close,test_frame,power,copies
from free_words import ideal
from free_colour import start,charge as oldcharge
from free_open_nested import W
from arithmetic import head


r=Random(4040)
c=Counter()


def explicit(block,word):
    cells=[(0,EMPTY)]
    for i,(f,z,m) in enumerate(block,1):
        if z:
            a=copies(atom(f) if f else MARK if m else EMPTY,z.state.x)
        else:
            a=join(word(f,m),atom(0))
        cells.append((i,a))
    return data(close(cells))


def source():
    internal=r.randrange(5)==0
    more=r.choice([ONE,ONE,W,omega(W),BASE])
    front=r.choice([(),(),ONE,W,BASE]) if more!=ONE else ()
    front_z=r.choice(((),ONE)) if front else ()
    end=r.choice([(),(),ONE,W,BASE])
    end_z=r.choice(((),ONE)) if end else ()
    def rep(f,m,body=False):
        a=power(f,BASE) if f else power(M,BASE) if m else EMPTY
        if internal:
            a=join(ideal(((atom(f) if f else EMPTY,BASE),(MARK,BASE))),TICK)
        elif f:
            a=join(a,atom(query(f)))
        elif m:
            a=join(a,TICK)
        if body and more==ONE:
            return power(M,BASE) if internal else EMPTY
        a=join(a,join(copies(MARK,front),copies(TICK,front_z)))
        a=copies(a,more)
        if body:return a
        return join(a,join(copies(MARK,end),copies(TICK,end_z)))
    m,z=data(rep(0,False))
    ma,za=data(rep(0,False,True))
    x=count(rep(1,False),1)
    if not internal:assert exposed(x,Events(z,lg(za)))==count(rep(0,True),Z)
    return rep,m,x,lg(ma),Events(z,lg(za))


def check(block):
    word,m,x,gm,v=source()
    h=charge(block,bool(m),x,gm,v)
    a=oldcharge(block,lg(m),log_head(x),gm)
    new,ticks=explicit(block,word)
    c['checked']+=1
    if ticks and not v.n:c['born']+=1
    if ticks:c['ticks']+=1
    if gm is not None:c['body']+=1
    if x>BASE:c['large']+=1
    if h!=lg(ticks) or a!=lg(new):
        print('old',m,x,gm,v)
        print([(f,1 if z is not None and z.state.x==ONE else 'D' if z else 'H',m) for f,z,m in block])
        print('calc',a,h,'true',lg(new),lg(ticks))
        raise AssertionError()
    assert head(new)==new and head(ticks)==ticks


def run():
    for i in range(24000):
        b=[]
        n=r.randint(2,8)
        for j in range(1,n+1):
            f=r.choice([0,0,*range(1,j)])
            m=not f and r.randrange(2)
            b.append(Position(f,r.choice([None,start(ONE),None,start(BASE)]),m))
        # Close the interval by a final local high with low target 1.
        b.append(Position(1,None,False))
        check(tuple(b))
        if i%4000==3999:print(i,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    run()
