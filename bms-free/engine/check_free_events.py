"""Check the triggered-marker register independently of the BMS solver."""
from collections import Counter
from random import Random
from free_events import *
from arithmetic import plus,times_power,log_head,head
from free_fan import Sweep,o
from parents import diagonal

c=Counter()
r=Random(424242)
epsilon=diagonal(2,2)


def check(cells,p,a,weight):
    """Append a bare low segment after a closed connected stack suffix."""
    trial=cells+((len(cells)+1,power(p,weight)),)
    old=close(cells[a-1:])
    new=close(trial[a-1:])
    m,z=data(old)
    n,y=data(new)
    if not m:
        assert not (z or n or y)
        return
    assert n>m
    theta=o.encode(diff_log(m,n))
    only=cells[a-1:]+((len(cells)+1,atom(p)),)
    assert bool(y)==has_tick(only),(p,a,weight,m,z,n,y)
    if y:
        assert y==times_power(z or ONE,theta),(p,a,weight,m,z,n,y,theta)
        c['positive']+=1
        if not z:
            c['new']+=1
    c['checked']+=1


def diff_log(m,n):
    from free_open_high import difference
    return difference(o.read_standard(log_head(m)),o.read_standard(log_head(n)))


def run():
    for i in range(20000):
        cells=()
        n=r.randrange(2,11)
        low=[0]
        for j in range(1,n+1):
            f=r.randrange(j)
            low.append(f)
            w=r.choice([ONE,ONE,W,omega(W),epsilon])
            if f:
                v=power(f,w)
                if r.randrange(3):
                    v=test_frame(f,v)
                    if r.randrange(3)==0:
                        v=copies(v,r.choice([W,epsilon]))
                if r.randrange(8)==0:
                    v=join(v,MARK)
            else:
                v=r.choice([MARK,MARK,EMPTY,EMPTY,join(MARK,TICK)])
            cells+=((j,v),)
        p=r.randint(1,n)
        a=p
        for j in range(n,0,-1):
            if j<a:break
            if low[j]:
                a=min(a,low[j])
        weight=r.choice([ONE,ONE,W,epsilon])
        check(cells,p,a,weight)
        if i%4000==3999:print(i,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    run()
