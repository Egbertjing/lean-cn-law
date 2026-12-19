"""Independent minimax on answer masks and interval-tree cross-check."""
from functools import lru_cache
import subprocess as sp,json
from math import inf
from itertools import product

def robust(rows,t,groups=None,fee=None):
    cols=list(zip(*rows))
    masks=[sum(1<<i for i,b in enumerate(col) if b) for col in cols]
    if fee is None: fee=[1]*len(cols)
    killed=[0 if groups is None else sum(1<<j for j,h in enumerate(groups) if h==groups[q])
            for q in range(len(cols))]
    @lru_cache(None)
    def dp(s,e,avail):
        if s.bit_count()<=1:return 0
        v=inf
        for q,mask in enumerate(masks):
            a=s&mask
            if not (avail>>q&1) or not a or a==s:continue
            rem=avail^(1<<q)
            worst=max(dp(a,e,rem),dp(s^a,e,rem),dp(s,e-1,avail&~killed[q]) if e else 0)
            v=min(v,fee[q]+worst)
        return v
    return dp((1<<len(rows))-1,t,(1<<len(cols))-1)

def plans(w,c):
 if len(w)==1:return [(0,0)]
 return [(c[i]+max(a,b),sum(w)*c[i]+x+y) for i in range(len(c)) for a,x in plans(w[:i+1],c[:i]) for b,y in plans(w[i+1:],c[i+1:])]

def checks(env):
    data=json.loads(sp.check_output(['lean','AdaptiveChecks.lean'],env=env,encoding='utf8'))
    for table,d in zip(data[:5],[2,2,3,3,2]):
        for t in range(4):assert robust(table,t)==d+t
    modes=data[-1]
    cols=list(zip(*modes))
    assert cols.count((0,1,1,1))==1
    assert len(set(zip(*(c for c in cols if c!=(0,1,1,1)))))==3
    assert robust(data[4],1,[0,1,2])==inf
    assert robust([[0]],3)==0 and robust([[0],[0]],0)==inf
    count=0
    for n in range(2,6):
        cuts=[b for b in range(1,n) for _ in range(2)]
        table=[[int(i>=b) for b in cuts] for i in range(n)]
        for groups in product(range(2),repeat=len(cuts)):
            for t in range(3):
                possible=all(len({g for b,g in zip(cuts,groups) if b==j})>t for j in range(1,n))
                assert robust(table,t,groups)==((n-1).bit_length()+t if possible else inf)
                count+=1
    scores=json.loads(sp.check_output(['lean','ScoreChecks.lean'],env=env,encoding='utf8'))
    assert data[4]==[[0,0,0],[1,0,0],[1,1,0],[1,1,1]]
    for got,(w,c) in zip(scores,[([52,13,13,3],[1,4,2]),([1]*4,[1,4,2]),
                           ([52,13,13,3],[1]*3),([16,1,43,1,16],[1]*4)],strict=True):
        assert sorted(map(tuple,got))==sorted(plans(w,c))
    weighted=[robust(data[4],t,fee=[1,4,2]) for t in range(4)]
    print('Joint PASS: grouped games',count,'retry tables 5 x 4, scores',list(map(len,scores)),
          'weighted worst with retry t=0..3',weighted)
