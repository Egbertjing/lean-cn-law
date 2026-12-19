"""Cross-check using exact PartyStep output, without Lean's block or scan code."""
from collections import Counter
from itertools import combinations
import json,subprocess as sp

def spectrum():
    # State stores previous availability, cheapest cost if skipped/taken,
    # open run length, left clipping, active cuts, sum for closed runs.
    states=Counter({(0,0,999,0,0,0,0):1})
    for q in range(77,137):
        nxt=Counter()
        for (p,d0,d1,l,left,v,c),count in states.items():
            for bit in (0,1):
                need=q>77 and (p or bit)
                x=d1 if need else min(d0,d1)
                y=min(d0,d1)+1 if bit else 999
                r=l+1 if bit else 0
                clip=(left if l else int(q==77)) if bit else 0
                cost=c+((l+2-left)//2 if not bit and l else 0)
                nxt[bit,x,y,r,clip,v+int(need),cost]+=count
        states=nxt
    freq=Counter()
    for (p,x,y,l,left,v,c),count in states.items():
        assert min(x,y)==c+(l-left+1)//2
        freq[v+3,1+min(x,y)]+=16*count
    freq[3,1]-=1
    assert sum(freq.values())==2**64-1
    expected={(v+3,m) for v in range(60) for m in range(1+(v+1)//2,2+(2*v+2)//3)}
    assert set(freq)==expected and len(freq)==360
    assert {k for k,m in freq if (k,m+10) in freq}=={59,61,62}
    return freq

def construct(v,m):
    t=2*m-v-4
    if t<0:return {140,*range(77,77+v)}
    l=v+1-3*t
    qs={140,136,*range(77,75+l)}
    for j in range(t):
        qs.update([76+l+3*j,77+l+3*j])
    return qs

def checks(env):
    raw=sp.check_output(['lean','Appendix.lean'],env=env,encoding='utf8')
    cols,old,new,[hist]=json.loads(raw)
    assert len(cols)==384 and all(len(col)==77 for col in cols)
    pairs=list(combinations(range(77),2))
    cut=[sum(1<<j for j,(a,b) in enumerate(pairs) if col[a]!=col[b]) for col in cols]
    def columns(qs):
        return {cut[6*(q-77)+j] for q in qs for j in range(6)}-{0}
    def join(cs):
        acc=0
        for c in cs:acc|=c
        return acc
    def signature(qs):
        return join(columns(qs))
    def accept(q):return cut[6*(q-77)]
    def silent(q):return cut[6*(q-77)+4]
    def sample(qs,tests):
        bits=join([accept(140),*map(silent,tests)])
        assert bits==signature(qs)
        assert all(join([accept(140),*map(silent,tests-{q})])!=bits for q in tests)
        assert join(map(silent,tests))!=bits
    def brute(qs):
        options=columns(qs)
        target=join(options)
        scores=[(0,0)]
        for col in options:
            scores.extend([(p|col,n+1) for p,n in scores])
        return len(scores),min(n for p,n in scores if p==target)
    def cover(qs):
        edges={q:{q-60,q-59}&set(range(18,77)) for q in qs}
        left=set().union(*edges.values())
        k=len(left)+3
        chosen=set()
        while left:
            b=min(left)
            q=max(q for q,e in edges.items() if b in e)
            chosen.add(q)
            left-=edges[q]
        return k,chosen
    freq=spectrum()
    for k,m in freq:
        qs=construct(k-3,m)
        size,w=cover(qs)
        assert size==k and len(w)+1==m
        sample(qs,w)
        rows=zip(*(cols[6*(q-77)+j] for q in qs for j in range(6)))
        assert len(set(rows))==k
    masks=0
    for start in [77,117,129]:
        for bits in range(256):
            qs={start+j for j in range(8) if bits>>j&1}
            if start==117 or not qs:qs.add(140)
            tried,cost=brute(qs)
            masks+=tried
            assert cost==1+len(cover(qs)[1])
    assert masks==78732
    # A.1: extending the target and the available tests simultaneously.
    for qs,q,k,m,l,n,miss in [({120,121,123,124,140},122,9,5,9,4,0),
                            ({120,121,140},122,6,3,7,3,14),({140},120,3,1,5,2,None)]:
        plus=qs|{q}
        assert (cover(qs)[0],brute(qs)[1],cover(plus)[0],brute(plus)[1])==(k,m,l,n)
        sample(qs,qs-{140})
        if miss is not None:assert (signature(plus)&~signature(qs)).bit_count()==miss
    # Independent parity-switch parametrization of the old optima.
    def side(base,j):
        return {base+i for i in range(28) if (i%2==0)==(i<2*j-1)}
    oldq={*range(78,135),140}-{106}
    newq=oldq|{106}
    assert signature(oldq)==signature(newq)
    target=set(range(78,135,2))
    assert new==[[q-78 for q in sorted(target)]]
    sample(newq,target)
    expected=set()
    counts=Counter()
    for j in range(1,15):
        for k in range(1,15):
            w=side(78,j)|side(107,k)
            expected.add(tuple(q-78 for q in sorted(w)))
            sample(oldq,w)
            a=len(target-w)
            assert a==14-j+k and len(w-target)==a+1
            counts[a]+=1
    assert len(expected)==len(old)==196 and expected==set(map(tuple,old))
    assert hist==[counts[i] for i in range(1,28)]
    assert sum(i*c for i,c in counts.items())==196*14
    print('Appendix PASS',sum(freq.values()),'nonempty subsets via DP,',len(freq),
          'pairs of K/M,',len(freq)*len(pairs),'date pair checks,',masks,
          'direct masks,',len(old),'old optima,',len(new),'new optimum, edits',hist)

    return cols
