"""Minimize worst-case depth from raw answers, independently of Lean's trees."""
from functools import lru_cache
import json,subprocess as sp

def partition(column):
    groups={}
    for i,c in enumerate(column):
        groups[c]=groups.get(c,0)|(1<<i)
    return tuple(sorted(groups.values()))

def solve(rows):
    n=len(rows)
    parts=set(map(partition,zip(*rows)))
    # If each block of A is contained in some block of B, A can simulate B.
    useful=[a for a in parts if not any(a!=b and
        all(any(x&y==x for y in a) for x in b) for b in parts)]
    @lru_cache(None)
    def depth(mask):
        if mask.bit_count()<=1:return 0
        best=n+1
        for p in useful:
            children=[x&mask for x in p if x&mask]
            if len(children)>1:
                best=min(best,1+max(map(depth,children)))
        return best
    return depth((1<<n)-1),len(parts),len(useful)

def checks(env,cols):
    data=json.loads(sp.check_output(['lean','AdaptiveChecks.lean'],env=env,encoding='utf8'))
    tables,paths,dates,modes=data[:5],data[5],data[6],data[7]
    costs=[solve(rows)[0] for rows in tables]
    assert costs==[2,2,3,3,2]==[max(row) for row in paths]
    assert len(modes)==4 and all(len(r)==8450 for r in modes)
    assert solve(modes)[0]==2
    roots=[c for c in zip(*modes) if sum(c)==2]
    assert len(roots)==63 and set(roots)=={(0,0,1,1)}
    for n in range(1,13):
        chain=[[int(x>=b) for b in range(1,n)] for x in range(n)]
        single=[[int(x==b) for b in range(n)] for x in range(n)]
        assert solve(chain)[0]==(n-1).bit_length()
        assert solve(single)[0]==n-1
    stats=[]
    for qs,spent in [(range(77,141),dates[0]),([140]+[i for i in range(77,137) if i%3],dates[1]),([i for i in range(77,141) if i%3],dates[1])]:
        rows=list(zip(*(cols[6*(q-77)+j] for q in qs for j in range(6))))
        assert len(rows)==len(spent)==77
        assert len(set(rows))==62 and rows[:16]==[rows[0]]*16
        depth,raw,useful=solve(list(dict.fromkeys(rows)))
        assert depth==max(spent)
        stats.append((depth,raw,useful))
    assert [s[0] for s in stats]==[5,6,6]
    for q in (137,139):
        for j in range(6):assert cols[6*(q-77)+j]==cols[6*(140-77)+j]
    for end,sz in [(137,41),(141,43)]:
        qs={140}|{i for i in range(77,end) if i%3}
        assert len(qs)==sz
        # Minimum cover of all adjacent class boundaries from actual answer changes.
        edges=set()
        for q in qs:
            for j in range(6):
                col=cols[6*(q-77)+j]
                e=tuple(i for i in range(16,77) if col[i]!=col[i-1])
                assert len(e)<=2 and (len(e)<2 or e[1]==e[0]+1)
                if e:edges.add(e)
        dp={77:0}
        for i in range(76,15,-1):
            dp[i]=1+min(dp[e[-1]+1] for e in edges if i in e)
        assert dp[16]==41
    print('Sparse PASS: 41 and 43 dates, fixed 41, adaptive 6, redundant columns 12')
    print('Adaptive PASS: binary depths',costs,'PIPL feasible roots',len(roots),
          'chain and equality sizes 1..12, date (depth, partitions, undominated)',stats)
