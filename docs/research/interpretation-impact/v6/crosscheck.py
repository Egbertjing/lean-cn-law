from itertools import product,combinations
from collections import Counter, defaultdict
from math import prod
B=[False,True]
def incident():
    # 0 denotes an omitted notice. Sent notices occupy 1..64.
    actions=list(product(B,range(65),range(65)))
    def pass_at(a,trigger,individual,altered):
        immediate,d,p=a
        return not trigger or (immediate and d==64 and
                (p==64 or (not individual and (altered or p==0))))
    patterns=Counter(tuple(pass_at(a,t,i,m) for t,i,m in
        [(1,1,0),(1,0,0),(1,0,1),(0,0,0)]) for a in actions)
    assert all(tuple(sorted(row))==row for row in patterns)
    freq=[sum(v for k,v in patterns.items() if k.count(False)==i) for i in range(4)]
    facts=list(product(range(3),range(3),range(3),B,range(3)))
    changed=0
    for a,b,c,p,d in facts:
        t=bool(a or b or c)
        i=t and (not p or d==2)
        changed+=sum(pass_at(r,t,i,False)!=pass_at(r,t,i,True) for r in actions)
    return [len(facts),len(actions),changed,*freq,prod(freq[1:])]

def records(qs,ks='aws',ws=B):
    for q,k,w,n in product(qs,ks,ws,range(77)):
        def status(day):
            return (day>n+60)-(day<n+60)
        s=None if k=='s' else status(76)
        o=None if k=='s' else q>=76
        d=status(q)
        if s is None or s>0:
            action=0 if d>0 else 1 if d==0 else 2+int(w)
        elif s==0:
            action=1
        else:
            action=0 if k=='w' else 2+int(w)
        yield (q,k,w,n),(d,s,k,o,w),action

def fields(gen,index):
    cases=list(gen)
    valid=[]
    for mask in product(B,repeat=5):
        seen={}
        for _,fs,out in cases:
            key=tuple(f for f,b in zip(fs,mask) if b)
            if seen.setdefault(key,out)!=out:break
        else:valid.append(''.join(f for f,b in zip('QSTOW',mask) if b))
    wanted=['S','STW','QSTW'][index]
    assert len(valid)==[16,4,2][index] and all(set(wanted)<=set(v) for v in valid)
    assert wanted in valid
    counts=Counter(r[-1] for r in cases)
    return [len(cases),*(counts[i] for i in range(4))]

def date_stats(qs):
    old=defaultdict(list)
    rows=defaultdict(list)
    total=0
    for (q,k,w,n),_,v in records(qs):
        old[q,k,w,sum(n>=b for b in [16,17,60,61])].append(v)
        rows[n].append(v)
        total+=1
    return [total,len(set(map(tuple,rows.values()))),
        sum(len(g) for g in old.values() if len(set(g))>1),
        sum(a!=b for a,b in combinations(rows.values(),2))]

def check():
    return [incident(),fields(records([140],'a',[False]),0),fields(records([140],'aw'),1),
        fields(records([120,140]),2),*[date_stats(q) for q in
        ([120,140],[120,121,140],range(120,141),range(77,141))]]

def losses():
    cases=list(records([120,140]))
    def ambiguous(hq,hs):
        groups=defaultdict(list)
        for (q,k,w,n),fs,v in cases:
            groups[q,k,w,None if hq else fs[0],None if hs else fs[1]].append(((q,k,w,n),v))
        return {key for grp in groups.values() if len({v for _,v in grp})>1 for key,v in grp}
    a,b,c=ambiguous(True,False),ambiguous(False,True),ambiguous(True,True)
    assert a.isdisjoint(b) and a|b <= c
    assert c-a-b=={(120,k,w,n) for k,w,n in product('aw',B,range(60,77))}
    unchanged=sum(v==1 for _,_,v in cases)
    evidence=[len(a),len(b),len(c),len(c-a-b),len(cases)-unchanged,unchanged]
    def decode(bits):
        good=0
        for d in range(len(bits(0))+1):
            table={}
            for (q,k,w,n),_,v in cases:
                code=bits(n)
                s=(q,k,w,code[:d]+code[d+1:])
                if table.setdefault(s,v)==v:
                    good+=1
        return good
    def parity(n):
        i=sum(n>=b for b in (16,17,60,61))
        return (i&1,(i>>1)&1,(i>>2)&1,i.bit_count()%2)
    decoded=[decode(lambda n:(n<=15,n<=16,16<=n<=59,n==60,17<=n<=60)),decode(parity)]
    vals={(q,k,n):v for (q,k,_,n),_,v in records(range(77,141),'as',[False])}
    def trial(tests,exhaustive):
        ds=sorted({q for q,k in tests})
        def classes(deleted):
            cols=[(q,k) for q,k in tests if q not in deleted]
            return len({tuple(vals[q,k,n] for q,k in cols) for n in range(77)})
        row=[len(tests),len(ds),classes(()),sum(classes([q])==62 for q in ds)]
        if not exhaustive:return row
        failed=[p for p in combinations(ds,2) if classes(p)!=62]
        assert set(failed)=={(q,q+1) for q in range(77,136)}|{(77,136)}
        return row,[len(list(combinations(ds,2))),len(failed),
            sum(i+1==j for i,j in failed),failed.count((77,136))]
    small=trial([(140,'a')]+[(q,'s') for q in range(78,137,2)],False)
    large,two=trial([(77,'a'),(136,'a')]+[(q,'s') for q in range(77,137)],True)
    return [evidence,decoded,small,large,two]
