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
