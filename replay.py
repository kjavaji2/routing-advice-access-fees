"""Reproduce the conditional score-market calculation. Python 3.11, numpy, scipy."""
from pathlib import Path
from decimal import Decimal
import csv, hashlib, sys, urllib.request
import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parent
REV = "bd361209720f27a2383857e314c554476bc81c5c"
URL = "https://huggingface.co/datasets/Lance1573/route-anything-data/resolve/" + REV
DIGEST = dict(probing="7ddf95e4b00aea852ad3a5c2039091725407a64a59d5af5f498dccdc37ea8771",
              test="88b4f7a66937d7a5ded743961a9219978414881d8cc3d66785d15ee277f9c417")
NAMES = ["claude-opus-4-6", "claude-sonnet-4-6", "gpt-5.4", "glm-5", "kimi-k2.5",
         "MiniMax-M2.7", "Qwen3-Max", "qwen3.5-plus"]
S = 10**8
Q = 10**9

def read(path, split):
    file = path / f"id_{split}_results_long.csv"
    if not file.exists():
        raw = urllib.request.urlopen(URL + "/data/agent-as-a-router/data/coderouterbench/" +
                                     file.name, timeout=80).read()
        assert hashlib.sha256(raw).hexdigest() == DIGEST[split]
        file.write_bytes(raw)
    assert hashlib.sha256(file.read_bytes()).hexdigest() == DIGEST[split]
    tasks = {}
    with file.open(newline="") as f:
        for row in csv.DictReader(f):
            key = row['task_id']
            d, scores = tasks.setdefault(key, (row['dimension'], {}))
            assert d == row['dimension'] and row['model'] not in scores
            x, c = Decimal(row['score']), Decimal(row['cost_usd'])
            assert 0 <= x <= 1 and c >= 0
            if c == 0:
                assert x == 0 and row['model'] == 'Qwen3-Max'
            scores[row['model']] = (round(x*S), c == 0)
    assert all(set(t[1]) == set(NAMES) for t in tasks.values())
    return tasks

def matrix(tasks, dims, drop=True):
    a = np.zeros((len(dims),8),dtype=np.int64)
    n = 0
    for d, record in tasks.values():
        if drop and any(v[1] for v in record.values()):
            continue
        n += 1
        a[dims.index(d)] += [record[m][0] for m in NAMES]
    return a, n

def menu(a, idx):
    return a[:,idx].max(axis=1).sum()

def partition(a, idx, alt):
    # BEST one-bit deterministic partition. Include the residual-cell value.
    masks = (np.arange(1 << len(a))[:,None] >> np.arange(len(a))) & 1
    v = masks @ a
    f = v[:,idx].max(axis=1) - v[:,alt].max(axis=1)
    # If both cells give positive gains for a single gated action, pooling
    # those cells is at least as good. An optimizer with one active cell exists.
    g = f + f[::-1]
    assert g.max() == f.max()
    return masks[f.argmax()]

def compress(a, mask):
    return np.stack([mask @ a,(1-mask) @ a])

def locked(train, test, idx, alt):
    # Lock the actual two best-response rules on probing, including ties.
    def payoff(ids):
        choices = [ids[i] for i in train[:,ids].argmax(axis=1)]
        return sum(test[i,j] for i,j in enumerate(choices))
    return payoff(idx) - payoff(alt)

def grid(v):
    x = np.maximum(0, v)
    assert x.sum() > 0
    z = np.floor(x/x.sum()*Q).astype(np.int64).tolist()
    z[int(x.argmax())] += Q-sum(z)
    assert min(z) >= 0 and sum(z)==Q
    return z

def certify(a, gated, n):
    """Primal and dual witnesses. Use Python integer arithmetic after rounding policies."""
    l = len(a)
    k = len(gated)
    alt = [j for j in range(8) if j not in gated]
    block = np.zeros((l+k*len(alt), l*k+k))
    for i in range(l):
        block[i,i*k:(i+1)*k] = 1
    for v,g in enumerate(gated):
        for j,r in enumerate(alt):
            t = l + v*len(alt) + j
            block[t,v:l*k:k] = (a[:,r]-a[:,g])/(n*S)
            block[t,l*k+v] = 1
    lp = linprog(np.r_[np.zeros(l*k),-np.ones(k)],block,
                 np.r_[np.ones(l),np.zeros(k*len(alt))],
                 bounds=[(0,None)]*(l*k)+[(None,None)]*k,
                 options={"primal_feasibility_tolerance": 1e-9,
                          "dual_feasibility_tolerance": 1e-9})
    assert lp.success
    msg = [grid(np.r_[t, max(0,1-t.sum())]) for t in lp.x[:l*k].reshape(l,k)]
    mix = [grid(t) for t in -lp.ineqlin.marginals[l:].reshape(k,len(alt))]
    a = a.tolist()
    low = sum(min(sum(msg[i][v]*(row[g]-row[r]) for i,row in enumerate(a))
                  for r in alt) for v,g in enumerate(gated))
    high = sum(max([0]+[row[g]*Q-sum(q*row[r] for q,r in zip(mix[v],alt))
                        for v,g in enumerate(gated)]) for row in a)
    assert 0 <= high-low < Q*S*n//10**7
    return low/(Q*S*n), high/(Q*S*n)

def panel(probe, test, dims, drop):
    p,npb=matrix(probe,dims,drop)
    t,nt=matrix(test,dims,drop)
    assert (npb, nt)==((6974,2877) if drop else (7080,2919))
    print("\nProbing",npb,"ID test", nt,"excluded incomplete rows",drop)
    print("Values in points per 100. Locked is the realized change for both fixed choice rules.")
    print("Model | blind | categories | probing bit on test | locked | optimized test interval | selected categories")
    idx=list(range(8))
    for g,name in enumerate(NAMES):
        alt=[i for i in idx if i!=g]
        policy=partition(p,idx,alt)
        a,b=compress(p,policy),compress(t,policy)
        lo,hi=certify(t,[g],nt)
        vals = [menu(t.sum(0,keepdims=True),idx)-menu(t.sum(0,keepdims=True),alt),
                menu(t,idx)-menu(t,alt),menu(b,idx)-menu(b,alt),locked(a,b,idx,alt)]
        print(name,*(f'{x*100/(S*nt):.6f}' for x in vals),f'[{100*lo:.8f},{100*hi:.8f}]',
              *(d for i,d in enumerate(dims) if policy[i]))
    for gate in ([0,1],[0,1,2],[6,7]):
        alt=[i for i in idx if i not in gate]
        lo,hi=certify(t,gate,nt)
        B,C=max(t.sum(0)[alt])/(nt*S),max(t.sum(0))/(nt*S)
        O,H=menu(t,alt)/(nt*S),menu(t,idx)/(nt*S)
        m,k=len(alt),len(gate)
        assert max(C-B,H-O) <= hi+1e-10 and lo <= min(H-B, ((m-1)*k*C+H-O)/m)+1e-10
        print("Joint block",gate,"B C O H, then optimal fee bounds",*[f'{100*x:.8f}' for x in (B,C,O,H,lo,hi)])
    if drop:
        for g in [2,3]:
            alt=[i for i in idx if i!=g]
            mask=partition(p,idx,alt)
            grouped=compress(t,mask)
            print("Detailed model", NAMES[g])
            print("Same message, different single model withdrawals")
            for i in (0,2,3):
                kept=[j for j in idx if j!=i]
                print(NAMES[i],100*(menu(grouped,idx)-menu(grouped,kept))/(nt*S),
                      "locked",100*locked(compress(p,mask),grouped,idx,kept)/(nt*S))
            print("Signal cell contributions per 100", grouped*100/(nt*S))
            for tag,x in [('blind',t.sum(0,keepdims=True)),('all categories',t),('one bit',grouped)]:
                print(tag,"gross and fallback", menu(x,idx)*100/(nt*S), menu(x,alt)*100/(nt*S))
            print("Gated model scores minus best other by category, contributions per 100")
            print(dict(zip(dims, map(float,(t[:,g]-t[:,alt].max(axis=1))*100/(nt*S)))))

if __name__ == "__main__":
    path=Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'data'
    path.mkdir(exist_ok=True)
    probe,test=read(path,'probing'),read(path,'test')
    assert not (set(probe) & set(test))
    dims=sorted({d for d,_ in probe.values()})
    assert len(dims)==9 and set(dims)=={d for d,_ in test.values()}
    panel(probe,test,dims,True)
    panel(probe,test,dims,False)
