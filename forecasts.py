"""Sensitivity check. The category is public, and a forecast label can be disclosed."""
from replay import ROOT, read, S, URL, partition, compress, menu, locked, NAMES
import numpy as np
import sys, csv, hashlib, urllib.request
from pathlib import Path

def calculate(path):
    f = path/'signal_rows.csv'
    digest = "8a8c4b76ed67c3fbc147e16668c3870d25c2fc05b4510dcf33dee4e8e18214bf"
    if not f.exists():
        raw = urllib.request.urlopen(URL+'/experiments_x/X12b_llm_signal/'+f.name, timeout=80).read()
        assert hashlib.sha256(raw).hexdigest()==digest
        f.write_bytes(raw)
    assert hashlib.sha256(f.read_bytes()).hexdigest()==digest
    matrices={s:read(path,s) for s in ('probing','test')}
    with f.open() as fh:
        rows=list(csv.DictReader(fh))
    assert len(set(r['task_id'] for r in rows))==len(rows)==1200
    dims=sorted({r['dimension'] for r in rows})
    labels=['easy','medium','hard']
    assert len(dims)==6
    tables=np.zeros((2,len(dims),3,8),dtype=np.int64)
    counts=np.zeros((2,len(dims),3),dtype=np.int64)
    for row in rows:
        j=['probing','id_test'].index(row['split'])
        d,obs=matrices[['probing','test'][j]][row['task_id']]
        assert d==row['dimension'] and row['parse_ok']=='True' and row['imputed']=='False'
        if any(m[1] for m in obs.values()):
            continue
        index=(j,dims.index(d),labels.index(row['label']))
        tables[index]+=[obs[m][0] for m in NAMES]
        counts[index]+=1
    nt=counts[1].sum()
    print("Rows per split",counts.sum((1,2)), "by public category and forecast",dims,labels)
    print(counts)
    print("Model | fitted test category, all labels, selected bit | locked test category, all labels, selected bit | cells missing probing support")
    idx=list(range(8))
    for g,name in enumerate(NAMES):
        alt=[i for i in idx if i!=g]
        totals=np.zeros(6,dtype=np.int64)
        missing=np.zeros(3,dtype=np.int64)
        for d in range(len(dims)):
            t,v=tables[:,d]
            mask=partition(t,idx,alt)
            for i,A in enumerate((np.ones((1,3),int),np.eye(3,dtype=int),np.stack([mask,1-mask]))):
                probe,test=A@t,A@v
                k=A@counts[0,d]==0
                missing[i]+=(A@counts[1,d])[k].sum()
                probe[k]=t.sum(0) # fall back to public category if unseen
                totals[i]+=menu(test,idx)-menu(test,alt)
                totals[3+i]+=locked(probe,test,idx,alt)
        print(name,*(f"{x:.4f}" for x in totals*100/(nt*S)),missing)
if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'data'
    path.mkdir(exist_ok=True)
    calculate(path)
