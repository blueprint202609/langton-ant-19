"""python3 fold_all.py boards.json 0 1 out.jsonl : prove each start with fold.py of nasqret/langton"""
import sys,os,json,time
sys.path.insert(0,os.environ['LANGTON_TOOLS'])   # the tools/ folder of a clone of https://github.com/nasqret/langton
import fold
from multiprocessing import Pool
def one(b):
    if 'cells' in b: b=dict(id=b['name'],ant=b['start'][:2],heading=b['start'][2],black=b['cells'])
    t=time.time()
    import signal
    def al(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,al); signal.alarm(45)
    try: c,f=fold.search(b,limit=640000); return b['id'],'proved',time.time()-t
    except fold.Highway as h: return b['id'],'highway %d'%h.onset,time.time()-t
    except TimeoutError: return b['id'],'timeout',time.time()-t
    except fold.Rejected as w: return b['id'],'no: %s'%w,time.time()-t
if __name__=='__main__':
    B=json.load(open(sys.argv[1])); i,n=int(sys.argv[2]),int(sys.argv[3]); out=open(sys.argv[4],'a')
    with Pool(4) as p:
        for r in p.imap_unordered(one,B[i::n]): out.write(json.dumps(r)+'\n'); out.flush()
