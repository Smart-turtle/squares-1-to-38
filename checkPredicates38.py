"""Finite differential tests on the actual predicates in prove38.py.

Run python -I -S -B -X utf8 checkPredicates38.py with a C++20 compiler.
This checks the gates, not the coverage of the global enumeration.
"""
import ast, ctypes as C, hashlib, itertools, json, os, shutil, subprocess
import tempfile, random, sys
from collections import Counter
from pathlib import Path
from bisect import bisect_right

if not __debug__:
    raise RuntimeError('Use normal Python with assertions')
P = Path(__file__).resolve().parent
original = (P/'prove38.py').read_bytes()
assert hashlib.sha256(original).hexdigest() == '8d05d9499cb2bc4874cffbebbe59eae19e2ac5b00c0ace4ed0654f07dcbd37fd'
sources = [ast.literal_eval(n.value) for n in ast.parse(original).body
           if isinstance(n, ast.Assign) and any(getattr(t,'id',None)=='cpp' for t in n.targets)]
assert len(sources)==1
# All code above the bridge below is byte-for-byte the original cpp string.
bridge = r"""
API unsigned long long probes(int t,int d,int h,const int* ends,Word free,
  Word use,int cash,int money,int horizon,Word edges,Word must,Word* extra){
  Search q{};
  q.w=t+d; q.h=h; q.must=must; q.mode=512;
  Word dates=0;int room=h;
  for(int j=1;j<=38;++j){
    q.end[t+j]=ends[j];room-=ends[j];
    if(ends[j])dates|=item(j);
  }
  extra[0]=attainable(free);
  extra[1]=q.suffix(d,edges,free);
  if(!free)return 63;
  int low=room<64?price(attainable(use),room):0;
  int f=low*less(horizon,lsb(dates|use))<=money
        && q.ramp(t,dates,free,room,money,horizon,low);
  int b=q.pair(t,dates,free,room);
  int L=sum(free),p=msb(free),r=msb(free^item(p));
  q.mode=8;
  int g=d>100 || q.lanes(t,dates,free,room,cash,L);
  q.mode=16;
  int a=d>100 || q.lanes(t,dates,free,room,cash,L);
  int l=d>100 || q.modulo(t,dates,free,cash,p,p,L-p);
  int m=d>100 || r<1 || p>=2*r || q.modulo(t,dates,free,cash,r,r+p,L-r);
  return f+2*b+4*g+8*a+16*l+32*m;
}
"""

def compile_bridge(folder):
    cc=os.environ.get('CXX') or shutil.which('clang++') or shutil.which('g++')
    if not cc: raise SystemExit('Supply CXX pointing to clang++ or g++')
    fname=folder/'test.cpp'
    fname.write_text(sources[0]+bridge,encoding='ascii')
    dll=folder/('test.dll' if sys.platform=='win32' else 'test.so')
    flags=['-std=c++20','-O3','-fno-rtti','-fno-exceptions','-shared']
    if sys.platform!='win32': flags+=['-fPIC']
    subprocess.run([cc,*flags,str(fname),'-o',str(dll)],check=True)
    lib=C.CDLL(str(dll))
    lib.initialize12.argtypes=[]
    lib.initialize12.restype=None
    lib.initialize12()
    i=C.c_int32; u=C.c_uint64
    lib.probes.argtypes=[i,i,i,C.POINTER(i),u,u,i,i,i,u,u,C.POINTER(u)]
    lib.probes.restype=u
    return lib

def sums(sizes):
    result={0}
    for s in sizes: result.update([x+s for x in result])
    return sorted(result)

def mask(sizes):
    return sum(2**s for s in set(sizes))

def price(all_sums,n):
    assert n>=0
    return n-all_sums[bisect_right(all_sums,n)-1]

names=('ramp','pair','lanes-space','lanes-pieces','modulo-largest','modulo-second')
stats=Counter()
rejects=Counter()
accepts=Counter()
strong=Counter()

def ramp_ref(caps,stock,use,horizon,all_sums,tag):
    # A constant interval ends at a capacity change, not at every column.
    # Before min(stock), no new piece has ended. At an increase v, the
    # amount newly started belongs to the subset sums of the full stock.
    # Return the original relaxed bound and an untruncated stronger one.
    first=price(sums(use),caps[0])
    wait=min(horizon,min(use,default=64),
             next((j for j,c in enumerate(caps) if c!=caps[0]),64))
    truncated=first*wait if caps[0]<64 else 0
    exact=first*wait
    scan=caps[:min(horizon,min(stock))]
    parts=[(k,len(list(g))) for k,g in itertools.groupby(scan)]
    bills=[0,0]
    bounds=[truncated,exact]
    prev=0
    prevlow=[0,0]; prevlen=0
    for idx,(cap,days) in enumerate(parts):
        lows=[first,first] if not idx else [price(all_sums,cap)]*2
        if cap>=64:lows[0]=0
        if idx:
            v=cap-prev
            if v<64 and v not in all_sums:
                opts=[q for q in all_sums if q<64]+[64]
                old=prevlow[0]
                # For excess over v only the left interval is charged.
                fee=min(prevlen*max(old,q-v)+(0 if q>v else days*(old+v-q)) for q in opts)
                candidate=bills[0]-prevlen*old+fee
                if candidate>max(bounds[0],bills[0]+days*lows[0]):
                    stats['strict two-interval improvement']+=1
                bounds[0]=max(bounds[0],candidate)
            old=prevlow[1]
            # Minimize over every possible added amount, charging BOTH
            # spans even if the new amount exceeds v.
            fee=min(prevlen*max(old,q-v)+days*max(0,old+v-q) for q in all_sums)
            bounds[1]=max(bounds[1],bills[1]-prevlen*old+fee)
        for i in range(2):
            bills[i]+=lows[i]*days
            bounds[i]=max(bounds[i],bills[i])
        prev=cap;prevlow=lows;prevlen=days
    assert bounds[0]<=bounds[1]
    return bounds

def pair_ref(caps,stock,h):
    # Directly try each ordered disjoint pair from the first batch of
    # largest pieces too tall to share one column.
    used=[]
    if len(caps)>100:return True
    for s in reversed(stock):
        if s<21:return True
        used.append(s)
        if sum(used)>h:
            assert len(used)>=2
            for x,y in itertools.permutations(used,2):
                if any(caps[j]>=x for j in range(len(caps)-x-y+1)):return True
            return False
    return True

def lane_ref(caps,stock,h,all_sums):
    # Row r is available from the first column with capacity > r.
    lengths=[len(caps)-bisect_right(caps,r) for r in range(h)]
    relaxed=sum(price(all_sums,k) for k in lengths if k<64)
    full=sum(price(all_sums,k) for k in lengths)
    ways={u+v for u in (1,*stock) for v in (1,*stock)}
    singles=Counter()
    count=0; full_count=0
    for k in lengths:
        if not k:continue
        if k==1 or (k in stock and singles[k]<k):
            singles[k]+=1
            count+=1;full_count+=1
        elif k in stock or k in ways:
            count+=2;full_count+=2
        else:
            count+=2 if 64<=k<=2*max(stock) else 3
            full_count+=3
    return (relaxed,full),(max(0,count-sum(stock)),max(0,full_count-sum(stock)))

def mod_ref(caps,stock,p):
    # Direct column sums: no backward scan and no grouping by cut points.
    options=sums(s for s in stock if s%p)
    total=options[-1]
    base=sum(s*(s//p) for s in stock)
    debt=exact=0
    for r in range(p):
        slack=sum(caps[r::p])-base
        if slack<0:return [None,None]
        due=price(options,slack)
        exact+=due
        if slack>=64 and slack<total:
            # Omission of all subset sums >=64 also applies when
            # searching from the high end by taking complements.
            due=min(due,max(0,64-(total-slack)))
        debt+=due
    return [debt,exact]

def check(lib,tag,t,d,h,ended,stock,must,first_allowed,horizon,budget=None):
    stock=tuple(sorted(stock))
    assert 0<d<=138-t and 0<horizon<=d and max(stock,default=0)<=min(h,d)
    assert all(1<=key<=min(38,d) and v>0 for key,v in ended.items())
    assert sum(ended.values())<=h<=138
    caps=[h-sum(n for j,n in ended.items() if j>k) for k in range(d)]
    use=tuple(s for s in stock if s<=caps[0] and s in first_allowed)
    small=sums(stock)
    possible=mask(s for s in small if s<64)
    e=tuple(range(39))
    residual=sums(s for s in stock if s in must)
    succ=mask(j for j in e if j<=d and (d-j>=128 or d-j in residual))
    stats[tag+' states']+=1
    if not stock:stats['empty stock']+=1
    if caps[0] in (63,64):stats['room '+str(caps[0])]+=1
    if d in (63,64):stats['width '+str(d)]+=1
    if max(ended.values(),default=0)>=64:stats['large release']+=1
    if d>=128:stats['wide edge']+=1
    release=(C.c_int32*39)(*[ended.get(j,0) for j in range(39)])
    extra=(C.c_uint64*2)()
    limits=[[0,0] for _ in names]
    if stock:
        limits[0]=ramp_ref(caps,stock,use,horizon,small,tag)
        if not pair_ref(caps,stock,h):limits[1]=[None,None]
        if d<=100:
            limits[2],limits[3]=lane_ref(caps,stock,h,small)
            for i,p in enumerate(reversed(stock[-2:])):
                if i and 2*p<=max(stock):continue
                if max(ended,default=0)>p:continue
                if p in ended:stats['old ends at period']+=1
                if d%p in ended:stats['old ends at remainder']+=1
                limits[4+i]=mod_ref(caps,stock,p)
    costs={0,13,26}
    for k,(x,y) in enumerate(limits):
        if x is None:
            assert y is None
        else:
            assert 0<=x<=y
            if x<y:strong[names[k]]+=1
            if x>0:costs.update((x-1,x))
    if budget is not None:
        cash,money=budget
        assert 0<=money<=cash==sum(caps)-sum(s*s for s in stock)
        # At the ACTUAL available budgets all six predicates must pass,
        # even without word truncation. These cases have known completions.
        for i,(x,y) in enumerate(limits):
            assert y is not None and y<=(cash if i else money),(tag,names[i],y,budget,t,stock)
    trials={(n,n) for n in costs} if tag!='tiny' else set()
    if budget is not None:trials.add(budget)
    for cash,money in sorted(trials):
        value=lib.probes(t,d,h,release,mask(stock),mask(use),cash,money,horizon,
                         mask(e),mask(must),extra)
        assert list(extra)==[possible,succ],(tag,'masks',d,stock,list(extra),possible,succ)
        for k,name in enumerate(names):
            limit=limits[k][0]
            expected=limit is not None and limit<=(cash if k else money)
            assert (value>>k)&1==expected,(tag,name,t,d,h,ended,stock,use,budget,cash,money,horizon,limits,value)
            if stock:(accepts if expected else rejects)[name]+=1
        if budget==(cash,money):
            assert value==63
            stats['valid budget']+=1
        stats['calls']+=1

def cut(lib,tag,width,h,z,t,full=False):
    # z is a genuine one-dimensional placement (verified column by column).
    free=sorted(s for s,x in z.items() if x>=t)
    dates=Counter()
    for s,x in z.items():
        if x<t<x+s:dates[x+s-t]+=s
    d=width-t
    gaps=[h-sum(s for s,x in z.items() if x<=k<x+s) for k in range(t,width)]
    assert min(gaps)>=0
    horizon=width//2-t if t<width//2 else d
    cash=sum(gaps)
    money=cash-13 if full and t<69 else sum(gaps[:horizon])
    a=min((s for s,x in z.items() if x==0),default=1)
    must={s for s in free if s>a}
    check(lib,tag,t,d,h,dates,free,must,free,horizon,(cash,money))

def real(lib):
    seen=set()
    for name in ('17','21A','23','29A'):
        for row in json.loads((P/('survivors'+name+'.json')).read_text(encoding='utf-8-sig'))['profiles']:
            assert len(row)==37 and tuple(row) not in seen
            seen.add(tuple(row))
            z=dict(enumerate(row,2))
            assert all(0<=x<=138-s for s,x in z.items())
            gaps=[138-sum(s for s,x in z.items() if x<=j<x+s) for j in range(138)]
            assert min(gaps)>=0 and sum(gaps)==26 and sum(gaps[:69])<=13
            events={0}|{x+s for s,x in z.items() if x+s<138}
            assert set(row)<=events
            for t in sorted(events):cut(lib,'ten',138,138,z,t,True)
    assert len(seen)==10

def small(lib):
    # Every assignment of starts (or absence) for sizes 2..5. Choose
    # the tightest feasible height for each nonempty assignment.
    for w in range(5,9):
        for row in itertools.product(*(range(-1,w-s+1) for s in range(2,6))):
            z={s:x for s,x in enumerate(row,2) if x>=0}
            if not z:continue
            h=max(sum(s for s,x in z.items() if x<=j<x+s) for j in range(w))
            stats['tiny layouts']+=1
            for t in range(w):cut(lib,'tiny',w,h,z,t)

def synthetic(lib):
    rng=random.Random(2049089)
    for i in range(14000):
        d=rng.choice([38,44,50,55,60,63,64,65,69,72,74,75,76,77,91,100,101,127,128,129,138,rng.randint(2,138)])
        t=138-d
        h=rng.choice([38,68,84,100,112,138,138])
        stock=sorted(rng.sample(range(2,min(d,38)+1),rng.randint(1,min(d-1,10))))
        if i%4==0:stock=sorted(set(stock)|set(range(30,39))) if d>=38 else stock
        old=Counter()
        room=rng.choice([0,1,2,6,13,26,33,63,64,65,h,rng.randint(0,h)])
        remaining=h-min(h,room)
        p=stock[-1]
        while remaining:
            v=rng.choice((remaining,rng.randint(1,remaining)))
            j=rng.choice((p,d%p or 1,rng.randint(1,p),rng.randint(1,min(d,38))))
            old[j]+=v
            remaining-=v
        must={s for s in stock if s>rng.randrange(1,18)}
        threshold=rng.randint(0,26) if i%3==0 else 0
        use=[s for s in stock if s>threshold]
        check(lib,'synthetic',t,d,h,old,stock,must,use,rng.choice((d,rng.randint(1,d))))

def main():
    with tempfile.TemporaryDirectory(prefix='gates38_') as path:
        lib=compile_bridge(Path(path))
        try:
            real(lib)
            small(lib)
            synthetic(lib)
        finally:
            if os.name=='nt':
                import _ctypes
                _ctypes.FreeLibrary(lib._handle)
    assert stats['tiny layouts']==sum((w*(w-1)*(w-2)*(w-3)-1) for w in range(5,9))
    assert stats['valid budget']==stats['ten states']+stats['tiny states']
    assert all(stats[k] for k in ('empty stock','room 63','room 64','old ends at period',
                                  'old ends at remainder','strict two-interval improvement','wide edge','large release'))
    assert all(accepts[n] and rejects[n] for n in names)
    assert (P/'prove38.py').read_bytes()==original
    print('Source',hashlib.sha256(original).hexdigest())
    for k,v in sorted(stats.items()):print(k,v)
    print('Decision | pass | reject | stronger untruncated states')
    for n in names:print(n,accepts[n],rejects[n],strong[n])
    print('All tested decisions matched. No feasible control was lost. This is not a global coverage proof.')

if __name__=='__main__':main()
