"""Check both remaining one-dimensional profiles in Normalize38.openPair.
Uses the two algorithms of checkSix with no node or time limits. The new
capacities start at 54. The normalized 16-square has already ended.
"""
import ctypes as c
import os, sys, shutil, subprocess, tempfile
from pathlib import Path
from random import Random
from collections import Counter
if not __debug__:raise RuntimeError("Run with assertions enabled")

CPP=r"""
using M=unsigned long long;
#ifdef _WIN32
#define API extern "C" __declspec(dllexport)
#else
#define API extern "C"
#endif
static_assert(sizeof(M)==8 && sizeof(int)==4);
inline M one(int s){return 1ULL<<s;}
inline int head(M m){return __builtin_ctzll(m);}
inline int big(M m){return 63-__builtin_clzll(m);}
inline int mn(int a,int b){return a<b?a:b;}

// Select a group at the current row. While considering a group, add its
// members in increasing order. Stop before the next capacity change or end.
struct Event {
 int w,h;int cap[130],load[130],ends[130]; M nodes=0,branches=0;
 int run(int i,M left,int budget) {
   ++nodes;
   if(!left) {
     for(int j=i;j<h;j++)budget-=cap[j]-load[j];
     return budget>=0;
   }
   if(i+big(left)>w)return 0;
   int j=i+1;
   while(j<w && cap[j]==cap[j-1] && !ends[j])++j;
   return fill(i,j,left,left,budget);
 }
 int fill(int i,int j,M left,M choose,int budget){
   ++branches;
   int room=cap[i]-load[i];
   int cost=room*(mn(h,j)-mn(h,i));
   // Total future slack is nonnegative by area. 'all' is maintained
   // separately so no loss in this band can exceed what remains.
   int bill=room*(j-i);
   if(cost<=budget && bill<=all) {
     all-=bill;
     if(run(j,left,budget-cost))return 1;
     all+=bill;
   }
   while(choose) {
     int s=head(choose);choose&=choose-1;
     if(s>room || i+s>w)break;
     int next=mn(j,i+s),gap=room-s;
     // All later members of this group have length >s. The next row
     // event therefore cannot precede 'next'. Only a relaxation is used
     // to price the remaining space. Discard sums above 63.
     if(gap>0 && gap<64){
       M choices=1;
       for(M z=choose;z;z&=z-1)choices|=choices<<head(z);
       int waste=gap-big(choices&(~0ULL>>(63-gap)));
       if(waste*(next-i)>all || waste*(mn(next,h)-mn(i,h))>budget)continue;
     }
     bool ok=true;
     for(int k=i;k<i+s;k++)if(cap[k]-load[k]<s){ok=false;break;}
     if(!ok)continue;
     ++ends[i+s];
     for(int k=i;k<i+s;k++)load[k]+=s;
     if(fill(i,next,left^one(s),choose,budget))return 1;
     for(int k=i;k<i+s;k++)load[k]-=s;
     --ends[i+s];
   }
   return 0;
 }
 int all;
};

// Independent version. Treat the profile itself as remaining capacity.
// Jump to the next increase, and generate group members in decreasing
// order. A start at a decrease is unnecessary after left compression.
// No sum table, occupancy arrays, or expiry queues are used here.
struct Wave {
 int w,h,q[130];M nodes=0,branches=0;
 int visit(int i,M left,int all,int front){
   ++nodes;
   if(!left){
     for(int k=i;k<h;k++)front-=q[k];
     return front>=0;
   }
   if(i+big(left)>w)return 0;
   return group(i,left,left,all,front);
 }
 int group(int i,M left,M options,int all,int front){
   ++branches;
   int fee=0,early=0,t=i;
   // With no more starts at i the first later start requires an increase.
   // Stop scanning as soon as the cost forces another start at i.
   do{
     fee+=q[t];if(t<h)early+=q[t];
     ++t;
   }while(t<w && q[t]<=q[t-1] && fee<=all && early<=front);
   if(fee<=all&&early<=front&&visit(t,left,all-fee,front-early))return 1;
   while(options){
     int s=big(options);options^=one(s);
     if(i+s>w||s>q[i])continue;
     int k=i;
     while(k<i+s && q[k]>=s)++k;
     if(k<i+s)continue;
     for(int r=i;r<k;++r)q[r]-=s;
     if(group(i,left^one(s),options,all,front))return 1;
     for(int r=i;r<k;++r)q[r]+=s;
   }
   return 0;
 }
};
API int cover(int w,int h,const int *cap,M labels,int budget,int method,M *counts){
 if(w<1 || w>128 || h<0 || h>w || budget<0 || budget>65536 ||
    (labels>>40) || (labels&1) || method<0 || method>1)return -1;
 Event a{};Wave b{};a.w=b.w=w;a.h=b.h=h;
 int slack=0;
 for(int j=0;j<w;j++){
   if(cap[j]<0||cap[j]>150)return -2;
   a.cap[j]=b.q[j]=cap[j];slack+=cap[j];
 }
 for(M z=labels;z;z&=z-1)slack-=head(z)*head(z);
 if(slack<0){counts[0]=counts[1]=0;return 0;}
 a.all=slack;
 int r=method?b.visit(0,labels,slack,budget):a.run(0,labels,budget);
 counts[0]=method?b.nodes:a.nodes;
 counts[1]=method?b.branches:a.branches;
 return r;
}
"""
def compile_in(p):
    source=p/'six.cpp'
    source.write_text(CPP,encoding='utf8')
    name=p/('six.dll' if os.name=='nt' else 'six.so')
    compiler=os.environ.get('CXX') or shutil.which('clang++') or shutil.which('g++')
    if not compiler:raise RuntimeError('Set CXX to a C++17 compiler executable')
    cmd=[compiler,'-std=c++17','-O3','-fno-exceptions','-fno-rtti','-shared','-Wall','-Wextra','-Werror']
    if os.name!='nt':cmd+=['-fPIC']
    if os.name=='nt' and 'elan' in str(compiler) and 'clang' in str(compiler):
        cmd+=['-fuse-ld=lld','-L'+str(Path(compiler).parent.parent/'lib')]
    subprocess.run(cmd+[str(source),'-o',str(name)],check=True)
    return name

def evaluate(lib,w,h,cap,sides,budget,method):
    assert len(cap)==w and all(1<=s<=39 for s in sides)
    lab=sum(1<<s for s in set(sides))
    assert len(set(sides))==len(sides)
    out=(c.c_uint64*2)()
    r=lib.cover(w,h,(c.c_int*w)(*cap),lab,budget,method,out)
    assert r==0 or r==1
    return bool(r),list(out)

def plain(w,h,cap,sides,budget):
    # Direct placements, including unsupported start rows and idle rows.
    q=cap.copy()
    def rec(k):
        if k==0:return sum(q[:h])<=budget
        s=sides[k-1]
        for i in range(w-s+1):
            if min(q[i:i+s])<s:continue
            for j in range(i,i+s):q[j]-=s
            if rec(k-1):return True
            for j in range(i,i+s):q[j]+=s
        return False
    return rec(len(sides))

def examples(lib):
    rd=Random(457810)
    totals=Counter()
    for k in range(2000):
        w=rd.randint(2,10);h=rd.randint(0,w)
        S=sorted(rd.sample(range(1,w+1),rd.randint(1,min(5,w))))
        cap=[rd.randrange(0,3) for j in range(w)]
        for s in S:
            t=rd.randint(0,w-s)
            for j in range(t,t+s):cap[j]+=s
        d=sum(cap[:h])
        if k%3:
            d=rd.randrange(0,2*w+1)
            for _ in range(rd.randint(1,3)):
                j=rd.randrange(w)
                cap[j]=max(0,cap[j]-rd.randint(0,3))
        expected=plain(w,h,cap,S,d)
        for method in (0,1):
            val,_=evaluate(lib,w,h,cap,S,d,method)
            assert val==expected,(w,h,S,cap,d,method)
        totals[expected]+=1
    print('Direct placement tests',totals[True],'positive,',totals[False],'negative')

def two(lib):
    S=[s for s in range(4,30) if s not in (16,27)]
    for r in (36,37):
        cap=[16]*9+[47]*2+[104-r]*2+[138-r]*(r-2)+[65+r]*(73-r)
        assert len(cap)==84 and sum(cap)-sum(s*s for s in S)==23
        for method in (0,1):
            val,nums=evaluate(lib,84,15,cap,S,10,method)
            assert not val
            print(('Event','Wave')[method],r,val,*nums,flush=True)
    print("Two 84-row cases rejected by both searches")
def main():
    with tempfile.TemporaryDirectory(prefix='ch38_')as tmp:
        p=Path(tmp)
        module=compile_in(p)
        lib=c.CDLL(str(module))
        try:
            lib.cover.argtypes=[c.c_int,c.c_int,c.POINTER(c.c_int),c.c_uint64,c.c_int,c.c_int,c.POINTER(c.c_uint64)]
            lib.cover.restype=c.c_int
            examples(lib)
            two(lib)
        finally:
            if os.name=='nt':
                import _ctypes
                _ctypes.FreeLibrary(lib._handle)
if __name__=='__main__':main()
