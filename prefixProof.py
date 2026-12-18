"""Verify contradictions from short prefixes of the ten projections.
This verifier does not search for the projections themselves."""
from itertools import permutations
from pathlib import Path
import json
P=Path(__file__).resolve().parent
if not __debug__:raise SystemExit('Enable assertions')

# Each tuple records a column number and a LOWER bound on the tiles through it.
# These bounds are verified separately from the vertical enumeration.
DATA={
 '17':[
 (0, (17,19,31,34,37)),
 (19,(16,20,31,34,37)), (31,(16,20,28,34,37)),
 (34,(13,14,20,26,28,37)),
 (39,(13,14,21,26,28,36)), (47,(21,26,27,28,36)), (60,(22,23,27,30,36))],
 '21':[
 (0,(21,22,29,32,34)), (21,(8,11,22,29,32,34)),
 (22,(8,11,24,29,32,34)), (29,(11,17,18,24,32,34)),
 (32,(17,18,19,24,25,34))],
 '23A':[
 (0,(23,25,29,30,31)), (24,(7,12,25,29,30,31)),
 (25,(7,12,26,29,30,31)), (29,(7,8,12,24,26,30,31)),
 (30,(8,12,24,26,31,36)), (32,(4,6,8,12,22,24,26,36))],
 '23B':[
 (0,(23,25,29,30,31)), (24,(6,7,8,25,29,30,31)),
 (25,(6,7,8,27,29,30,31)), (29,(7,8,27,30,31,34)),
 (30,(8,27,31,34,37))],
 '29':[
 (0,(29,35,36,38)), (31,(6,23,35,36,38)),
 (36,(12,23,31,34,38)),
 (48,(18,23,28,31,34))]}
CORNERS={'23A':{25,30},'29':{35}}
def vectors():
 d={k:[] for k in DATA}
 for name,n in [('17',1),('21A',2),('23',6),('29A',1)]:
  src=json.loads((P/('survivors'+name+'.json')).read_text(encoding='utf-8-sig'))
  assert src['ret']==0 and src['count']==n==len(src['profiles'])
  for i,row in enumerate(src['profiles'],1):
   tag='23B' if name=='23' and i<=4 else '23A' if name=='23' else name.rstrip('A')
   assert len(row)==37 and all(type(x)is int and 0<=x<=138-s for s,x in enumerate(row,2))
   d[tag].append(dict(enumerate(row,2)))
 assert len(set(tuple(r.values()) for rows in d.values()for r in rows))==10
 return d

def initial(z,K):
 # Only use starts below K. Every placement mentioned below has
 # a real start at least the compressed start.
 used={s:x for s,x in z.items()if x<K}
 room=[13]
 for j in range(K):
  load=sum(s for s,x in used.items() if x<=j<x+s)
  assert 0<=load<=138
  room.append(room[-1]-(138-load))
 assert min(room)>=0
 return used,room

def check_columns(tag,z):
 cols=DATA[tag]
 K=cols[-1][0]+1
 used,room=initial(z,K)
 assert K<=69
 assert tuple(s for s,x in used.items()if x==0)==cols[0][1] and sum(cols[0][1])==138
 for j,A in cols:
  assert sum(A)<=138 and tuple(sorted(set(A)))==A
  for s in A:
   x=used[s]
   k=min(x+s,K)
   assert x<=j<k
   if (j+1-x)*s>room[k]:continue
   # Only 8 in group 21 and 6 in group 23B need a second argument.
   assert (tag,s) in [('21',8),('23B',6)] and x+s==29
   assert (29-x)*s>room[29]
   later=dict(cols)[29]
   assert s not in later and sum(later)+s>138
   for t in later:
    assert used[t]<=29<used[t]+t and t*(30-used[t])>room[30]
   # Missing column j requires starting after x, but no later than 28.
   # Such a shift necessarily covers column 29.
 if tag in CORNERS:
  a=min(cols[0][1])
  assert a>=14
  eligible={s for s,x in used.items()if s>a}
  left={s for s in range(a+1,39) if s not in used}
  sums={0}
  for s in left:sums|={u+s for u in sums}
  def continues(x):
   if x>=K:return 138-x in sums
   return any(continues(x+s) for s in eligible if used[s]==x)
  actual={s for s in cols[0][1]if s>a and continues(s)}
  assert actual==CORNERS[tag]
 return K
def put(A,y):
 # Insert each new tile at every integer height not intersecting fixed
 # tiles through this column. A gap in the selected column is allowed.
 old=sorted((y[s],y[s]+s) for s in A if s in y)
 gaps=[]
 h=0
 for u,v in old+[(138,138)]:
  if u<h:return
  if u>h:gaps.append((h,u))
  h=v
 todo=sorted((s for s in A if s not in y),reverse=True)
 def visit(i,empty):
  if i==len(todo):
   yield y.copy()
   return
  s=todo[i]
  for j,(a,b) in enumerate(empty):
   for t in range(a,b-s+1):
    y[s]=t
    yield from visit(i+1,empty[:j]+[(a,t),(t+s,b)]+empty[j+1:])
    del y[s]
 yield from visit(0,gaps)

def sweep(cols,corners=None):
 face=cols[0][1]
 assert sum(face)==138
 states=[]
 for order in permutations(face):
  if corners is not None and order[0]not in corners:continue
  h=0;y={}
  for s in order:
   y[s]=h;h+=s
  states.append(y)
 counts=[len(states)]
 for j,A in cols[1:]:
  states=[z for y in states for z in put(A,y)]
  counts.append(len(states))
 return states,counts

def endpoints(states,face):
 return sorted({tuple(sorted((s,t)))for y in states for s in face if y[s]==0
                for t in face if y[t]+t==138})


def sums_of(A):
 sums={0}
 for s in A:sums|={n+s for n in sums}
 return sums

def replaceable(A,B):
 U,V=set(A)-set(B),set(B)-set(A)
 x,y=138-sum(A),138-sum(B)
 assert x>=0 and y>=0 and U and V
 # Heights below a common tile: p + unused_A = q + unused_B.
 possible={(p,q)for p in sums_of(U)for q in sums_of(V)if -x<=p-q<=y}
 assert possible=={(0,0),(sum(U),sum(V))}
 return U,V

def segment(order,q):
 indices=[order.index(s)for s in q]
 return max(indices)-min(indices)+1==len(q)

def reduce_order(tag,cols):
 # Maintain only the order, ignoring every height and all hole positions.
 # At selected dates compare the new column to the original wall as well.
 first=cols[0][1]
 alive={(p,p) for p in permutations(first)}
 extras={'21':{22},'23A':{25,29},'23B':{25}}
 stages=[len(alive)]
 for (i,A),(j,B) in zip(cols,cols[1:]):
  U,V=replaceable(A,B)
  if j in extras.get(tag,set()):F,_=replaceable(first,B)
  if tag=="23A" and i==29:cross,_=replaceable(A,dict(cols)[32])
  nxt=set()
  for wall,p in alive:
   if tag=="23A" and i==29 and not segment(p,cross):continue
   if j in extras.get(tag,set()) and not segment(wall,F):continue
   if not segment(p,U):continue
   k=min(p.index(s)for s in U)
   for w in permutations(sorted(V)):
    q=p[:k]+w+p[k+len(U):]
    nxt.add((wall,q))
  stages.append(len(nxt))
  alive=nxt
 faces=sorted({tuple(sorted((p[0],p[-1])))for p,q in alive})
 print(tag,'order proof',stages,'initial endpoints',faces)
 if tag in CORNERS:
  assert faces==([(29,31)] if tag=='23A' else [(29,38)])
  assert all(first[0] not in CORNERS[tag]for first,_ in alive)
 else:assert not alive

def table_rows():
 tagname={'17':'17','21':'21','23A':'23 甲','23B':'23 乙','29':'29'}
 def line(tag,i,j):
  cols=dict(DATA[tag])
  A,B=cols[i],cols[j]
  U,V=replaceable(A,B)
  fmt=lambda q:','.join(map(str,sorted(q)))
  return f'| {tagname[tag]} | {i} → {j} | {fmt(U)} | {fmt(V)} | {138-sum(A)} → {138-sum(B)} |'
 primary=[line(t,i,j)for t,x in DATA.items()for (i,_),(j,_)in zip(x,x[1:])]
 extra=[line(tag,i,j)for tag,i,j in [('21',0,22),('23A',0,25),('23A',0,29),('23B',0,25),('23A',29,32)]]
 return primary,extra

def check():
 a,b=table_rows()
 lines=(P/'短前缀复核.md').read_text(encoding='utf-8-sig').splitlines()
 assert len(a)==22 and len(b)==5 and [l for l in lines if l.startswith('| ')and '→'in l]==a+b
 print('Checked the 22 successive and five additional replacements in the written proof.')
 rows=vectors()
 for tag,cols in DATA.items():
  for z in rows[tag]:K=check_columns(tag,z)
  reduce_order(tag,cols)
  states,counts=sweep(cols)
  ends=endpoints(states,cols[0][1])
  print(tag,'prefix',K,'orientations and heights',counts,'wall endpoints',ends)
  if tag in CORNERS:
   assert ends==([(29,31)] if tag=='23A' else [(29,38)])
   states,counts=sweep(cols,CORNERS[tag])
   print(tag,'with corner restriction',counts)
  assert not states
 print('All ten listed vectors excluded using only the compressed starts below the indicated cut.')
 print('This test does not enumerate the horizontal projections.')

if __name__=='__main__':check()
