import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset

/- MSE 2049089. Given two distinct four-tile full columns and two distinct
   four-tile full rows, including the starting walls, locate the 16-square.
   The subsequent reduction to six one-dimensional profiles is unconditional.
   A further two-axis normalization reduces the residual question to two
   84-row profiles. Exclusion needs the explicit openPair premise. -/

namespace Size139
def packs (W : ℝ) : Prop :=
  ∃ x y : Fin 38 → ℝ,
    (∀ i, 0 ≤ x i ∧ x i + ((i.val:ℝ)+1) ≤ W ∧ 0 ≤ y i ∧ y i + ((i.val:ℝ)+1) ≤ W) ∧
    (∀ i j, i ≠ j → x i + ((i.val:ℝ)+1) ≤ x j ∨ x j + ((j.val:ℝ)+1) ≤ x i ∨
      y i + ((i.val:ℝ)+1) ≤ y j ∨ y j + ((j.val:ℝ)+1) ≤ y i)
end Size139

namespace Squares38
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 36000
section
variable {I : Type*} {S : Finset I}
variable {x s : I → ℕ} {W : ℕ}

def active (S : Finset I) (x s : I → ℕ) (k : ℕ) :=
  S.filter (fun i => x i ≤ k ∧ k < x i + s i)

theorem count (ok : ∀ i ∈ S, x i + s i ≤ W) :
    (∑ k ∈ range W, (active S x s k).card) = ∑ i ∈ S, s i := by
  have one (k : ℕ) : (active S x s k).card =
      ∑ i ∈ S, if x i ≤ k ∧ k < x i+s i then 1 else 0 := by
    rw [← sum_filter]
    simp [active]
  simp_rw [one]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have a : (range W).filter (fun t => x i ≤ t ∧ t < x i + s i) =
      Ico (x i) (x i+s i) := by
    ext t
    have := ok i hi
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter,a]
  simp

end

variable {Y : ℕ → ℕ} {A : Finset ℕ} {s t : ℕ}
structure Strip (Y : ℕ → ℕ) (S : Finset ℕ) : Prop where
  total : (∑ i ∈ S, i) = 138
  inside : ∀ i ∈ S, 0 < i ∧ Y i + i ≤ 138
  separate : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Y i + i ≤ Y j ∨ Y j + j ≤ Y i

theorem covered (h : Strip Y A) :
    ∀ k < 138, (active A Y id k).card = 1 := by
  have cap (k : ℕ) : (active A Y id k).card ≤ 1 := by
    rw [card_le_one]
    intro i p j q
    obtain ⟨mi,ei,fi⟩ := mem_filter.mp p
    obtain ⟨mj,ej,fj⟩ := mem_filter.mp q
    by_contra ne
    have := h.separate i mi j mj ne
    simp only [id] at fi fj
    omega
  intro k hk
  by_contra neq
  have lt : ∑ t ∈ range 138, (active A Y id t).card < ∑ _t ∈ range 138, 1 :=
    sum_lt_sum (fun t _ => cap t) ⟨k,mem_range.mpr hk,lt_of_le_of_ne (cap k) neq⟩
  rw [Squares38.count (s:=id) (fun i hi => (h.inside i hi).2)] at lt
  simp only [id,h.total,sum_const,card_range,smul_eq_mul,mul_one,lt_self_iff_false] at lt

theorem reverse (h : Strip Y A) : Strip (fun i => 138 - (Y i+i)) A := by
  refine ⟨h.total,?_,?_⟩
  · intro k hk
    have := h.inside k hk
    omega
  · intro k hk r hr ne
    have := h.inside k hk
    have := h.inside r hr
    have := h.separate k hk r hr ne
    omega

theorem atLevel (h : Strip Y A) {k : ℕ} (hk : k < 138) :
    ∃ t ∈ A, Y t ≤ k ∧ k < Y t + t := by
  have pos := covered h k hk
  have ne : (active A Y id k).Nonempty := card_pos.mp (by omega)
  obtain ⟨t,ht⟩ := ne
  exact ⟨t,mem_filter.mp ht⟩

theorem support (h : Strip Y A) (hs : s ∈ A) :
    Y s = 0 ∨ ∃ t ∈ A, t ≠ s ∧ Y t + t = Y s := by
  by_cases zero : Y s = 0
  · exact Or.inl zero
  have hi := h.inside s hs
  obtain ⟨t,ht,lower,upper⟩ := atLevel h (k := Y s - 1) (by omega)
  have ne : t ≠ s := by intro eq; subst t; omega
  have dis := h.separate t ht s hs ne
  exact Or.inr ⟨t,ht,ne,by omega⟩

theorem ceiling (h : Strip Y A) (hs : s ∈ A) :
    Y s + s = 138 ∨ ∃ t ∈ A, t ≠ s ∧ Y t = Y s + s := by
  by_cases top : Y s + s = 138
  · exact Or.inl top
  have hi := h.inside s hs
  obtain ⟨t,ht,lower,upper⟩ := atLevel h (k := Y s + s) (by omega)
  have ne : t ≠ s := by intro eq; subst t; omega
  have dis := h.separate t ht s hs ne
  exact Or.inr ⟨t,ht,ne,by omega⟩

def need (k : ℕ) : ℕ := 138*k - (if k ≤ 69 then 13 else 26)
def mass (x : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ s ∈ Icc 2 38, min s (k - x s) * s
end Squares38

namespace Count38
open Finset Squares38
set_option maxHeartbeats 5500000
set_option maxRecDepth 28000

abbrev Axis := ℕ → ℕ
def pieces := Icc 2 38
def inside (x : Axis) : Prop := ∀ s ∈ pieces, x s+s ≤ 138
def sep (x y : Axis) : Prop := ∀ i ∈ pieces, ∀ j ∈ pieces, i ≠ j →
  x i+i ≤ x j ∨ x j+j ≤ x i ∨ y i+i ≤ y j ∨ y j+j ≤ y i
def load (x : Axis) (j : ℕ) := ∑ s ∈ active pieces x id j, s
def ending (x : Axis) : Prop :=
  ∀ s ∈ pieces, 0 < x s → ∃ t ∈ pieces, x t + t = x s
def edge (x : Axis) : Prop := ∃ a ∈ pieces, x a = 0 ∧
  (a ≤ 13 ∨ ∃ B : Finset ℕ, B ⊆ pieces ∧ (∀ i ∈ B, a < i) ∧
    ∀ j < 138, (active B x id j).card = 1)
def eligible (x : Axis) : Prop :=
  inside x ∧ (∀ j < 138, load x j ≤ 138) ∧ 9509 ≤ mass x 69 ∧ ending x ∧ edge x

variable {x y : Axis} {i j k : ℕ}
theorem bounds (hi : i ∈ pieces) : 2 ≤ i ∧ i ≤ 38 := mem_Icc.mp hi

theorem flip (h : sep x y) : sep y x := by
  intro s hs t ht ne
  have := h s hs t ht ne
  tauto

theorem separateAt (h : sep x y) (hi : i ∈ active pieces x id k)
    (hj : j ∈ active pieces x id k) (ne : i ≠ j) : y i+i ≤ y j ∨ y j+j ≤ y i := by
  obtain ⟨m,u,v⟩ := mem_filter.mp hi
  obtain ⟨n,w,z⟩ := mem_filter.mp hj
  have := h i m j n ne
  simp only [id] at v z
  omega

theorem capacity (b : inside y) (h : sep x y) (k : ℕ) : load x k ≤ 138 := by
  let A := active pieces x id k
  have each (t : ℕ) : (active A y id t).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨m,u,v⟩ := mem_filter.mp hi
    obtain ⟨n,w,z⟩ := mem_filter.mp hj
    by_contra ne
    have := separateAt h m n ne
    simp only [id] at v z
    omega
  have eq := Squares38.count (S:=A) (s:=id) (x:=y) (W:=138)
    (fun s m => b s (mem_filter.mp m).1)
  calc
    load x k = ∑ j ∈ range 138, (active A y id j).card := eq.symm
    _ ≤ ∑ _j ∈ range 138, 1 := sum_le_sum fun j _ => each j
    _ = 138 := by simp

theorem area (x : Axis) (k : ℕ) :
    (∑ j ∈ range k, load x j) = mass x k := by
  have term (j : ℕ) : load x j =
      ∑ s ∈ pieces, if x s ≤ j ∧ j < x s + s then s else 0 := by
    simp [load,active,sum_filter]
  simp_rw [term]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have eq : (range k).filter (fun j => x s ≤ j ∧ j < x s+s) =
      Ico (x s) (min k (x s+s)) := by
    ext t
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter,eq,sum_const,Nat.card_Ico,smul_eq_mul]
  rw [show min k (x s+s)-x s = min s (k-x s) by omega]

theorem total (b : inside x) : mass x 138 = 19018 := by
  have stock : (∑ s ∈ pieces, s*s) = 19018 := by decide +kernel
  refine Eq.trans ?_ stock
  refine sum_congr rfl fun s m => ?_
  have := b s m
  rw [min_eq_left (by omega : s ≤ 138-x s)]

theorem prefixBound (b : inside x) (cap : ∀ j, load x j ≤ 138)
    (half : 9509 ≤ mass x 69) (k : ℕ) (hk : k ≤ 138) : need k ≤ mass x k := by
  have step (n : ℕ) (le : k ≤ n) : mass x n ≤ mass x k + (n-k)*138 := by
    have sub : range k ⊆ range n := range_mono le
    rw [← area,← area,← sum_sdiff sub,add_comm]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _t ∈ range n \ range k, 138 := sum_le_sum fun t _ => cap t
      _ = _ := by rw [sum_const,card_sdiff_of_subset sub,card_range,card_range,smul_eq_mul]
  unfold need
  split
  next h => have := step 69 h; omega
  next => have := step 138 hk; rw [total b] at this;omega

def rev (x : Axis) : Axis := fun i => 138 - (x i + i)
theorem orient (b : inside x) :
    ∃ z, (z = x ∨ z = rev x) ∧ inside z ∧ 9509 ≤ mass z 69 := by
  by_cases ok : 9509 ≤ mass x 69
  · exact ⟨x,.inl rfl,b,ok⟩
  have eq : mass x 69 + mass (rev x) 69 = 19018 := by
    rw [←total b]
    unfold mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s m => ?_
    have := b s m
    rw [← Nat.add_mul]
    unfold rev
    congr 1
    omega
  refine ⟨rev x,.inr rfl,?_,by omega⟩
  intro s m
  unfold rev
  have := b s m
  omega

theorem keep {z : Axis} (b : inside x) (e : z = x ∨ z = rev x) (h : sep x y) :
    sep z y := by
  rcases e with rfl|rfl
  · exact h
  intro i m j n ne
  have := h i m j n ne
  have a := b i m
  have c := b j n
  unfold rev
  omega

theorem integral (p : Size139.packs 138) : ∃ x y, inside x ∧ inside y ∧ sep x y := by
  obtain ⟨u,v,b,d⟩ := p
  let idx : ℕ → Fin 38 := fun s => ⟨(s-1)%38,Nat.mod_lt _ (by decide)⟩
  have index (s) (m : s ∈ pieces) : (idx s).val+1 = s := by
    have := bounds m
    unfold idx
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have length (s) (m : s ∈ pieces) : (((idx s).val:ℝ)+1) = s := by
    exact_mod_cast index s m
  let X : Axis := fun s => ⌊u (idx s)⌋₊
  let Y : Axis := fun s => ⌊v (idx s)⌋₊
  have cast (a : ℝ) (n : ℕ) (lo : 0 ≤ a) : ⌊a⌋₊ + n = ⌊a+n⌋₊ :=
    (Nat.floor_add_natCast lo n).symm
  have lim (s) (m : s ∈ pieces) : X s+s ≤ 138 ∧ Y s+s ≤ 138 := by
    obtain ⟨l,r,o,t⟩ := b (idx s)
    rw [length s m] at r t
    unfold X Y
    rw [cast _ _ l,cast _ _ o]
    exact ⟨le_trans (Nat.floor_mono r) (by norm_num), le_trans (Nat.floor_mono t) (by norm_num)⟩
  refine ⟨X,Y,fun s m => (lim s m).1,fun s m => (lim s m).2,?_⟩
  intro i m j n ne
  have diff : idx i ≠ idx j := fun e => ne (by rw [←index i m,e,index j n])
  have A := d _ _ diff
  rw [length i m,length j n] at A
  have I := b (idx i)
  have J := b (idx j)
  unfold X Y
  rw [cast _ _ I.1,cast _ _ J.1,cast _ _ I.2.2.1,cast _ _ J.2.2.1]
  rcases A with a | a | a | a
  · exact .inl (Nat.floor_mono a)
  · exact .inr (.inl (Nat.floor_mono a))
  · exact .inr (.inr (.inl (Nat.floor_mono a)))
  · exact .inr (.inr (.inr (Nat.floor_mono a)))

end Count38

namespace Count38
open Finset Squares38
set_option maxHeartbeats 5000000
set_option maxRecDepth 28000

variable {x y : Axis} {i j k : ℕ}

theorem settle (b : inside x) (half : 9509 ≤ mass x 69) (h : sep x y) :
    ∃ z, inside z ∧ 9509 ≤ mass z 69 ∧ sep z y ∧ ending z := by
  classical
  let P (n : ℕ) := ∃ z, inside z ∧ 9509 ≤ mass z 69 ∧ sep z y ∧ ∑ s ∈ pieces, z s = n
  have ex : ∃ n, P n := ⟨_,x,b,half,h,rfl⟩
  obtain ⟨u,bu,mu,hu,eq⟩ := Nat.find_spec ex
  refine ⟨u,bu,mu,hu,?_⟩
  intro i m pos
  by_contra! none
  let v : Axis := fun s => if s = i then u s - 1 else u s
  have le (s : ℕ) : v s ≤ u s := by unfold v;split <;> omega
  have bv : inside v := fun s a => (Nat.add_le_add_right (le s) _).trans (bu s a)
  have mv : 9509 ≤ mass v 69 := by
    apply mu.trans
    apply sum_le_sum
    intro j _
    have := le j
    apply Nat.mul_le_mul_right
    omega
  have hv : sep v y := by
    intro s ms t mt ne
    have := hu s ms t mt ne
    have q := none s ms
    have r := none t mt
    by_cases a : s = i
    · subst s
      rw [show v i = u i-1 by simp [v],show v t = u t by simp [v,Ne.symm ne]]
      omega
    by_cases l : t = i
    · subst t
      rw [show v i = u i-1 by simp [v],show v s = u s by simp [v,a]]
      omega
    simpa only [v,if_neg a,if_neg l] using this
  have minV := Nat.find_min' ex (show P (∑ s ∈ pieces, v s) from ⟨v,bv,mv,hv,rfl⟩)
  have lt : (∑ s ∈ pieces, v s) < ∑ s ∈ pieces, u s :=
    sum_lt_sum (fun s _ => le s) ⟨i,m,by simp [v];omega⟩
  omega

theorem prepare (p : Size139.packs 138) :
    ∃ x y, inside x ∧ inside y ∧ 9509 ≤ mass x 69 ∧ 9509 ≤ mass y 69 ∧
       ending x ∧ ending y ∧ sep x y := by
  obtain ⟨u,v,bu,bv,sep0⟩ := integral p
  obtain ⟨w,ew,bw,mw⟩ := orient bu
  obtain ⟨z,ez,bz,mz⟩ := orient bv
  have sep1 := flip (keep bv ez (flip (keep bu ew sep0)))
  obtain ⟨x,bx,mx,sep2,ex⟩ := settle bw mw sep1
  obtain ⟨y,by',my,sep3,ey⟩ := settle bz mz (flip sep2)
  exact ⟨x,y,bx,by',mx,my,ex,ey,flip sep3⟩

def wall (x : Axis) := pieces.filter fun s => x s = 0

theorem first (h : ending x) : ∃ a ∈ wall x, ∀ s ∈ wall x, a ≤ s := by
  have ne : pieces.Nonempty := ⟨2,by decide⟩
  obtain ⟨i,m,p⟩ := exists_min_image pieces x ne
  have zero : x i = 0 := by
    by_contra! d
    obtain ⟨j,n,e⟩ := h i m (by omega)
    have := p j n
    have := bounds n
    omega
  exact exists_min_image (wall x) id ⟨i,mem_filter.mpr ⟨m,zero⟩⟩

theorem tiled (b : inside x) (c : inside y) (e : ending x)
    (m : 9509 ≤ mass x 69) (h : sep x y) (big : ∀ s ∈ wall x, 14 ≤ s) :
    Strip y (wall x) := by
  have no (s) (a : s ∈ pieces) : x s = 0 ∨ 14 ≤ x s := by
    suffices q : ∀ t, ∀ r ∈ pieces, x r = t → t = 0 ∨ 14 ≤ t from q _ s a rfl
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro r mr eq
      by_cases z : t = 0
      · exact .inl z
      obtain ⟨j,n,w⟩ := e r mr (by omega)
      have bj := bounds n
      rcases ih (x j) (by omega) j n rfl with g | g
      · have := big j (mem_filter.mpr ⟨n,g⟩);omega
      · omega
  have eq : active pieces x id 0 = wall x := by
    ext i
    by_cases a : i ∈ pieces
    · have := bounds a
      simp only [active,wall,mem_filter,id,a,true_and]
      omega
    · simp [active,wall,a]
  have A : mass x 14 = 14*(∑ s ∈ wall x,s) := by
    unfold wall
    rw [sum_filter, Finset.mul_sum]
    refine sum_congr rfl fun s ms => ?_
    rcases no s ms with q | q
    · have l := big s (mem_filter.mpr ⟨ms,q⟩)
      rw [if_pos q,q,Nat.sub_zero,min_eq_right l]
    rw [if_neg (by omega : x s ≠ 0),Nat.sub_eq_zero_of_le q,min_eq_right (Nat.zero_le _),
      Nat.zero_mul,Nat.mul_zero]
  have cap := capacity c h 0
  unfold load at cap
  rw [eq] at cap
  have low := prefixBound b (capacity c h) m 14 (by decide)
  rw [A,show need 14 = 1919 by decide] at low
  refine ⟨by omega,?_,?_⟩
  · intro s hs
    have mem := (mem_filter.mp hs).1
    have := bounds mem
    exact ⟨by omega,c s mem⟩
  intro s ms t mt ne
  exact separateAt h (eq.symm ▸ ms : s ∈ active pieces x id 0)
      (eq.symm ▸ mt : t ∈ active pieces x id 0) ne

theorem edgeOfLeast {a b : ℕ} (bx : inside x) (by' : inside y)
    (mx : 9509 ≤ mass x 69) (my : 9509 ≤ mass y 69)
    (ex : ending x) (ey : ending y) (h : sep x y)
    (fa : a ∈ wall x) (fb : b ∈ wall y)
    (la : ∀ s ∈ wall x, a ≤ s) (lb : ∀ s ∈ wall y, b ≤ s) (ab : a ≤ b) :
    edge x := by
  obtain ⟨pa,xa⟩ := mem_filter.mp fa
  refine ⟨a,pa,xa,?_⟩
  by_cases small : a ≤ 13
  · exact Or.inl small
  have v := tiled bx by' ex mx h (fun s m => (show 14 ≤ a by omega).trans (la s m))
  have w := tiled by' bx ey my (flip h)
    (fun s m => (show 14 ≤ b by omega).trans (lb s m))
  have strict : a < b := by
    by_contra! tie
    have eq : b = a := by omega
    subst b
    have ya := (mem_filter.mp fb).2
    have := bounds pa
    obtain ⟨t,mt,nt,yt⟩ := (ceiling v fa).resolve_left (by omega)
    obtain ⟨r,mr,nr,xr⟩ := (ceiling w fb).resolve_left (by omega)
    have xt := (mem_filter.mp mt).2
    have yr := (mem_filter.mp mr).2
    have lt := la t mt
    have lr := lb r mr
    have d : r ≠ t := by intro q;subst t;omega
    have := h r (mem_filter.mp mr).1 t (mem_filter.mp mt).1 d
    omega
  exact Or.inr ⟨wall y,filter_subset _ _,fun j m => strict.trans_le (lb j m),covered w⟩
end Count38

namespace ShortLine38
open Finset Count38 Squares38
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

variable {x y : Axis} {A B C D : Finset ℕ} {i j k l : ℕ}

def cross (x : Axis) (u : ℕ) := active pieces x id u
def length (A : Finset ℕ) := ∑ s ∈ A, s

theorem subset (x : Axis) (i : ℕ) : cross x i ⊆ pieces := filter_subset _ _
end ShortLine38

namespace ShortLine38
open Finset Count38 Squares38
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

variable {x y : Axis} {A B C D : Finset ℕ} {i j k l r s : ℕ}

def apart (x : Axis) (s t : ℕ) := x s+s ≤ x t ∨ x t+t ≤ x s
def fit (x : Axis) (A : Finset ℕ) :=
  ∀ s ∈ A, ∀ t ∈ A, s ≠ t → apart x s t

theorem fit_at (h : sep x y) (i : ℕ) : fit y (cross x i) :=
  fun _ m _ n ne => separateAt h m n ne

theorem fit_card (f : fit y A) : (A ∩ cross y j).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨a,b⟩ := mem_inter.mp hp
  obtain ⟨c,d⟩ := mem_inter.mp hq
  obtain ⟨_,u,v⟩ := mem_filter.mp b
  obtain ⟨_,w,z⟩ := mem_filter.mp d
  simp only [id] at v z
  by_contra n
  have R := f p a q c n
  unfold apart at R
  omega
end ShortLine38

namespace ShortLine38
open Finset Count38 Squares38
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

variable {x y : Axis} {A B C D : Finset ℕ} {i j k l r s : ℕ}

def cuts (x : Axis) (n w : ℕ) :=
  (range 138).filter fun i => (cross x i).card = n ∧ load x i = w

def weight (x : Axis) := 2 * (cuts x 4 138).card + (cuts x 5 138).card

theorem contribution (x : Axis) (n w : ℕ) :
    (∑ i ∈ range 138, if (cross x i).card = n ∧ load x i = w then 1 else 0)
    = (cuts x n w).card := by
  rw [← sum_filter]; simp [cuts]

theorem row38 (b : inside x) (lim : ∀ i, load x i ≤ 138) :
    62 ≤ weight x + (cuts x 4 137).card := by
  have per (i : ℕ) : 6 + load x i ≤ (cross x i).card + 138 +
      2 * (if (cross x i).card = 4 ∧ load x i = 138 then 1 else 0) +
      (if (cross x i).card = 5 ∧ load x i = 138 then 1 else 0) +
      (if (cross x i).card = 4 ∧ load x i = 137 then 1 else 0) := by
    have hi : load x i ≤ (cross x i).card * 38 := by
      calc
        load x i ≤ ∑ _s ∈ cross x i, 38 := sum_le_sum fun s m => (bounds (subset x i m)).2
        _ = _ := by simp
    have q := lim i
    split_ifs <;> omega
  have totalC : (∑ i ∈ range 138, (cross x i).card) = 740 := by
    rw [show (∑ i ∈ range 138, (cross x i).card) = ∑ s ∈ pieces, id s from
      Squares38.count (x := x) (s := id) b]
    decide +kernel
  have all := sum_le_sum (s := range 138) (fun i _ => per i)
  simp only [sum_add_distrib,← mul_sum,contribution,area,total b,totalC,
    sum_const,card_range,smul_eq_mul] at all
  unfold weight
  omega
end ShortLine38

namespace ShortLine38
open Finset Count38 Squares38
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

variable {x y : Axis} {A B C D : Finset ℕ} {i j k l r s : ℕ}

def chain (x : Axis) (n : ℕ) (A : Finset ℕ) :=
  A ⊆ pieces ∧ A.card = n ∧ Strip x A

theorem get_chain {n : ℕ} (bx : inside x) (h : sep x y) (m : i ∈ cuts y n 138) :
    chain x n (cross y i) := by
  obtain ⟨_,c,v⟩ := mem_filter.mp m
  exact ⟨subset y i,c,v,fun s p =>
    ⟨by have := bounds (subset y i p); omega,bx s (subset y i p)⟩, fit_at (flip h) i⟩

def condition (x : Axis) : Prop :=
  (∃ A, chain x 4 A) ∨
  ∃ A B, chain x 5 A ∧ chain x 5 B ∧ Disjoint A B
end ShortLine38

namespace Four38
open Finset Count38 Squares38 ShortLine38
set_option maxHeartbeats 5000000
set_option maxRecDepth 26000
variable {x y : Axis} {A B C D E H : Finset ℕ} {a b c d e i j k l s t v : ℕ}

def stock := Icc 27 38
def menu : Finset (Finset ℕ) :=
  {{27,36,37,38}, {28,35,37,38}, {29,34,37,38}, {29,35,36,38},
   {30,33,37,38}, {30,34,36,38}, {30,35,36,37}, {31,32,37,38},
   {31,33,36,38}, {31,34,35,38}, {31,34,36,37}, {32,33,35,38},
   {32,33,36,37}, {32,34,35,37}, {33,34,35,36}}

theorem fullMenu :
    ((powersetCard 4 stock).filter fun A => length A = 138) = menu := by
  decide +kernel

theorem big (m : i ∈ cuts x 4 138) : cross x i ⊆ stock := by
  intro u mu
  have hc := (mem_filter.mp m).2.1
  have hl : length (cross x i) = 138 := (mem_filter.mp m).2.2
  have lim := sum_le_sum_of_subset (Subset.trans (erase_subset u (cross x i)) (subset x i))
    (f := fun s => s - 35)
  have wt : (∑ s ∈ pieces, (s-35)) = 6 := by decide +kernel
  rw [wt] at lim
  have rest : length ((cross x i).erase u) ≤ 111 := by
    calc
      _ ≤ ∑ s ∈ (cross x i).erase u, (35 + (s-35)) := sum_le_sum fun s _ => by omega
      _ ≤ 111 := by rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem mu,hc]; omega
  have equ : length ((cross x i).erase u) + u = 138 :=
    (sum_erase_add _ id mu).trans hl
  exact mem_Icc.mpr ⟨by omega,(bounds (subset x i mu)).2⟩

theorem member (m : i ∈ cuts x 4 138) : cross x i ∈ menu := by
  rw [← fullMenu]
  obtain ⟨_,h,v⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨big m,h⟩,v⟩

def peers (H : Finset ℕ) := menu.filter fun A => (A ∩ H).card = 1

theorem partners (bx : inside x) (h : sep x y) (a1 : i ∈ cuts x 4 138)
    (b1 : j ∈ cuts y 4 138) : cross x i ∈ peers (cross y j) := by
  have ca := (get_chain bx h b1).2.2
  have q := fit_card (j := j) (fit_at h i)
  obtain ⟨w,mw,lo,hi⟩ := Squares38.atLevel ca (mem_range.mp (mem_filter.mp a1).1)
  have z : w ∈ cross x i ∩ cross y j :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨subset y j mw,lo,hi⟩,mw⟩
  have pos := card_pos.mpr ⟨_,z⟩
  exact mem_filter.mpr ⟨member a1,by omega⟩

theorem stays (ij : i ≤ j) (jk : j ≤ k) : cross x i ∩ cross x k ⊆ cross x j := by
  intro u m
  obtain ⟨mi,mk⟩ := mem_inter.mp m
  obtain ⟨p,lo,_⟩ := mem_filter.mp mi
  exact mem_filter.mpr ⟨p,le_trans lo ij,lt_of_le_of_lt jk (mem_filter.mp mk).2.2⟩
end Four38

namespace Window38
open Finset Count38 Squares38 ShortLine38 Four38
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
variable {x y : Axis} {A B S U : Finset ℕ} {a b j i q s L d : ℕ}

def squares (S : Finset ℕ) := ∑ s ∈ S, s*s

def meet (S : Finset ℕ) (d s : ℕ) :=
  S.filter fun q => s < q ∧ d < q+s

def admissible (S : Finset ℕ) (a d : ℕ) : Prop :=
  ∀ s ∈ S, 2*a+d < 63+s → s + length (meet S d s) ≤ a

instance (S : Finset ℕ) (a d : ℕ) : Decidable (admissible S a d) := by
  unfold admissible
  infer_instance

def ceilingArea (a d : ℕ) : ℕ :=
  if d ≤ 7 then squares (Icc 2 d) else
  if d = 8 then 187 else
  if d = 9 then (if a = 27 then 220 else 235) else 249

def checkArea (a d : ℕ) : Prop :=
  ∀ S ∈ (Icc 2 d).powerset, squares S > ceilingArea a d → ¬admissible S a d

instance (a d : ℕ) : Decidable (checkArea a d) := by
  unfold checkArea
  infer_instance

theorem eight : checkArea 29 8 := by decide +kernel
theorem nineLow : checkArea 27 9 := by decide +kernel
theorem nineHigh : checkArea 28 9 := by decide +kernel
theorem ten : checkArea 27 10 := by decide +kernel

theorem upper (lo : 27 ≤ a) (hi : a + d ≤ 37) (sub : S ⊆ Icc 2 d)
    (h : admissible S a d) : squares S ≤ ceilingArea a d := by
  by_cases bd : d ≤ 7
  · rw [ceilingArea,if_pos bd]
    exact sum_le_sum_of_subset sub
  have ok (b) (p : a ≤ b) (ck : checkArea b d) : squares S ≤ ceilingArea b d := by
    by_contra! v
    apply ck S (mem_powerset.mpr sub) v
    intro s m t
    exact le_trans (h s m (by omega)) p
  rcases (show d = 8 ∨ d = 9 ∨ d = 10 by omega) with rfl|rfl|rfl
  · exact ok 29 (by omega) eight
  · rcases (show a = 27 ∨ a = 28 by omega) with rfl|rfl
    · exact ok 27 le_rfl nineLow
    · exact ok 28 le_rfl nineHigh
  · have e : a = 27 := by omega
    exact e.symm ▸ ok 27 (by omega) ten


def before (A : Finset ℕ) (i : ℕ) := A.filter fun s => s ≤ i

def free (A : Finset ℕ) (i : ℕ) := length (before A i)

def val (A B : Finset ℕ) (i : ℕ) :=
  let f := free A i
  let p := ((B \ A).powerset.filter fun C => C ≠ B \ A ∧ length C ≤ f)
  f - p.sup length

def deck (A B : Finset ℕ) (L : ℕ) : Prop :=
  (∀ s ∈ A \ B, s ≤ L) ∧ (∀ s ∈ A ∩ B, L < s)

instance (A B : Finset ℕ) (L : ℕ) : Decidable (deck A B L) := by
  unfold deck
  infer_instance

theorem bill : ∀ A ∈ menu, ∀ a ∈ A, (∀ s ∈ A, a ≤ s) →
    ∀ B ∈ menu, (A ∩ B).Nonempty → (∀ s ∈ B, a < s) →
    ∀ L ∈ Ico a 38, deck A B L →
      14 + ceilingArea a (L-a) ≤ ∑ i ∈ Ico a L, val A B i := by
  decide +kernel

theorem second : ∀ A ∈ menu, ∀ s ∈ A, ∀ t ∈ A, s ≠ t → 63 ≤ s + t := by
  decide +kernel

theorem common : ∀ H ∈ menu, ∀ A ∈ peers H, ∀ B ∈ peers H, (A ∩ B).Nonempty := by
  decide +kernel

theorem val_le {C : Finset ℕ} (sub : C ⊆ B \ A) (proper : C ≠ B \ A)
    (le : length C ≤ free A i) : val A B i + length C ≤ free A i := by
  have m : C ∈ ((B \ A).powerset.filter fun E => E ≠ B \ A ∧ length E ≤ free A i) :=
    mem_filter.mpr ⟨mem_powerset.mpr sub,proper,le⟩
  have v := Finset.le_sup (f := length) m
  simp only [val]
  omega
end Window38

namespace Window38
open Finset Count38 Squares38 ShortLine38 Four38
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
variable {x y : Axis} {A B S U : Finset ℕ} {a b j i q s L d : ℕ}

theorem equal (cap : ∀ i, load x i ≤ 138) (m : i ∈ cuts x 4 138)
    (sub : cross x i ⊆ cross x j) : cross x i = cross x j := by
  have eq : length (cross x i) = 138 := (mem_filter.mp m).2.2
  have k : length (cross x j \ cross x i) + length (cross x i) = load x j := sum_sdiff sub
  apply Subset.antisymm sub
  intro s p
  by_contra no
  have t := (bounds (subset x j p)).1
  have h : s ≤ length (cross x j \ cross x i) :=
    single_le_sum (f:=id) (fun r _ => Nat.zero_le _) (mem_sdiff.mpr ⟨p,no⟩)
  have := cap j
  omega

theorem starts0 (m : s ∈ cross x 0) : x s = 0 :=
  Nat.eq_zero_of_le_zero (mem_filter.mp m).2.1

theorem notYet (cap : ∀ i, load x i ≤ 138) (m : 0 ∈ cuts x 4 138)
    (lo : ∀ s ∈ cross x 0, a ≤ s)
    (p : s ∈ pieces) (ne : s ∉ cross x 0) : a ≤ x s := by
  by_contra! bad
  have sub : cross x 0 ⊆ cross x (x s) := by
    intro u mu
    exact mem_filter.mpr ⟨subset x 0 mu,by rw [starts0 mu];omega,
      by have := lo u mu; change x s < x u+u;omega⟩
  apply ne
  rw [equal cap m sub]
  exact mem_filter.mpr ⟨p,le_rfl,by have := bounds p; simp only [id];omega⟩

theorem firstLoad (x : Axis) (i : ℕ) (w : 0 ∈ cuts x 4 138) :
    length (cross x 0 ∩ cross x i) + free (cross x 0) i = 138 := by
  have eq : cross x 0 ∩ cross x i = cross x 0 \ before (cross x 0) i := by
    ext s
    by_cases m : s ∈ cross x 0
    · have p := subset x 0 m
      have u := starts0 m
      simp only [mem_inter,m, true_and,mem_sdiff,before,mem_filter]
      simp [cross,active,p,u]
    · simp [m]
  rw [eq]
  exact (sum_sdiff (filter_subset (fun s => s ≤ i) (cross x 0))).trans (mem_filter.mp w).2.2

def inner (x : Axis) (L : ℕ) :=
  pieces.filter fun s => 0 < x s ∧ x s + s ≤ L

theorem memberInner (m : s ∈ inner x L) :
    s ∈ pieces ∧ 0 < x s ∧ x s+s ≤ L := mem_filter.mp m

theorem innerRange (cap : ∀ i, load x i ≤ 138) (m : 0 ∈ cuts x 4 138)
    (lo : ∀ s ∈ cross x 0, a ≤ s) (p : s ∈ inner x L) :
    a ≤ x s ∧ s ∈ Icc 2 (L-a) := by
  obtain ⟨v,t,u⟩ := memberInner p
  have w := notYet cap m lo v (fun z => by have := starts0 z;omega)
  have := bounds v
  exact ⟨w,mem_Icc.mpr ⟨by omega,by omega⟩⟩

theorem pass (cap : ∀ i, load x i ≤ 138) (m : 0 ∈ cuts x 4 138)
    (ma : a ∈ cross x 0) (lo : ∀ s ∈ cross x 0, a ≤ s) (le : a ≤ L) :
    admissible (inner x L) a (L-a) := by
  intro s ms st
  let i := min (x s+s-1) (L-s)
  have xs := (innerRange cap m lo ms).1
  obtain ⟨p,pos,endS⟩ := memberInner ms
  have bs := bounds p
  have inc : s ∈ cross x i :=
    mem_filter.mpr ⟨p,by unfold i;omega,by simp only [id,i];omega⟩
  have lim := cap i
  have small : before (cross x 0) i ⊆ {a} := by
    intro q mq
    obtain ⟨m0,j0⟩ := mem_filter.mp mq
    apply mem_singleton.mpr
    by_contra neq
    have := second _ (member m) _ m0 a ma neq
    unfold i at j0
    omega
  have r : free (cross x 0) i ≤ a :=
    le_trans (sum_le_sum_of_subset (f:=id) small) (by simp)
  let T := meet (inner x L) (L-a) s
  have ins : insert s T ⊆ cross x i \ (cross x 0 ∩ cross x i) := by
    intro q mq
    rcases mem_insert.mp mq with e|u
    · subst q
      exact mem_sdiff.mpr ⟨inc, fun k => by have := starts0 (mem_inter.mp k).1; omega⟩
    obtain ⟨w,v,k⟩ := mem_filter.mp u
    obtain ⟨pp,jj,rr⟩ := memberInner w
    have xq := (innerRange cap m lo w).1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨pp,by unfold i;omega,by simp only [id,i];omega⟩,
      fun t => by have := starts0 (mem_inter.mp t).1; omega⟩
  have v := firstLoad x i m
  have z : length (cross x i \ (cross x 0 ∩ cross x i)) + length (cross x 0 ∩ cross x i)
      = load x i := sum_sdiff inter_subset_right
  have w : length (insert s T) ≤ length (cross x i \ (cross x 0 ∩ cross x i)) :=
    sum_le_sum_of_subset ins
  have no : s ∉ T := fun p => (lt_irrefl s) (mem_filter.mp p).2.1
  have g : length (insert s T) = s + length T := by unfold length;rw [sum_insert no]
  change s + length T ≤ a
  omega
end Window38

namespace Window38
open Finset Count38 Squares38 ShortLine38 Four38
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
variable {x y : Axis} {A B S U : Finset ℕ} {a b j i q s L d : ℕ}

theorem boundDay (cap : ∀ i, load x i ≤ 138) (m : 0 ∈ cuts x 4 138)
    (p : i < L) (qB : q ∈ cross x L) (qx : x q = L) :
    val (cross x 0) (cross x L) i ≤
      138 - load x i + length (active (inner x L) x id i) := by
  let A := cross x 0
  let B := cross x L
  let V := cross x i
  let D := V \ (A ∩ V)
  let T := D ∩ B
  have pre : T ⊆ B \ A := by
    intro s ms
    obtain ⟨md,mb⟩ := mem_inter.mp ms
    obtain ⟨v,w⟩ := mem_sdiff.mp md
    exact mem_sdiff.mpr ⟨mb, fun ma => w (mem_inter.mpr ⟨ma,v⟩)⟩
  have proper : T ≠ B \ A := by
    intro eq
    have nq : q ∉ A := by
      intro e
      have := starts0 e
      omega
    have mq : q ∈ T := eq.symm ▸ mem_sdiff.mpr ⟨qB,nq⟩
    have l := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp mq).1).1).2.1
    omega
  have extra : D \ T ⊆ active (inner x L) x id i := by
    intro s ms
    obtain ⟨md,t⟩ := mem_sdiff.mp ms
    obtain ⟨mv,no⟩ := mem_sdiff.mp md
    obtain ⟨pc,l,r⟩ := mem_filter.mp mv
    change i < x s+s at r
    have a : 0 < x s := by
      by_contra! e
      exact no (mem_inter.mpr ⟨mem_filter.mpr ⟨pc,e,lt_of_le_of_lt (Nat.zero_le _) r⟩,mv⟩)
    have b : x s+s ≤ L := by
      by_contra! u
      exact t (mem_inter.mpr ⟨md,mem_filter.mpr ⟨pc,le_trans l (le_of_lt p),u⟩⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨pc,a,b⟩,l,r⟩
  have d1 : length D + length (A ∩ V) = load x i := sum_sdiff inter_subset_right
  have d2 : length (D \ T) + length T = length D := sum_sdiff inter_subset_left
  have d3 : length (A ∩ V) + free A i = 138 := firstLoad x i m
  have d4 := cap i
  have d5 : length (D \ T) ≤ length (active (inner x L) x id i) :=
    sum_le_sum_of_subset extra
  have d6 := val_le pre proper (show length T ≤ free A i by omega)
  change val A B i ≤ _
  omega

theorem cost13 (cap : ∀ i, load x i ≤ 138) (half : 9509 ≤ mass x 69) (hi : L ≤ 69) :
    (∑ i ∈ Ico a L, (138 - load x i)) ≤ 13 := by
  have v : (∑ i ∈ range 69, (138-load x i)) + (∑ i ∈ range 69, load x i) = 9522 := by
    rw [← sum_add_distrib]
    simp only [Nat.sub_add_cancel (cap _),sum_const,card_range,smul_eq_mul]
  rw [area] at v
  have sub : Ico a L ⊆ range 69 :=
    fun _ m => mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp m).2 hi)
  exact le_trans (sum_le_sum_of_subset sub) (by omega)

theorem sqsum (x : Axis) (L a : ℕ) :
    (∑ i ∈ Ico a L, length (active (inner x L) x id i)) ≤ squares (inner x L) := by
  have e (i : ℕ) : length (active (inner x L) x id i) =
      ∑ s ∈ inner x L, if x s ≤ i ∧ i < x s+s then s else 0 := by
    simp [length,active,sum_filter]
  simp_rw [e]
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  have g : ((Ico a L).filter (fun i => x s ≤ i ∧ i < x s+s)) ⊆ Ico (x s) (x s+s) :=
    fun _ m => mem_Ico.mpr (mem_filter.mp m).2
  have bound := card_le_card g
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at bound
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right s bound

theorem ceiling (cap : ∀ i, load x i ≤ 138) (half : 9509 ≤ mass x 69)
    (m : 0 ∈ cuts x 4 138) (ma : a ∈ cross x 0) (lo : ∀ s ∈ cross x 0, a ≤ s)
    (al : a ≤ L) (hi : L ≤ 37) (qB : q ∈ cross x L) (qx : x q = L) :
    (∑ i ∈ Ico a L, val (cross x 0) (cross x L) i) ≤ 13 + ceilingArea a (L-a) := by
  have b := sum_le_sum (s := Ico a L) (fun i p => boundDay cap m (mem_Ico.mp p).2 qB qx)
  rw [sum_add_distrib] at b
  have sub : inner x L ⊆ Icc 2 (L-a) := fun s p => (innerRange cap m lo p).2
  have low : 27 ≤ a := (mem_Icc.mp (big m ma)).1
  have v := upper low (show a+(L-a) ≤ 37 by omega) sub (pass cap m ma lo al)
  exact le_trans b (Nat.add_le_add (cost13 cap half (by omega)) (le_trans (sqsum x L a) v))

theorem decrease (cap : ∀ i, load x i ≤ 138) (half : 9509 ≤ mass x 69)
    (m : 0 ∈ cuts x 4 138) (ma : a ∈ cross x 0) (lo : ∀ s ∈ cross x 0, a ≤ s)
    (p : i ∈ cuts x 4 138) (ne : cross x 0 ≠ cross x i)
    (joint : (cross x 0 ∩ cross x i).Nonempty) :
    ∃ s ∈ cross x i, s < a := by
  obtain ⟨u,hu⟩ := joint
  obtain ⟨u0,ui⟩ := mem_inter.mp hu
  obtain ⟨q,mq,high⟩ := exists_max_image (cross x i) x ⟨u,ui⟩
  let L := x q
  have li : L ≤ i := (mem_filter.mp mq).2.1
  have cov : cross x i ⊆ cross x L := by
    intro s ms
    obtain ⟨pc,w,z⟩ := mem_filter.mp ms
    exact mem_filter.mpr ⟨pc,high s ms,lt_of_le_of_lt li z⟩
  have eq := equal cap p cov
  have al : a ≤ L := by
    by_contra! bad
    apply ne
    rw [eq]
    apply equal cap m
    intro s ms
    have := lo s ms
    exact mem_filter.mpr ⟨subset x 0 ms,by rw [starts0 ms];omega,
      by change L < x s+s;omega⟩
  have hi : L ≤ 37 := by
    have v : i < x u + u := (mem_filter.mp ui).2.2
    rw [starts0 u0] at v
    have := bounds (subset x 0 u0)
    omega
  have ds : deck (cross x 0) (cross x i) L := by
    constructor
    · intro s ms
      obtain ⟨r,t⟩ := mem_sdiff.mp ms
      by_contra! gt
      apply t
      rw [eq]
      exact mem_filter.mpr ⟨subset x 0 r,by rw [starts0 r];omega,
        by change L < x s+s;omega⟩
    intro s ms
    obtain ⟨r,t⟩ := mem_inter.mp ms
    have v : i < x s+s := (mem_filter.mp t).2.2
    rw [starts0 r] at v
    omega
  by_contra! contrary
  have strict (s) (ms : s ∈ cross x i) : a < s := by
    have := contrary s ms
    by_contra! wrong
    have av : a ∈ cross x i := (by omega : s = a) ▸ ms
    have := ds.2 _ (mem_inter.mpr ⟨ma,av⟩)
    omega
  have h1 := bill _ (member m) a ma lo _ (member p) ⟨u,hu⟩ strict L (mem_Ico.mpr ⟨al,by omega⟩) ds
  have h2 := ceiling cap half m ma lo al hi (cov mq) rfl
  rw [eq] at h1
  omega
end Window38

namespace Window38
open Finset Count38 Squares38 ShortLine38 Four38
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
variable {x y : Axis} {A B S U : Finset ℕ} {a b j i q s L d : ℕ}

variable {H C : Finset ℕ} {k : ℕ}

def late (A B : Finset ℕ) : Prop :=
  (∃ r ∈ B, ∀ s ∈ A, r < s) ∧ (∀ u ∈ A \ B, ∀ v ∈ A ∩ B, u < v)

instance (A B : Finset ℕ) : Decidable (late A B) := by
  unfold late
  infer_instance

def changes (A H : Finset ℕ) := (peers H).filter (late A)

theorem initialBound
    (joint : (cross x 0 ∩ cross x i).Nonempty) : i ≤ 37 := by
  obtain ⟨s,ms⟩ := joint
  obtain ⟨ms0,msi⟩ := mem_inter.mp ms
  have r : i < x s+s := (mem_filter.mp msi).2.2
  rw [starts0 ms0] at r
  have := bounds (subset x 0 ms0)
  omega

theorem shift (bx : inside x) (by' : inside y) (h : sep x y)
    (half : 9509 ≤ mass x 69) (m : 0 ∈ cuts x 4 138)
    (p : i ∈ cuts x 4 138) (t : j ∈ cuts y 4 138)
    (ne : cross x 0 ≠ cross x i) :
    i ≤ 37 ∧ cross x i ∈ changes (cross x 0) (cross y j) := by
  have g := partners bx h p t
  have w := Window38.common _ (member t) _ (partners bx h m t) _ g
  have low : (cross x 0).Nonempty := by
    obtain ⟨s,ms⟩ := w
    exact ⟨s,(mem_inter.mp ms).1⟩
  obtain ⟨a,ma,lo⟩ := exists_min_image (cross x 0) id low
  obtain ⟨r,mr,ra⟩ := decrease (capacity by' h) half m ma lo p ne w
  refine ⟨initialBound w, mem_filter.mpr ⟨g,⟨r,mr,fun s ms => lt_of_lt_of_le ra (lo s ms)⟩,?_⟩⟩
  intro u mu v mv
  obtain ⟨u0,ui⟩ := mem_sdiff.mp mu
  obtain ⟨v0,vi⟩ := mem_inter.mp mv
  have h1 := starts0 u0
  have h2 := starts0 v0
  have r : i < x v+v := (mem_filter.mp vi).2.2
  by_contra! bad
  exact ui (mem_filter.mpr ⟨subset x 0 u0,by omega,by simp only [id];omega⟩)

theorem close : ∀ H ∈ menu, ∀ A ∈ peers H, ∀ B ∈ changes A H, ∀ C ∈ changes A H,
    B \ A ⊆ C → A ∩ C ⊆ B → B = C := by decide +kernel

theorem uniqueLater (bx : inside x) (by' : inside y) (h : sep x y)
    (half : 9509 ≤ mass x 69) (m : 0 ∈ cuts x 4 138)
    (p : i ∈ cuts x 4 138) (q' : k ∈ cuts x 4 138) (t : j ∈ cuts y 4 138)
    (n : cross x 0 ≠ cross x i) (o : cross x 0 ≠ cross x k)
    (ik : i ≤ k) : cross x i = cross x k := by
  obtain ⟨_,fi⟩ := shift bx by' h half m p t n
  obtain ⟨high,fk⟩ := shift bx by' h half m q' t o
  apply close _ (member t) _ (partners bx h m t) _ fi _ fk _ (stays (Nat.zero_le i) ik)
  intro s ms
  obtain ⟨si,s0⟩ := mem_sdiff.mp ms
  have sm := (mem_Icc.mp (big p si)).1
  have low := notYet (capacity by' h) m
    (fun _ u => (mem_Icc.mp (big m u)).1) (subset x i si) s0
  exact mem_filter.mpr ⟨subset x i si,le_trans (mem_filter.mp si).2.1 ik,
    by simp only [id];omega⟩

def lastTwo (A H B C : Finset ℕ) :=
  A = {30,35,36,37} ∧ H = {32,33,35,38} ∧
  B = {27,36,37,38} ∧ C = {31,34,35,38}

instance (A H B C : Finset ℕ) : Decidable (lastTwo A H B C) := by
  unfold lastTwo
  infer_instance

theorem doubleTable : ∀ A ∈ menu, ∀ H ∈ peers A,
    ∀ B ∈ changes A H, ∀ C ∈ changes H A,
    (C ∩ B).card = 1 → lastTwo A H B C ∨ lastTwo H A C B := by
  decide +kernel

theorem double (bx : inside x) (by' : inside y) (h : sep x y)
    (fx : 9509 ≤ mass x 69) (fy : 9509 ≤ mass y 69)
    (mx : 0 ∈ cuts x 4 138) (my : 0 ∈ cuts y 4 138)
    (p : i ∈ cuts x 4 138) (q' : j ∈ cuts y 4 138)
    (n : cross x 0 ≠ cross x i) (o : cross y 0 ≠ cross y j) :
    lastTwo (cross x 0) (cross y 0) (cross x i) (cross y j) ∨
    lastTwo (cross y 0) (cross x 0) (cross y j) (cross x i) :=
  doubleTable _ (member mx) _ (partners by' (flip h) my mx)
    _ (shift bx by' h fx mx p my n).2 _ (shift by' bx (flip h) fy my q' mx o).2
    (mem_filter.mp (partners by' (flip h) q' p)).2

end Window38

namespace Space38
open Finset Count38 Squares38 ShortLine38
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
variable {x y : Axis} {s t i j k L H e u b d r : ℕ}

def contact (x y : Axis) : Prop :=
  ∀ s ∈ pieces, 0 < x s → ∃ t ∈ pieces,
    x t+t = x s ∧ y t < y s+s ∧ y s < y t+t

def valid (x y : Axis) : Prop :=
  inside x ∧ inside y ∧ 9509 ≤ mass x 69 ∧ 9509 ≤ mass y 69 ∧ sep x y

def score (x : Axis) := ∑ s ∈ pieces, x s

theorem flipValid (p : valid x y) : valid y x :=
  ⟨p.2.1,p.1,p.2.2.2.1,p.2.2.1,flip p.2.2.2.2⟩

theorem supported (p : valid x y)
    (least : ∀ z, valid z y → score x ≤ score z) : contact x y := by
  intro i m pos
  by_contra! none
  let v : Axis := fun s => if s = i then x s - 1 else x s
  have le (s) : v s ≤ x s := by unfold v;split <;> omega
  have bv : inside v := fun s a => (Nat.add_le_add_right (le s) _).trans (p.1 s a)
  have mv : 9509 ≤ mass v 69 := by
    apply p.2.2.1.trans
    apply sum_le_sum
    intro j _
    have := le j
    apply Nat.mul_le_mul_right
    omega
  have hv : sep v y := by
    intro s ms t mt ne
    have := p.2.2.2.2 s ms t mt ne
    have q := none s ms
    have r := none t mt
    by_cases a : s = i
    · subst s
      rw [show v i = x i-1 by simp [v],show v t = x t by simp [v,Ne.symm ne]]
      omega
    by_cases l : t = i
    · subst t
      rw [show v i = x i-1 by simp [v],show v s = x s by simp [v,a]]
      omega
    simpa only [v,if_neg a,if_neg l] using this
  have w := least v ⟨bv,p.2.1,mv,p.2.2.2.1,hv⟩
  have lt : score v < score x :=
    sum_lt_sum (fun s _ => le s) ⟨i,m,by simp [v];omega⟩
  omega

theorem startEnd (c : contact x y) : ending x := by
  intro s m pos
  obtain ⟨t,w,v,_⟩ := c s m pos
  exact ⟨t,w,v⟩

theorem stable (p : Size139.packs 138) :
    ∃ x y, valid x y ∧ contact x y ∧ contact y x := by
  classical
  obtain ⟨u,v,bu,bv,mu,mv,_,_,sep0⟩ := prepare p
  let Q (n : ℕ) := ∃ x y, valid x y ∧ score x + score y = n
  have ex : ∃ n, Q n := ⟨_,u,v,⟨bu,bv,mu,mv,sep0⟩,rfl⟩
  obtain ⟨x,y,ok,eq⟩ := Nat.find_spec ex
  refine ⟨x,y,ok,supported ok ?_,supported (flipValid ok) ?_⟩
  · intro z w
    have := Nat.find_min' ex (show Q (score z + score y) from ⟨z,y,w,rfl⟩)
    omega
  intro z w
  have := Nat.find_min' ex (show Q (score x + score z) from ⟨x,z,flipValid w,rfl⟩)
  omega

def spans (y : Axis) (s L H : ℕ) := y s < H ∧ L < y s+s
def empty (x y : Axis) (i L H : ℕ) : Prop :=
  ∀ s ∈ cross x i, ¬ spans y s L H

def lower (x y : Axis) (i e L : ℕ) :=
  L = 0 ∨ ∃ s ∈ cross x i, y s+s = L ∧ e ≤ x s+s

def upper (x y : Axis) (i e H : ℕ) :=
  H = 138 ∨ ∃ s ∈ cross x i, y s = H ∧ e ≤ x s+s

def slot (x y : Axis) (i e L H : ℕ) : Prop :=
  L < H ∧ H ≤ 138 ∧ empty x y i L H ∧ lower x y i e L ∧ upper x y i e H

theorem untilEnd (p : s ∈ cross x i) (w : e ≤ x s+s) (ij : i ≤ j) (je : j < e) :
    s ∈ cross x j :=
  mem_filter.mpr ⟨subset x i p,le_trans (mem_filter.mp p).2.1 ij,lt_of_lt_of_le je w⟩

theorem within (p : valid x y) (f : slot x y i e L H)
    (ij : i ≤ j) (je : j < e) (m : s ∈ cross x j) (w : spans y s L H) :
    L ≤ y s ∧ y s+s ≤ H := by
  obtain ⟨u,v⟩ := w
  constructor
  · rcases f.2.2.2.1 with a|⟨t,n,h,b⟩
    · omega
    have z : s ≠ t := by intro a;subst s;omega
    have := separateAt p.2.2.2.2 m (untilEnd n b ij je) z
    omega
  rcases f.2.2.2.2 with a|⟨t,n,h,b⟩
  · have := p.2.1 s (subset x j m)
    omega
  have z : s ≠ t := by intro a;subst s;omega
  have := separateAt p.2.2.2.2 m (untilEnd n b ij je) z
  omega

theorem persists (p : valid x y) (c : contact x y) (f : slot x y i e L H)
    (ij : i ≤ j) (je : j < e) : empty x y j L H := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro s m w
    obtain ⟨a,l,r⟩ := mem_filter.mp m
    change j < x s+s at r
    have st : i < x s := by
      by_contra! z
      exact f.2.2.1 s (mem_filter.mpr ⟨a,z,lt_of_le_of_lt ij r⟩) w
    obtain ⟨g,h⟩ := within p f ij je m w
    obtain ⟨t,mt,q,u,v⟩ := c s a (by omega)
    have bt := bounds mt
    have mem : t ∈ cross x (x s-1) :=
      mem_filter.mpr ⟨mt,by omega,by simp only [id];omega⟩
    apply ih (x s-1) (by omega) (by omega) (by omega) _ mem
    exact ⟨by omega,by omega⟩

theorem pressedAbove (p : valid x y) (c : contact x y) (d : contact y x)
    (f : slot x y i e L H) (m : s ∈ cross x i) (start : x s = i) (h : y s = H) :
    e < x s+s := by
  have gap := f.1
  obtain ⟨t,mt,top,l,r⟩ := d s (subset x i m) (by omega)
  have bb := bounds mt
  let j := max (x t) i
  have n : t ∈ cross x j :=
    mem_filter.mpr ⟨mt,le_max_left _ _,by simp only [id,j];omega⟩
  by_contra! ge
  have bs := bounds (subset x i m)
  have before : j < e := by unfold j;omega
  exact persists p c f (le_max_right _ _) before _ n ⟨by omega,by omega⟩

end Space38

namespace Space38
open Finset Count38 Squares38 ShortLine38
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
variable {x y : Axis} {s t i j k L H e u b d r : ℕ}

variable {U : Finset ℕ} {f : Axis}

def missing (x y : Axis) (i : ℕ) :=
  (range 138).filter fun j => (active (cross x i) y id j).card = 0

theorem members (p : valid x y) (i : ℕ) :
    (missing x y i).card + load x i = 138 := by
  have tab (j) : (active (cross x i) y id j).card ≤ 1 := by
    apply card_le_one.mpr
    intro s a t b
    obtain ⟨am,u,v⟩ := mem_filter.mp a
    obtain ⟨bm,w,z⟩ := mem_filter.mp b
    by_contra ne
    have q := separateAt p.2.2.2.2 am bm ne
    simp only [id] at v z
    omega
  have area' : (∑ j ∈ range 138, (active (cross x i) y id j).card) = load x i :=
    Squares38.count (S:=cross x i) (s:=id) (x:=y) (W:=138)
      (fun s m => p.2.1 s (subset x i m))
  let a (j) := (active (cross x i) y id j).card
  have eq (j) : (if a j = 0 then 1 else 0) + a j = 1 := by
    have z : a j ≤ 1 := tab j
    split <;>omega
  have q : (∑ j ∈ range 138, ((if a j = 0 then 1 else 0) + a j)) = ∑ _j ∈ range 138, 1 := sum_congr rfl (fun j _ => eq j)
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,sum_const,smul_eq_mul,
    card_range,mul_one] at q
  rw [← area']
  exact q

theorem coverCell (p : valid x y) (c : contact x y) (w : slot x y i e L H)
    (ik : i ≤ k) (ke : k < e) (lo : L ≤ j) (hi : j < H) :
    j ∈ missing x y k := by
  have h := w.2.1
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),card_eq_zero.mpr ?_⟩
  apply eq_empty_of_forall_notMem
  intro s ms
  obtain ⟨a,l,r⟩ := mem_filter.mp ms
  change j < y s+s at r
  exact persists p c w ik ke s a ⟨by omega,by omega⟩

def paid (x : Axis) (k : ℕ) := ∑ i ∈ range k, (138-load x i)

theorem balance (p : valid x y) (k : ℕ) : paid x k + mass x k = k*138 := by
  have h := capacity p.2.1 p.2.2.2.2
  rw [paid,← area,← sum_add_distrib]
  simp only [Nat.sub_add_cancel (h _),sum_const,card_range,smul_eq_mul]

theorem cost (p : valid x y) (c : contact x y) (i n : ℕ) (le : i ≤ n)
    (w : ∀ j ∈ U, ∃ L H, slot x y i (f j) L H ∧ L ≤ j ∧ j < H) :
    paid x i + (∑ j ∈ U, (min n (f j) - i)) ≤ paid x n := by
  let C (k) := U.filter (fun j => k < f j)
  have incl (k) (mk : k ∈ Ico i n) : C k ⊆ missing x y k := by
    intro j mj
    obtain ⟨a,q⟩ := mem_filter.mp mj
    obtain ⟨L,H,v,l,r⟩ := w j a
    exact coverCell p c v (mem_Ico.mp mk).1 q l r
  have per (k) (mk : k ∈ Ico i n) : (C k).card ≤ 138 - load x k := by
    have z := card_le_card (incl k mk)
    have eq := members p k
    omega
  have ex (k) : (C k).card = ∑ j ∈ U, if k < f j then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have ex' (j : ℕ) : (∑ k ∈ Ico i n, if k < f j then 1 else 0) =
      min n (f j) - i := by
    have eq : ((Ico i n).filter (fun k => k < f j)) = Ico i (min n (f j)) := by
      ext k
      simp only [mem_filter,mem_Ico]
      omega
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,eq,Nat.card_Ico]
  have g := sum_le_sum per
  simp_rw [ex] at g
  rw [sum_comm] at g
  simp_rw [ex'] at g
  have eq : paid x i + (∑ k ∈ Ico i n, (138 - load x k)) = paid x n := by
    have sub : range i ⊆ range n := range_mono le
    have eq : range n \ range i = Ico i n := by
      ext k
      simp only [mem_sdiff,mem_range,mem_Ico]
      omega
    rw [← eq,add_comm]
    exact sum_sdiff sub
  exact le_trans (Nat.add_le_add_left g _) eq.le

theorem caps (p : valid x y) : paid x 69 ≤ 13 ∧ paid x 138 = 26 := by
  have a := balance p 69
  have b := balance p 138
  have := p.2.2.1
  rw [total p.1] at b
  omega

theorem reserve (p : valid x y) (c : contact x y) (w : slot x y i e L H)
    (ie : i ≤ e) (en : e ≤ 138) :
    paid x i + (H-L)*(e-i) ≤ 26 ∧
    (i ≤ 69 → paid x i + (H-L)*(min 69 e-i) ≤ 13) := by
  have claim (n) (a : i ≤ n) : paid x i + (H-L)*(min n e-i) ≤ paid x n := by
    have sub (j) (m : j ∈ Ico L H) :
        ∃ l h, slot x y i ((fun _ : ℕ => e) j) l h ∧ l ≤ j ∧ j < h :=
      ⟨L,H,w,mem_Ico.mp m⟩
    have t := cost (U:=Ico L H) (f:=fun _ => e) p c i n a sub
    rwa [sum_const,smul_eq_mul,Nat.card_Ico] at t
  obtain ⟨a,b⟩ := caps p
  refine ⟨?_,fun v => le_trans (claim 69 v) a⟩
  have q := claim 138 (by omega)
  rwa [b,min_eq_right en] at q

end Space38

namespace Channel38
open Finset Count38 Squares38 ShortLine38 Space38
set_option maxHeartbeats 18000000
set_option maxRecDepth 45000

abbrev Batch := List ℕ
abbrev Active := List (ℕ × ℕ)
def score (q : Active) (k : ℕ) : ℕ :=
  match q with
  | [] => 0
  | (s,d)::r => (if k < d then s else 0) + score r k

def tick : Active → Active
  | [] => []
  | (s,d)::r => if 1 < d then (s,d-1)::tick r else tick r

def enter : Batch → Active
  | [] => []
  | s::v => (s,s-1)::enter v

def pick : Batch → ℕ → List (Batch × Batch)
  | [],_ => [([],[])]
  | s::v,c =>
    (pick v c).map (fun B => (B.1,s::B.2)) ++
    (if s ≤ c then (pick v (c-s)).map (fun B => (s::B.1,B.2)) else [])

def big : Batch := [4,5,6,7,8,9,10,11,12,13,14,15]

end Channel38

namespace Channel38
open Finset Count38 Squares38 ShortLine38 Space38
set_option maxHeartbeats 18000000
set_option maxRecDepth 45000

variable {x y : Axis} {S : Batch} {Q : Active} {n t D i s b : ℕ}


def run (y : Axis) (S : Batch) (k : ℕ) : ℕ :=
  match S with
  | [] => 0
  | s :: r => (if y s ≤ k ∧ k < y s+s then s else 0)+run y r k

def now (y : Axis) (t : ℕ) (S : Batch) := S.filter (fun s => y s = t)
def later (y : Axis) (t : ℕ) (S : Batch) := S.filter (fun s => y s ≠ t)

theorem legal {c : ℕ} (ok : (now y t S).sum ≤ c) :
    (now y t S,later y t S) ∈ pick S c := by
  induction S generalizing c with
  | nil => simp [pick,now,later]
  | cons s v ih =>
    by_cases h : y s = t
    · have eq : now y t (s::v) = s :: now y t v := by simp [now,h]
      have r : later y t (s::v) = later y t v := by simp [later,h]
      rw [eq,List.sum_cons] at ok
      rw [eq,r,pick,if_pos (by omega : s ≤ c)]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨(now y t v,later y t v),ih (c:=c-s) (by omega),rfl⟩))
    have eq : now y t (s::v) = now y t v := by simp [now,h]
    have r : later y t (s::v) = s::later y t v := by simp [later,h]
    rw [eq] at ok
    rw [eq,r,pick]
    exact List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨(now y t v,later y t v),ih ok,rfl⟩))

theorem score_append (q r : Active) (k : ℕ) :
    score (q++r) k = score q k + score r k := by
  induction q with
  | nil => simp [score]
  | cons u q ih =>
    obtain ⟨s,d⟩ := u
    simp [score,ih,add_assoc]

theorem score_tick (q : Active) (k : ℕ) : score (tick q) k = score q (k+1) := by
  induction q with
  | nil => simp [score,tick]
  | cons u q ih =>
    obtain ⟨s,d⟩ := u
    rw [tick,score]
    split
    · rw [score,ih]
      split_ifs <;> omega
    rw [ih]
    split <;> omega

theorem today (lo : ∀ s ∈ S, t ≤ y s) (pos : ∀ s ∈ S, 0 < s) :
    run y S t = (now y t S).sum := by
  induction S with
  | nil => simp [run,now]
  | cons s v ih =>
    have l := lo s (by simp)
    have p := pos s (by simp)
    have r := ih (fun u h => lo u (List.mem_cons_of_mem _ h))
      (fun u h => pos u (List.mem_cons_of_mem _ h))
    by_cases h : y s = t
    · have a : t < t+s := by omega
      simp [run,r,now,h,a]
    have a : ¬ y s ≤ t := by omega
    simp [run,r,now,h,a]

theorem tomorrow (S : Batch) (y : Axis) (t k : ℕ) :
    run y S (t+(k+1)) = score (enter (now y t S)) k + run y (later y t S) (t+1+k) := by
  induction S with
  | nil => simp [run,now,later,enter,score]
  | cons s v ih =>
    rw [run,ih]
    by_cases h : y s = t
    · have e : now y t (s::v) = s::now y t v := by simp [now,h]
      have l : later y t (s::v) = later y t v := by simp [later,h]
      rw [e,l,enter,score]
      split_ifs <;> omega
    have e : now y t (s::v) = now y t v := by simp [now,h]
    have l : later y t (s::v) = s::later y t v := by simp [later,h]
    rw [e,l,run]
    split_ifs <;> omega

end Channel38

namespace Channel38
open Finset Count38 Squares38 ShortLine38 Space38
set_option maxHeartbeats 18000000
set_option maxRecDepth 45000

variable {x y : Axis} {S : Batch} {Q : Active} {n t D i s b : ℕ}


def allowed (n : ℕ) (l : Batch) : Bool :=
  if n = 25 ∨ n = 15 then !(l.contains 16) else true

def test : ℕ → ℕ → Batch → Active → Bool
  | 0,_,_,_ => true
  | n+1,D,S,Q =>
    let c := 16-score Q 0
    (pick S c).any fun B =>
      let fee := c-B.1.sum
      allowed (n+1) B.1 && fee ≤ D && test n (D-fee) B.2 (enter B.1 ++ tick Q)

def sizes := 16::big

theorem off16 : test 25 10 sizes [] = false ∧
    test 25 6 (2::sizes) [] = false ∧
    test 25 1 (3::sizes) [] = false := by decide +kernel

theorem permitted (S : Batch) (n t : ℕ) (H : t+n=63)
    (out : y 16 ≠ 38 ∧ y 16 ≠ 48) : allowed n (now y t S) = true := by
  unfold allowed
  split
  next h =>
    have no : 16 ∉ now y t S := by
      intro m
      have z : y 16 = t := of_decide_eq_true (List.mem_filter.mp m).2
      omega
    simp [no]
  next => rfl

theorem follow {u : Axis} (H0 : t+n=63) (out : y 16 ≠ 38 ∧ y 16 ≠ 48) (lo : ∀ s ∈ S, t ≤ y s) (pos : ∀ s ∈ S, 0 < s)
    (trace : ∀ j < n, u j = score Q j + run y S (t+j))
    (cap : ∀ j < n, u j ≤ 16)
    (fee : (∑ j ∈ range n, (16-u j)) ≤ D) : test n D S Q = true := by
  induction n generalizing u t D S Q with
  | zero => rfl
  | succ n ih =>
    let T := now y t S
    let R := later y t S
    let H := score Q 0
    let C := 16-H
    have a := trace 0 (by omega)
    rw [Nat.add_zero,today lo pos] at a
    change u 0 = H + T.sum at a
    have l := cap 0 (by omega)
    have m : T.sum ≤ C := by unfold C;omega
    have h : (T,R) ∈ pick S C := legal m
    rw [sum_range_succ'] at fee
    rw [test]
    apply List.any_eq_true.mpr
    refine ⟨(T,R),h,?_⟩
    change (allowed (n+1) T && decide (C-T.sum ≤ D) && test n (D-(C-T.sum)) R (enter T ++ tick Q)) = true
    have q : allowed (n+1) T = true := permitted S _ _ H0 out
    rw [q,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
    have e : C-T.sum = 16-u 0 := by unfold C;omega
    refine ⟨by omega,ih (t:=t+1) (u:=fun j => u (j+1)) (by omega) ?_ ?_ ?_ ?_ ?_⟩
    · intro s r
      obtain ⟨p,q⟩ := List.mem_filter.mp r
      have := lo _ p
      have := of_decide_eq_true q
      omega
    · intro s r
      exact pos _ (List.mem_filter.mp r).1
    · intro j hj
      rw [trace _ (by omega),score_append,score_tick,tomorrow]
      unfold T R
      omega
    · exact fun j hj => cap _ (by omega)
    · omega

end Channel38

namespace Channel38
open Finset Count38 Squares38 ShortLine38 Space38 Four38
set_option maxHeartbeats 18000000
set_option maxRecDepth 45000

variable {x y : Axis} {S : Batch} {Q : Active} {n t D i s b : ℕ}


def pattern (x y : Axis) (i j : ℕ) : Prop :=
  cross x 0 = {30,35,36,37} ∧ cross y 0 = {32,33,35,38} ∧
  cross x i = {27,36,37,38} ∧ cross y j = {31,34,35,38}

structure Edges (x y : Axis) : Prop where
  x30 : x 30 = 0
  x35 : x 35 = 0
  x36 : x 36 = 0
  x37 : x 37 = 0
  x38 : x 38 = 35
  y32 : y 32 = 0
  y33 : y 33 = 0
  y35 : y 35 = 0
  y38 : y 38 = 0
  y30 : y 30 = 35
  y27 : y 27 = 38
  tall : (y 36 = 65 ∧ y 37 = 101) ∨ (y 37 = 65 ∧ y 36 = 102)

variable {j k r : ℕ}

theorem corners (p : valid x y) (a : pattern x y i j) : Edges x y := by
  obtain ⟨ax,ay,bx,_⟩ := a
  have w : ∀ s ∈ ({30,35,36,37} : Finset ℕ), x s = 0 :=
    fun _ m => Window38.starts0 (by rwa [ax])
  have v : ∀ s ∈ ({32,33,35,38} : Finset ℕ), y s = 0 :=
    fun _ m => Window38.starts0 (by rwa [ay])
  have xa := w 30 (by decide)
  have xb := w 35 (by decide)
  have xc := w 36 (by decide)
  have xd := w 37 (by decide)
  have ya := v 32 (by decide)
  have yb := v 33 (by decide)
  have yc := v 35 (by decide)
  have yd := v 38 (by decide)
  have a36 : 36 ∈ cross x i := by rw [bx];decide
  have a38 : 38 ∈ cross x i := by rw [bx];decide
  have h : i < x 36 + 36 := (mem_filter.mp a36).2.2
  have q : x 38 ≤ i := (mem_filter.mp a38).2.1
  have sr := p.2.2.2.2 35 (by decide) 38 (by decide) (by decide)
  have x38 : x 38 = 35 := by omega
  have sx (u) (mu : u ∈ ({30,35,36,37}:Finset ℕ))
      (r) (mr : r ∈ ({30,35,36,37}:Finset ℕ)) (ne : u ≠ r) :
      y u+u ≤ y r ∨ y r+r ≤ y u :=
    separateAt p.2.2.2.2 (k:=0) (show u ∈ cross x 0 from by rwa [ax]) (show r ∈ cross x 0 from by rwa [ax]) ne
  have sy (u) (mu : u ∈ ({27,36,37,38}:Finset ℕ))
      (r) (mr : r ∈ ({27,36,37,38}:Finset ℕ)) (ne : u ≠ r) :
      y u+u ≤ y r ∨ y r+r ≤ y u :=
    separateAt p.2.2.2.2 (k:=i) (show u ∈ cross x i from by rwa [bx]) (show r ∈ cross x i from by rwa [bx]) ne
  have z30 := p.2.1 30 (by decide)
  have z36 := p.2.1 36 (by decide)
  have z37 := p.2.1 37 (by decide)
  have z27 := p.2.1 27 (by decide)
  have u0 := sx 30 (by decide) 35 (by decide) (by decide)
  have u1 := sx 30 (by decide) 36 (by decide) (by decide)
  have u2 := sx 30 (by decide) 37 (by decide) (by decide)
  have u3 := sx 36 (by decide) 37 (by decide) (by decide)
  have u4 := sy 36 (by decide) 38 (by decide) (by decide)
  have u5 := sy 37 (by decide) 38 (by decide) (by decide)
  have y30 : y 30 = 35 := by omega
  have tall : (y 36 = 65 ∧ y 37 = 101) ∨ (y 37 = 65 ∧ y 36 = 102) := by omega
  have u6 := sy 27 (by decide) 36 (by decide) (by decide)
  have u7 := sy 27 (by decide) 37 (by decide) (by decide)
  have u8 := sy 27 (by decide) 38 (by decide) (by decide)
  have y27 : y 27 = 38 := by omega
  exact ⟨xa,xb,xc,xd,x38,ya,yb,yc,yd,y30,y27,tall⟩

theorem near (p : valid x y) (h : k < 69) : 125 ≤ load x k := by
  have w := single_le_sum (f:=fun i => 138-load x i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
  have a : 138-load x k ≤ 13 := w.trans (caps p).1
  omega

theorem start27 (p : valid x y) (a : pattern x y i j) : x 27 = 30 := by
  have w := corners p a
  obtain ⟨ax,_,bx,_⟩ := a
  have v : 36 ∈ cross x i := by rw [bx];decide
  have u : 27 ∈ cross x i := by rw [bx];decide
  have hi : i < x 36+36 := (mem_filter.mp v).2.2
  have k : x 27 ≤ i := (mem_filter.mp u).2.1
  have xc := w.x36
  have h := p.2.2.2.2 30 (by decide) 27 (by decide) (by decide)
  rw [w.x30,w.y30,w.y27] at h
  by_contra n
  have sub : cross x 30 ⊆ {2,3,4,5,35,36,37} := by
    intro s m
    obtain ⟨ms,l,r⟩ := mem_filter.mp m
    change 30 < x s+s at r
    have b := bounds ms
    by_cases z : x s = 0
    · have sm : s ∈ cross x 0 :=
        mem_filter.mpr ⟨ms,z.le,by simp only [id];omega⟩
      rw [ax] at sm
      simp only [mem_insert,mem_singleton] at sm ⊢
      omega
    have lo : 30 ≤ x s := by
      apply Window38.notYet (capacity p.2.1 p.2.2.2.2)
        (show 0 ∈ cuts x 4 138 from ?_) ?_ ms (fun d => z (Window38.starts0 d))
      · unfold cuts
        rw [mem_filter]
        change 0 ∈ range 138 ∧ (cross x 0).card = 4 ∧ length (cross x 0) = 138
        rw [ax]
        decide
      · rw [ax];decide
    by_cases ze : i < x s+s
    · have r0 : s ∈ cross x i := mem_filter.mpr ⟨ms,by omega,ze⟩
      rw [bx] at r0
      have : s ≠ 27 := by intro e;subst s;omega
      have : s ≠ 38 := by intro e;subst s;have := w.x38;omega
      simp only [mem_insert,mem_singleton] at r0 ⊢
      omega
    simp only [mem_insert,mem_singleton]
    omega
  have g : load x 30 ≤ ∑ s ∈ ({2,3,4,5,35,36,37} : Finset ℕ), s :=
    sum_le_sum_of_subset sub
  have l : (∑ s ∈ ({2,3,4,5,35,36,37} : Finset ℕ), s) = 122 := by decide
  have := near p (k:=30) (by decide)
  omega

theorem level (p : valid x y) (a : pattern x y i j) :
    y 31 = 32 ∧ y 34 = 33 ∧
    ∀ s ∈ pieces, s ∉ ({32,33,35,38,31,34}:Finset ℕ) → 35 ≤ y s := by
  have w := corners p a
  obtain ⟨_,ay,_,by'⟩ := a
  have v : 35 ∈ cross y j := by rw [by'];decide
  have u : 31 ∈ cross y j := by rw [by'];decide
  have f : 34 ∈ cross y j := by rw [by'];decide
  have j0 : j < y 35+35 := (mem_filter.mp v).2.2
  rw [w.y35] at j0
  have hj : 0 ∈ cuts y 4 138 := by
    unfold cuts
    rw [mem_filter]
    change 0 ∈ range 138 ∧ (cross y 0).card = 4 ∧ length (cross y 0) = 138
    rw [ay]
    decide
  have late (s) (ms : s ∈ pieces) (n : s ∉ ({32,33,35,38}:Finset ℕ)) : 32 ≤ y s :=
    Window38.notYet (a:=32) (capacity p.1 (flip p.2.2.2.2)) hj
      (by rw [ay];decide) ms (by rwa [ay])
  have l31 := late 31 (by decide) (by decide)
  have l34 := late 34 (by decide) (by decide)
  have j1 := (mem_filter.mp u).2.1
  have j2 := (mem_filter.mp f).2.1
  have y32 := w.y32
  have y33 := w.y33
  have y35 := w.y35
  have y38 := w.y38
  have k34 : 33 ≤ y 34 := by
    by_contra! bad
    have sub : ({33,34,35,38} : Finset ℕ) ⊆ cross y 32 := by
      intro s ms
      simp only [mem_insert,mem_singleton] at ms
      rcases ms with rfl|rfl|rfl|rfl <;>
        exact mem_filter.mpr ⟨by decide,by omega,by simp only [id];omega⟩
    have g : (∑ s ∈ ({33,34,35,38} : Finset ℕ), s) ≤ load y 32 :=
      sum_le_sum_of_subset sub
    have : (∑ s ∈ ({33,34,35,38} : Finset ℕ), s) = 140 := by decide
    have := capacity p.1 (flip p.2.2.2.2) 32
    omega
  have early (s) (ms : s ∈ pieces) (n : s ∉ ({32,33,35,38,31,34}:Finset ℕ))
      (l : y s ≤ j) : s = 2 := by
    have q := late _ ms (by simp only [mem_insert,mem_singleton] at n ⊢;tauto)
    have := bounds ms
    by_contra ns
    have z : s ∈ cross y j := mem_filter.mpr ⟨ms,l,by simp only [id];omega⟩
    rw [by'] at z
    simp only [mem_insert,mem_singleton] at n z
    tauto
  have g31 : y 31 = 32 := by
    by_contra! bad
    have sub : cross y 32 ⊆ {2,33,35,38} := by
      intro s m
      obtain ⟨ms,l,r⟩ := mem_filter.mp m
      change 32 < y s+s at r
      by_cases h : s ∈ ({32,33,35,38,31,34}:Finset ℕ)
      · simp only [mem_insert,mem_singleton] at h ⊢
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      have := early s ms h (by omega)
      simp [this]
    have g : load y 32 ≤ ∑ s ∈ ({2,33,35,38} : Finset ℕ), s :=
      sum_le_sum_of_subset sub
    have : (∑ s ∈ ({2,33,35,38} : Finset ℕ), s) = 108 := by decide
    have := near (flipValid p) (k:=32) (by decide)
    omega
  have g34 : y 34 = 33 := by
    by_contra! bad
    have sub : cross y 33 ⊆ {2,31,35,38} := by
      intro s m
      obtain ⟨ms,l,r⟩ := mem_filter.mp m
      change 33 < y s+s at r
      by_cases h : s ∈ ({32,33,35,38,31,34}:Finset ℕ)
      · simp only [mem_insert,mem_singleton] at h ⊢
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      have := early s ms h (by omega)
      simp [this]
    have g : load y 33 ≤ ∑ s ∈ ({2,31,35,38} : Finset ℕ), s :=
      sum_le_sum_of_subset sub
    have : (∑ s ∈ ({2,31,35,38} : Finset ℕ), s) = 106 := by decide
    have := near (flipValid p) (k:=33) (by decide)
    omega
  refine ⟨g31,g34,?_⟩
  intro s ms n
  have q := late _ ms (by simp only [mem_insert,mem_singleton] at n ⊢;tauto)
  have bs := bounds ms
  by_contra! bad
  let k := max 33 (y s)
  have sub : ({31,34,35,38}:Finset ℕ) ⊆ cross y k := by
    intro r mr
    simp only [mem_insert,mem_singleton] at mr
    rcases mr with rfl|rfl|rfl|rfl <;>
      exact mem_filter.mpr ⟨by decide,by unfold k;omega,by simp only [id,k];omega⟩
  have sm : s ∈ cross y k :=
    mem_filter.mpr ⟨ms,le_max_right _ _,by simp only [id,k];omega⟩
  have same := Window38.equal (capacity p.1 (flip p.2.2.2.2))
    (i:=j) (j:=k) (by
      unfold cuts
      rw [mem_filter]
      change j ∈ range 138 ∧ (cross y j).card = 4 ∧ length (cross y j) = 138
      rw [by']
      exact ⟨mem_range.mpr (by omega),by decide⟩) (by rwa [by'])
  rw [←same,by'] at sm
  simp only [mem_insert,mem_singleton] at sm n
  tauto

end Channel38

namespace Channel38
open Finset Count38 Squares38 ShortLine38 Space38
set_option maxHeartbeats 18000000
set_option maxRecDepth 45000

variable {x y : Axis} {S : Batch} {Q : Active} {n t D i s b : ℕ}


variable {j k r : ℕ}

theorem right (p : valid x y) (a : pattern x y i j) :
    (x 31 = 73 ∧ x 34 = 104) ∨ (x 34 = 73 ∧ x 31 = 107) := by
  have w := corners p a
  have z (u) (mu : u ∈ ({31,34,35,38}:Finset ℕ))
      (r) (mr : r ∈ ({31,34,35,38}:Finset ℕ)) (ne : u ≠ r) :
      x u+u ≤ x r ∨ x r+r ≤ x u :=
    separateAt (flip p.2.2.2.2)
      (show u ∈ cross y j from by rwa [a.2.2.2])
      (show r ∈ cross y j from by rwa [a.2.2.2]) ne
  have z1 := z 31 (by decide) 34 (by decide) (by decide)
  have z2 := z 31 (by decide) 35 (by decide) (by decide)
  have z3 := z 31 (by decide) 38 (by decide) (by decide)
  have z4 := z 34 (by decide) 35 (by decide) (by decide)
  have z5 := z 34 (by decide) 38 (by decide) (by decide)
  have b1 := p.1 31 (by decide)
  have b2 := p.1 34 (by decide)
  have h1 := w.x35
  have h2 := w.x38
  omega

def shell : Finset ℕ := {27,30,31,32,33,34,35,36,37,38}

theorem pocket (p : valid x y) (a : pattern x y i j)
    (ms : s ∈ pieces) (ns : s ∉ shell) (early : y s < 38) :
    (s = 2 ∨ s = 3) ∧ 30 ≤ x s ∧ x s+s ≤ 35 ∧ 35 ≤ y s ∧ y s+s ≤ 38 := by
  have w := corners p a
  obtain ⟨g31,g34,rest⟩ := level p a
  have g27 := start27 p a
  have bx := p.1 _ ms
  have sp := p.2.2.2.2 _ ms
  have bs := bounds ms
  have wall := right p a
  simp only [shell,mem_insert,mem_singleton] at ns
  have late := rest s ms (by simp only [mem_insert,mem_singleton];tauto)
  have z1 := sp 30 (by decide) (by tauto)
  have z2 := sp 38 (by decide) (by tauto)
  have z3 := sp 31 (by decide) (by tauto)
  have z4 := sp 34 (by decide) (by tauto)
  have z5 := sp 27 (by decide) (by tauto)
  rw [w.x30,w.y30] at z1
  rw [w.x38,w.y38] at z2
  rw [g31] at z3
  rw [g34] at z4
  rw [g27,w.y27] at z5
  omega

def activeSet : Finset ℕ := {2,3,30,31,32,33,34,35,38}

theorem lowMass (p : valid x y) (a : pattern x y i j) :
    mass y 38 = 5228 + (if y 2 < 38 then 4 else 0) + (if y 3 < 38 then 9 else 0) := by
  have w := corners p a
  obtain ⟨g31,g34,_⟩ := level p a
  have z (s) (ms : s ∈ pieces) (ns : s ∉ activeSet) : 38 ≤ y s := by
    by_contra! h
    by_cases l : s ∈ shell
    · have t := w.tall
      have q := w.y27
      simp only [shell,activeSet,mem_insert,mem_singleton] at ns l
      have : s=27 ∨ s=36 ∨ s=37 := by tauto
      rcases this with rfl|rfl|rfl <;> omega
    have q := (pocket p a ms l h).1
    simp only [activeSet,mem_insert,mem_singleton] at ns
    tauto
  have t2 : min 2 (38-y 2)*2 = if y 2 < 38 then 4 else 0 := by
    split
    next h =>
      have := (pocket p a (s:=2) (by decide) (by decide) h).2.2.2.2
      omega
    next => omega
  have t3 : min 3 (38-y 3)*3 = if y 3 < 38 then 9 else 0 := by
    split
    next h =>
      have := (pocket p a (s:=3) (by decide) (by decide) h).2.2.2.2
      omega
    next => omega
  have eq : mass y 38 = ∑ s ∈ activeSet, min s (38-y s)*s := by
    symm
    apply sum_subset (show activeSet ⊆ pieces by decide)
    intro s ms ns
    rw [Nat.sub_eq_zero_of_le (z _ ms ns),min_zero,zero_mul]
  rw [eq]
  simp only [activeSet,sum_insert (by decide : 2 ∉ ({3,30,31,32,33,34,35,38}:Finset ℕ)),
    sum_insert (by decide : 3 ∉ ({30,31,32,33,34,35,38}:Finset ℕ)),
    sum_insert (by decide : 30 ∉ ({31,32,33,34,35,38}:Finset ℕ)),
    sum_insert (by decide : 31 ∉ ({32,33,34,35,38}:Finset ℕ)),
    sum_insert (by decide : 32 ∉ ({33,34,35,38}:Finset ℕ)),
    sum_insert (by decide : 33 ∉ ({34,35,38}:Finset ℕ)),
    sum_insert (by decide : 34 ∉ ({35,38}:Finset ℕ)),
    sum_insert (by decide : 35 ∉ ({38}:Finset ℕ)),sum_singleton,
    t2,t3,w.y30,g31,w.y32,w.y33,g34,w.y35,w.y38]
  omega

theorem credit (p : valid x y) (a : pattern x y i j) :
    (y 2 < 38 ∧ y 3 < 38 ∧ paid y 38 = 3) ∨
    (38 ≤ y 2 ∧ y 3 < 38 ∧ paid y 38 = 7) ∨
    (y 2 < 38 ∧ 38 ≤ y 3 ∧ paid y 38 = 12) := by
  have q : paid y 38 ≤ paid y 69 :=
    sum_le_sum_of_subset (range_mono (by decide : 38 ≤ 69))
  have h := (caps (flipValid p)).1
  have r := balance (flipValid p) 38
  rw [lowMass p a] at r
  split_ifs at r <;> omega

end Channel38

namespace Channel38
open Finset Count38 Squares38 ShortLine38 Space38 Four38
set_option maxHeartbeats 18000000
set_option maxRecDepth 45000

variable {x y : Axis} {S : Batch} {Q : Active} {n t D i s b : ℕ}


variable {j k r : ℕ}

def guardSet : Finset ℕ := {27,30,31,34}

theorem guards (p : valid x y) (a : pattern x y i j) (k0 : 38 ≤ k) (k1 : k < 63) :
    guardSet ⊆ cross y k := by
  have w := corners p a
  obtain ⟨l,r,_⟩ := level p a
  have z1 := w.y30
  have z2 := w.y27
  intro s ms
  simp only [guardSet,mem_insert,mem_singleton] at ms
  rcases ms with rfl|rfl|rfl|rfl <;>
    exact mem_filter.mpr ⟨by decide,by omega,by simp only [id];omega⟩

theorem guardCount (p : valid x y) (a : pattern x y i j) (k0 : 38 ≤ k) (k1 : k < 63) :
    122 + (∑ s ∈ cross y k \ guardSet, s) = load y k := by
  have g : (∑ s ∈ guardSet, s) = 122 := by decide
  rw [←g,add_comm]
  exact sum_sdiff (guards p a k0 k1)

theorem narrow (p : valid x y) (a : pattern x y i j) (k0 : 38 ≤ k) (k1 : k < 63)
    (m : s ∈ cross y k \ guardSet) :
    2 ≤ s ∧ s ≤ 16 ∧ 38 ≤ y s ∧ 57 ≤ x s ∧ x s+s ≤ 73 := by
  obtain ⟨ms,n⟩ := mem_sdiff.mp m
  have t := subset y k ms
  have u := bounds t
  have g := guardCount p a k0 k1
  have q : s ≤ ∑ z ∈ cross y k \ guardSet, z :=
    single_le_sum (f:=id) (fun r _ => Nat.zero_le _) m
  have cap := capacity p.1 (flip p.2.2.2.2) k
  have sm : s ≤ 16 := by omega
  have l : 38 ≤ y s := by
    by_contra! e
    have ns : s ∉ shell := by
      simp only [shell,mem_insert,mem_singleton]
      omega
    have w := (pocket p a t ns e).2.2.2.2
    have h : k < y s+s := (mem_filter.mp ms).2.2
    omega
  have w := corners p a
  have f (r : ℕ) (z : r ∈ guardSet) : x s+s ≤ x r ∨ x r+r ≤ x s :=
    separateAt (flip p.2.2.2.2) ms (guards p a k0 k1 z) (by intro e;subst s;contradiction)
  have z1 := f 30 (by decide)
  have z2 := f 27 (by decide)
  have z3 := f 31 (by decide)
  have z4 := f 34 (by decide)
  rw [w.x30] at z1
  rw [start27 p a] at z2
  have := right p a
  have bx := p.1 _ t
  exact ⟨u.1,sm,l,by omega,by omega⟩

theorem runEq (nd : S.Nodup) (y : Axis) (k : ℕ) :
    run y S k = ∑ s ∈ active S.toFinset y id k, s := by
  rw [active,sum_filter]
  induction S with
  | nil => simp [run]
  | cons s l ih =>
    obtain ⟨z,d⟩ := List.nodup_cons.mp nd
    rw [run,List.toFinset_cons,sum_insert (by simpa using z : s ∉ l.toFinset),ih d]
    rfl

def inventory (y : Axis) (S : Batch) : Prop :=
  S.Nodup ∧ ∀ s, s ∈ S ↔ 2 ≤ s ∧ s < 17 ∧ 38 ≤ y s

theorem countRow (p : valid x y) (a : pattern x y i j) (h : inventory y S)
    (k0 : 38 ≤ k) (k1 : k < 63) :
    122 + run y S k = load y k := by
  have eq : active S.toFinset y id k = cross y k \ guardSet := by
    ext s
    constructor
    · intro m
      obtain ⟨v,t,b⟩ := mem_filter.mp m
      obtain ⟨l,r,_⟩ := (h.2 s).mp (List.mem_toFinset.mp v)
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega),t,b⟩,?_⟩
      simp only [guardSet,mem_insert,mem_singleton]
      omega
    intro m
    obtain ⟨l,r,d,_⟩ := narrow p a k0 k1 m
    obtain ⟨_,u,v⟩ := mem_filter.mp (mem_sdiff.mp m).1
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((h.2 s).mpr ⟨l,by omega,d⟩),u,v⟩
  rw [runEq h.1,eq]
  exact guardCount p a k0 k1

theorem viable (p : valid x y) (a : pattern x y i j) (h : inventory y S)
    (limit : n = 25) (out : y 16 ≠ 38 ∧ y 16 ≠ 48) (pay : paid y 38+D=13) :
    test n D S [] = true := by
  have eq (k) (hk : k < n) : 122+run y S (38+k) = load y (38+k) :=
    countRow p a h (by omega) (by omega)
  apply follow (y:=y) (t:=38) (u:=fun k => run y S (38+k)) (by omega) out
    (fun s m => ((h.2 s).mp m).2.2) (fun s m => by have := ((h.2 s).mp m).1;omega)
  · intro k _
    simp [score]
  · intro k hk
    have := capacity p.1 (flip p.2.2.2.2) (38+k)
    have := eq k hk
    omega
  have z : paid y (38+n) = paid y 38 + (∑ k ∈ range n, (138-load y (38+k))) := by
    exact sum_range_add (fun k => 138-load y k) 38 n
  have f : (∑ k ∈ range n, (138-load y (38+k))) =
      ∑ k ∈ range n, (16-run y S (38+k)) := by
    exact sum_congr rfl fun k hk => by have := eq k (mem_range.mp hk);omega
  rw [f] at z
  have le : paid y (38+n) ≤ paid y 69 := sum_le_sum_of_subset (range_mono (by omega))
  have := (caps (flipValid p)).1
  omega


def stock (y : Axis) : Batch :=
  (if 38 ≤ y 2 then [2] else []) ++ (if 38 ≤ y 3 then [3] else []) ++ sizes

theorem actual (p : valid x y) (a : pattern x y i j) : inventory y (stock y) := by
  have w : sizes.toFinset = Icc 4 16 := by decide
  refine ⟨by unfold stock;split_ifs <;> decide,?_⟩
  intro s
  have q : s ∈ sizes ↔ 4 ≤ s ∧ s < 17 := by
    rw [←List.mem_toFinset,w,mem_Icc]
    omega
  have lo (l : 4 ≤ s) (r : s < 17) : 38 ≤ y s := by
    by_contra! e
    have z := (pocket p a (s:=s) (mem_Icc.mpr (by omega))
      (by simp only [shell,mem_insert,mem_singleton];omega) e).1
    omega
  have test2 : s ∈ (if 38 ≤ y 2 then ([2]:Batch) else []) ↔ s = 2 ∧ 38 ≤ y 2 := by
    by_cases z : 38 ≤ y 2 <;> simp [z]
  have test3 : s ∈ (if 38 ≤ y 3 then ([3]:Batch) else []) ↔ s = 3 ∧ 38 ≤ y 3 := by
    by_cases z : 38 ≤ y 3 <;> simp [z]
  rw [stock,List.mem_append,List.mem_append,test2,test3,q]
  by_cases b : s = 2
  · subst s;omega
  by_cases d : s = 3
  · subst s;omega
  omega

theorem gate (p : valid x y) (a : pattern x y i j) :
    x 16 = 57 ∧ (y 16 = 38 ∨ y 16 = 48) := by
  have h := actual p a
  have ok : y 16 = 38 ∨ y 16 = 48 := by
    by_contra! out
    rcases credit p a with ⟨b,d,e⟩|⟨b,d,e⟩|⟨b,d,e⟩
    · have w : stock y = sizes := by simp [stock,not_le.mpr b,not_le.mpr d]
      rw [w] at h
      exact Bool.false_ne_true (off16.1.symm.trans (viable (D:=10) p a h rfl out (by omega)))
    · have w : stock y = 2::sizes := by simp [stock,b,not_le.mpr d]
      rw [w] at h
      exact Bool.false_ne_true (off16.2.1.symm.trans (viable (D:=6) p a h rfl out (by omega)))
    have w : stock y = 3::sizes := by simp [stock,d,not_le.mpr b]
    rw [w] at h
    exact Bool.false_ne_true (off16.2.2.symm.trans (viable (D:=1) p a h rfl out (by omega)))
  have n : 16 ∈ cross y (y 16) \ guardSet :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨by decide,le_rfl,by simp only [id];omega⟩,by decide⟩
  obtain ⟨_,_,_,v,w⟩ := narrow p a (by omega) (by omega) n
  exact ⟨by omega,ok⟩

theorem both (p : valid x y) (mx : 0 ∈ cuts x 4 138) (my : 0 ∈ cuts y 4 138)
    (u : i ∈ cuts x 4 138) (v : j ∈ cuts y 4 138)
    (m : cross x 0 ≠ cross x i) (n : cross y 0 ≠ cross y j) :
    (x 16 = 57 ∧ (y 16 = 38 ∨ y 16 = 48)) ∨ (y 16 = 57 ∧ (x 16 = 38 ∨ x 16 = 48)) := by
  rcases Window38.double p.1 p.2.1 p.2.2.2.2 p.2.2.1 p.2.2.2.1 mx my u v m n with h|h
  · exact .inl (gate p (i:=i) (j:=j) h)
  exact .inr (gate (flipValid p) (i:=j) (j:=i) h)

end Channel38

namespace Channel38
open Finset Count38 Squares38 ShortLine38 Space38 Four38
set_option maxHeartbeats 18000000
set_option maxRecDepth 3400

variable {x y : Axis} {S : Batch} {Q : Active} {n t D i s b : ℕ}

variable {j k r d : ℕ}

def fixed (r k : ℕ) :=
  (if k < 65 then 57 else if k < 65+r then r else 73-r) +
    (if k < 63 then 31 else 0) + (if k < 67 then 34 else 0)

def job (y : Axis) (s k : ℕ) :=
  if y s ≤ k ∧ k < y s+s then s else 0

def plate (y : Axis) := if y 36 = 65 then 36 else 37

theorem tally (f : ℕ → ℕ) :
    (∑ s ∈ shell, f s) =
      (f 27 + f 30) + (f 36 + f 37) + f 31 + f 34 + (f 32 + f 33 + f 35 + f 38) := by
  unfold shell
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  omega

theorem fixedSum (p : valid x y) (a : pattern x y i j)
    (l : 38 ≤ k) (r0 : k < 138) :
    (∑ s ∈ shell, job y s k) = fixed (plate y) k := by
  have w := corners p a
  obtain ⟨g31,g34,_⟩ := level p a
  have z (s) (lo : y s+s ≤ k) : job y s k = 0 := by unfold job;split <;> omega
  have u32 := z 32 (by rw [w.y32];omega)
  have u33 := z 33 (by rw [w.y33];omega)
  have u35 := z 35 (by rw [w.y35];omega)
  have u38 := z 38 (by rw [w.y38];omega)
  have low : job y 27 k + job y 30 k = if k < 65 then 57 else 0 := by
    unfold job
    rw [w.y27,w.y30]
    split_ifs <;> omega
  have v31 : job y 31 k = if k < 63 then 31 else 0 := by
    unfold job
    rw [g31]
    split_ifs <;> omega
  have v34 : job y 34 k = if k < 67 then 34 else 0 := by
    unfold job
    rw [g34]
    split_ifs <;> omega
  have top : job y 36 k + job y 37 k =
      if k < 65 then 0 else if k < 65+plate y then plate y else 73-plate y := by
    unfold job plate
    rcases w.tall with ⟨u,v⟩|⟨v,u⟩ <;> rw [u,v] <;> norm_num <;> split_ifs <;> omega
  rw [tally,u32,u33,u35,u38,v31,v34,low,top]
  unfold fixed
  by_cases e : k < 65
  · simp only [if_pos e,add_zero]
  simp only [if_neg e,add_zero,zero_add]

def rest (y : Axis) := (pieces \ shell).filter (fun s => 38 ≤ y s)
def lane (r d : ℕ) : Finset ℕ :=
  ((Icc 2 29) \ {27}).filter (fun s => (s ≠ 2 ∨ d = 6) ∧ (s ≠ 3 ∨ d = 1) ∧ (r = 36 ∨ r = 37))

theorem remaining (p : valid x y) (a : pattern x y i j) :
    ∃ d, (d = 10 ∨ d = 6 ∨ d = 1) ∧ paid y 38 + d = 13 ∧
      rest y = lane (plate y) d := by
  have h : plate y = 36 ∨ plate y = 37 := by unfold plate;split <;> simp
  have m0 : pieces \ shell = Icc 2 29 \ {27} := by
    ext v
    simp only [mem_sdiff,pieces,mem_Icc,shell,mem_insert,mem_singleton]
    omega
  have z (s) (ms : s ∈ pieces \ shell) (c : s ≠ 2) (g : s ≠ 3) : 38 ≤ y s := by
    by_contra! b
    exact (pocket p a (mem_sdiff.mp ms).1 (mem_sdiff.mp ms).2 b).1.elim c g
  have rule (d : ℕ) (u : 38 ≤ y 2 ↔ d = 6) (v : 38 ≤ y 3 ↔ d = 1) :
      rest y = lane (plate y) d := by
    unfold rest lane
    rw [←m0]
    refine filter_congr fun s ms => ?_
    by_cases l : s = 2
    · subst s
      simp [u,h]
    by_cases b : s = 3
    · subst s
      simp [v,h]
    simp [z s ms l b,l,b,h]
  rcases credit p a with ⟨b,c,e⟩|⟨b,c,e⟩|⟨b,c,e⟩
  · exact ⟨10,by decide,by omega,rule _ (by omega) (by omega)⟩
  · exact ⟨6,by decide,by omega,rule _ (by omega) (by omega)⟩
  exact ⟨1,by decide,by omega,rule _ (by omega) (by omega)⟩

theorem subSum (A B : Finset ℕ) (g : ℕ → ℕ) (Pred : ℕ → Prop)
    [DecidablePred Pred] (incl : B ⊆ A)
    (small : ∀ s ∈ A \ B, ¬Pred s → g s = 0) :
    (∑ s ∈ A, g s) = (∑ s ∈ (A \ B).filter Pred, g s) + (∑ s ∈ B, g s) := by
  have h : (∑ s ∈ (A \ B).filter Pred, g s) = (∑ s ∈ A \ B, g s) := by
    apply sum_subset (filter_subset _ _)
    exact fun s ms n => small s ms (fun d => n (mem_filter.mpr ⟨ms,d⟩))
  rw [h]
  exact (sum_sdiff incl).symm

theorem splitLoad (p : valid x y) (a : pattern x y i j)
    (l : 38 ≤ k) (r0 : k < 138) :
    load y k = (∑ s ∈ rest y, job y s k) + fixed (plate y) k := by
  have h : load y k = ∑ s ∈ pieces, job y s k := by
    unfold load active
    rw [sum_filter]
    rfl
  have incl : shell ⊆ pieces := by
    intro s ms
    simp only [shell,mem_insert,mem_singleton] at ms
    apply mem_Icc.mpr;omega
  have z (s) (ms : s ∈ pieces \ shell) (n : ¬ 38 ≤ y s) : job y s k = 0 := by
    have w := (pocket p a (mem_sdiff.mp ms).1 (mem_sdiff.mp ms).2 (by omega)).2.2.2.2
    unfold job;split <;> omega
  exact h.trans ((subSum pieces shell (fun s => job y s k) (fun s => 38 ≤ y s) incl z).trans
    (congrArg (fun n => (∑ s ∈ rest y, job y s k) + n) (fixedSum p a l r0)))

def profile (r d : ℕ) (z : Axis) : Prop :=
  (∀ s ∈ lane r d, 38 ≤ z s ∧ z s+s ≤ 138) ∧
  (∀ k ∈ Ico 38 138, (∑ s ∈ lane r d, job z s k) + fixed r k ≤ 138) ∧
  (∑ k ∈ Ico 38 69, (138-((∑ s ∈ lane r d, job z s k) + fixed r k))) ≤ d

theorem six (p : valid x y) (a : pattern x y i j) :
    ∃ r ∈ ({36,37}:Finset ℕ), ∃ d ∈ ({10,6,1}:Finset ℕ), profile r d y := by
  obtain ⟨d,h,u,w⟩ := remaining p a
  refine ⟨plate y,by unfold plate;split <;> decide,d,by simpa only [mem_insert,mem_singleton] using h,?_⟩
  unfold profile
  rw [←w]
  refine ⟨?_,?_,?_⟩
  · intro s ms
    obtain ⟨m,lo⟩ := mem_filter.mp ms
    exact ⟨lo,p.2.1 _ (mem_sdiff.mp m).1⟩
  · intro k mk
    obtain ⟨e,f⟩ := mem_Ico.mp mk
    rw [←splitLoad p a e f]
    exact capacity p.1 (flip p.2.2.2.2) _
  have eq : (∑ k ∈ Ico 38 69, (138-((∑ s ∈ rest y, job y s k) + fixed (plate y) k))) =
      ∑ k ∈ Ico 38 69, (138-load y k) := by
    apply sum_congr rfl
    intro k mk
    obtain ⟨e,f⟩ := mem_Ico.mp mk
    rw [splitLoad p a e (by omega)]
  rw [eq]
  have idc : Ico 38 69 = range 69 \ range 38 := by
    ext v
    simp only [mem_sdiff,mem_range,mem_Ico]
    omega
  rw [idc]
  have q : (∑ k ∈ range 69 \ range 38, (138-load y k)) + paid y 38 = paid y 69 :=
    sum_sdiff (range_mono (by decide : 38 ≤ 69))
  have := (caps (flipValid p)).1
  omega

def residual : Prop :=
  ∀ r ∈ ({36,37}:Finset ℕ), ∀ d ∈ ({10,6,1}:Finset ℕ), ¬∃ z, profile r d z

theorem excluded (verified : residual) (p : valid x y) (mx : 0 ∈ cuts x 4 138)
    (my : 0 ∈ cuts y 4 138) (u : i ∈ cuts x 4 138) (v : j ∈ cuts y 4 138)
    (m : cross x 0 ≠ cross x i) (n : cross y 0 ≠ cross y j) : False := by
  rcases Window38.double p.1 p.2.1 p.2.2.2.2 p.2.2.1 p.2.2.2.1 mx my u v m n with w|w
  · obtain ⟨r,mr,d,md,q⟩ := six (i:=i) (j:=j) p w
    exact verified r mr d md ⟨y,q⟩
  obtain ⟨r,mr,d,md,q⟩ := six (i:=j) (j:=i) (flipValid p) w
  exact verified r mr d md ⟨x,q⟩

end Channel38

namespace Normalize38
open Finset Count38 Squares38 ShortLine38 Space38 Four38 Channel38
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
variable {x y : Axis} {i j s t k u : ℕ}

theorem exterior (p : valid x y) (a : pattern x y i j)
    (ms : s ∈ pieces) (hs : 4 ≤ s) :
    x s+s ≤ 30 ∨ 35 ≤ x s ∨ y s+s ≤ 35 ∨ 38 ≤ y s := by
  by_cases d : 38 ≤ y s
  · exact .inr (.inr (.inr d))
  have w := corners p a
  by_cases n : s ∈ shell
  · have q := right p a
    simp only [shell,mem_insert,mem_singleton] at n
    rcases n with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have := w.y27; omega
    · have := w.x30; omega
    · omega
    · have := w.y32; omega
    · have := w.y33; omega
    · omega
    · have := w.y35; omega
    · have := w.tall; omega
    · have := w.tall; omega
    · have := w.x38; omega
  have := (pocket p a ms n (by omega)).1
  omega

def reset (z : Axis) (b c : ℕ) : Axis :=
  fun s => if s = 2 then b else if s = 3 then c else z s

theorem resetLarge (z : Axis) (b c s : ℕ) (l : 4 ≤ s) : reset z b c s = z s := by
  unfold reset; split_ifs <;> omega

theorem resetInside (p : inside x) (b c : ℕ) (hb : b ≤ 35) (hc : c ≤ 35) :
    inside (reset x b c) := by
  intro s ms
  have := p s ms
  unfold reset; split_ifs <;> omega

theorem resetMass (x : Axis) (b c : ℕ) (hb : b ≤ 35) (hc : c ≤ 35) :
    mass x 69 ≤ mass (reset x b c) 69 := by
  apply sum_le_sum
  intro s ms
  apply Nat.mul_le_mul_right
  unfold reset; split_ifs <;> omega

theorem resetCross (x : Axis) (b c : ℕ) (hk : cross x k ⊆ shell)
    (n2 : ¬(b ≤ k ∧ k < b+2)) (n3 : ¬(c ≤ k ∧ k < c+3)) :
    cross (reset x b c) k = cross x k := by
  ext s
  have high (m : s ∈ cross x k) : 4 ≤ s := by
    have := hk m
    simp only [shell,mem_insert,mem_singleton] at this
    omega
  constructor
  · intro m
    obtain ⟨v,r,w⟩ := mem_filter.mp m
    simp only [reset,id] at r w
    apply mem_filter.mpr
    refine ⟨v,?_⟩
    simp only [id]
    split_ifs at r w <;> omega
  intro m
  have g := high m
  obtain ⟨v,r,w⟩ := mem_filter.mp m
  apply mem_filter.mpr
  rw [resetLarge _ _ _ _ g]
  exact ⟨v,r,w⟩

theorem marks (p : valid x y) (a : pattern x y i j) :
    i = 35 ∧ (j = 33 ∨ j = 34) := by
  have w := corners p a
  have a36 : 36 ∈ cross x i := by rw [a.2.2.1];decide
  have a38 : 38 ∈ cross x i := by rw [a.2.2.1];decide
  have b35 : 35 ∈ cross y j := by rw [a.2.2.2];decide
  have b34 : 34 ∈ cross y j := by rw [a.2.2.2];decide
  have l : i < x 36 + 36 := (mem_filter.mp a36).2.2
  have r := (mem_filter.mp a38).2.1
  have h : j < y 35 + 35 := (mem_filter.mp b35).2.2
  have u := (mem_filter.mp b34).2.1
  have := w.x36
  have := w.x38
  have := w.y35
  have := (level p a).2.1
  omega

theorem resetValid (p : valid x y) (a : pattern x y i j) :
    valid (reset x 30 32) (reset y 35 35) := by
  refine ⟨resetInside p.1 _ _ (by decide) (by decide),
    resetInside p.2.1 _ _ (by decide) (by decide),
    p.2.2.1.trans (resetMass _ _ _ (by decide) (by decide)),
    p.2.2.2.1.trans (resetMass _ _ _ (by decide) (by decide)),?_⟩
  intro s ms t mt ne
  have bs := bounds ms
  have bt := bounds mt
  by_cases hs : 4 ≤ s
  · rw [resetLarge _ _ _ _ hs,resetLarge y _ _ _ hs]
    by_cases ht : 4 ≤ t
    · rw [resetLarge _ _ _ _ ht,resetLarge y _ _ _ ht]
      exact p.2.2.2.2 _ ms _ mt ne
    have := exterior p a ms hs
    have m : t = 2 ∨ t = 3 := by omega
    rcases m with rfl|rfl <;> norm_num [reset] <;> omega
  have m : s = 2 ∨ s = 3 := by omega
  by_cases ht : 4 ≤ t
  · rw [resetLarge _ _ _ _ ht,resetLarge y _ _ _ ht]
    have := exterior p a mt ht
    rcases m with rfl|rfl <;> norm_num [reset] <;> omega
  have v : t = 2 ∨ t = 3 := by omega
  rcases m with rfl|rfl <;> rcases v with rfl|rfl <;> first | contradiction | norm_num [reset]

theorem resetPattern (p : valid x y) (a : pattern x y i j) :
    pattern (reset x 30 32) (reset y 35 35) i j := by
  obtain ⟨u,v⟩ := marks p a
  obtain ⟨l,h,r,w⟩ := a
  exact ⟨(resetCross x _ _ (by rw [l];decide) (by omega) (by omega)).trans l,
    (resetCross y _ _ (by rw [h];decide) (by omega) (by omega)).trans h,
    (resetCross x _ _ (by rw [r];decide) (by omega) (by omega)).trans r,
    (resetCross y _ _ (by rw [w];decide) (by omega) (by omega)).trans w⟩

end Normalize38

namespace Normalize38
open Finset Count38 Squares38 ShortLine38 Space38 Four38 Channel38
set_option maxHeartbeats 4000000
set_option maxRecDepth 6200
variable {x y : Axis} {i j s t k u : ℕ}

def low (x y : Axis) (s : ℕ) : Prop :=
  57 ≤ x s ∧ x s+s ≤ 73 ∧ 38 ≤ y s ∧ y s+s ≤ 48

instance (x y : Axis) (s : ℕ) : Decidable (low x y s) := by unfold low; infer_instance

def turn (x y : Axis) : Axis := fun s =>
  if s = 16 then 38 else if low x y s then y s+16 else y s

theorem outside (p : valid x y) (a : pattern x y i j)
    (x16 : x 16 = 57) (y16 : y 16 = 48)
    (ms : s ∈ pieces) (n : s ≠ 16) (high : ¬low x y s) :
    x s+s ≤ 57 ∨ 73 ≤ x s ∨ y s+s ≤ 38 ∨ 64 ≤ y s := by
  have h := p.2.2.2.2 _ ms 16 (by decide) n
  rw [x16,y16] at h
  by_contra! b
  have ns : s ∉ guardSet := by
    have w := corners p a
    have := right p a
    have := w.x30
    have := start27 p a
    intro g
    simp only [guardSet,mem_insert,mem_singleton] at g
    rcases g with rfl|rfl|rfl|rfl <;> omega
  have bound := bounds ms
  have loc : 38 ≤ y s ∧ 57 ≤ x s ∧ x s+s ≤ 73 := by
    by_cases v : y s ≤ 38
    · have q : s ∈ cross y 38 \ guardSet :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨ms,v,b.2.2.1⟩,ns⟩
      exact (narrow p a (by decide) (by decide) q).2.2
    have q : s ∈ cross y (y s) \ guardSet :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨ms,le_rfl,by simp only [id];omega⟩,ns⟩
    exact (narrow p a (by omega) (by omega) q).2.2
  exact high ⟨loc.2.1,loc.2.2,loc.1,by omega⟩

theorem turnInside (p : valid x y) : inside (turn x y) := by
  intro s ms
  have := p.2.1 _ ms
  unfold turn
  split_ifs with h q
  · omega
  · unfold low at q;omega
  exact this

theorem turnMass (x y : Axis) : mass y 69 ≤ mass (turn x y) 69 := by
  apply sum_le_sum
  intro s ms
  apply Nat.mul_le_mul_right
  unfold turn
  split_ifs with h q
  · omega
  · unfold low at q;omega
  exact le_rfl

theorem turnCross (x y : Axis) (y16 : y 16 = 48) (h : k < 38) :
    cross (turn x y) k = cross y k := by
  ext s
  unfold cross active
  rw [mem_filter,mem_filter]
  simp only [id]
  by_cases h16 : s = 16
  · subst s; simp only [turn,if_true,y16]; omega
  by_cases l : low x y s
  · have e : turn x y s = y s + 16 := by simp [turn,h16,l]
    rw [e]
    unfold low at l
    omega
  have e : turn x y s = y s := by simp [turn,h16,l]
  rw [e]

theorem turnCases (p : valid x y) (a : pattern x y i j)
    (x16 : x 16 = 57) (y16 : y 16 = 48) (ms : s ∈ pieces) :
    (s = 16 ∧ turn x y s = 38) ∨ (low x y s ∧ turn x y s = y s+16) ∨
    (turn x y s = y s ∧ (x s+s ≤ 57 ∨ 73 ≤ x s ∨ y s+s ≤ 38 ∨ 64 ≤ y s)) := by
  by_cases n : s = 16
  · exact .inl ⟨n,by simp [turn,n]⟩
  by_cases l : low x y s
  · exact .inr (.inl ⟨l,by simp [turn,n,l]⟩)
  exact .inr (.inr ⟨by simp [turn,n,l],outside p a x16 y16 ms n l⟩)

theorem turnValid (p : valid x y) (a : pattern x y i j)
    (x16 : x 16 = 57) (y16 : y 16 = 48) :
    valid x (turn x y) := by
  refine ⟨p.1,turnInside p,p.2.2.1,p.2.2.2.1.trans (turnMass x y),?_⟩
  intro s ms t mt n
  have w := p.2.2.2.2 _ ms _ mt n
  have cs := turnCases p a x16 y16 ms
  have ct := turnCases p a x16 y16 mt
  unfold low at cs ct
  have ux : s = 16 → x s = 57 := fun h => by rwa [h]
  have vx : t = 16 → x t = 57 := fun h => by rwa [h]
  rcases cs with ⟨h,e⟩|⟨h,e⟩|⟨h,e⟩ <;>
    rcases ct with ⟨b,d⟩|⟨b,d⟩|⟨b,d⟩ <;> omega

theorem turnPattern (p : valid x y) (a : pattern x y i j) (y16 : y 16 = 48) :
    pattern x (turn x y) i j := by
  have v := (marks p a).2
  exact ⟨a.1,(turnCross x y y16 (by decide)).trans a.2.1,a.2.2.1,
    (turnCross x y y16 (by omega)).trans a.2.2.2⟩

def pinned (x y : Axis) : Prop :=
  x 2 = 30 ∧ x 3 = 32 ∧ y 2 = 35 ∧ y 3 = 35 ∧ x 16 = 57 ∧ y 16 = 38

theorem normalize (p : valid x y) (a : pattern x y i j) :
    ∃ X Y, valid X Y ∧ pattern X Y i j ∧ pinned X Y := by
  obtain ⟨x16,u⟩ := gate p a
  have replace (z : Axis) (v : valid x z) (b : pattern x z i j)
      (q : z 16 = 38) : ∃ X Y, valid X Y ∧ pattern X Y i j ∧ pinned X Y := by
    exact ⟨_,_,resetValid v b,resetPattern v b,by simp [pinned,reset,x16,q]⟩
  rcases u with h|h
  · exact replace y p a h
  exact replace (turn x y) (turnValid p a x16 h) (turnPattern p a h) (by simp [turn])

end Normalize38

namespace Normalize38
open Finset Count38 Squares38 ShortLine38 Space38 Four38 Channel38
set_option maxHeartbeats 4000000
set_option maxRecDepth 5200
variable {x y : Axis} {i j s t k u r : ℕ}

def stock := (Icc 4 29) \ ({16,27} : Finset ℕ)

def last (r : ℕ) (y : Axis) : Prop :=
  (∀ s ∈ stock, 54 ≤ y s ∧ y s+s ≤ 138) ∧
  (∀ k ∈ Ico 54 138, (∑ s ∈ stock, job y s k) + fixed r k ≤ 138) ∧
  (∑ k ∈ Ico 54 69, (138-((∑ s ∈ stock, job y s k) + fixed r k))) ≤ 10

theorem pinnedStock (p : valid x y) (a : pattern x y i j) (w : pinned x y) :
    rest y = insert 16 stock := by
  rcases w with ⟨_,_,b,c,_,_⟩
  obtain ⟨d,md,pay,eq⟩ := remaining p a
  have l := credit p a
  have h : d = 10 := by omega
  rw [eq,h]
  have u : plate y = 36 ∨ plate y = 37 := by unfold plate;split <;> simp
  ext s
  simp only [lane,mem_filter,mem_sdiff,mem_Icc,mem_singleton,mem_insert,stock]
  omega

theorem late (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (ms : s ∈ stock) : 54 ≤ y s := by
  have ns : s ≠ 16 := fun e => (mem_sdiff.mp ms).2 (by rw [e];decide)
  have m : s ∈ rest y := by rw [pinnedStock p a w];exact mem_insert_of_mem ms
  obtain ⟨h,l⟩ := mem_filter.mp m
  have t := (mem_sdiff.mp h).1
  by_contra! d
  have ng : s ∉ guardSet := by
    simp only [stock,mem_sdiff,mem_Icc,mem_insert,mem_singleton] at ms
    simp only [guardSet,mem_insert,mem_singleton]
    omega
  have u : s ∈ cross y (y s) \ guardSet :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨t,le_rfl,by simp only [id]; have := bounds t; omega⟩,ng⟩
  obtain ⟨b,_,_,q,z⟩ := narrow p a l (by omega) u
  have h16 := w.2.2.2.2
  have := p.2.2.2.2 _ t 16 (by decide) ns
  omega

theorem splitLast (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (l : 54 ≤ k) (h : k < 138) :
    load y k = (∑ s ∈ stock, job y s k) + fixed (plate y) k := by
  have h16 := w.2.2.2.2.2
  have n : 16 ∉ stock := by decide
  have z : job y 16 k = 0 := by unfold job; split <;> omega
  rw [splitLoad p a (by omega) h,pinnedStock p a w,sum_insert n,z,zero_add]

theorem onlyTwo (p : valid x y) (a : pattern x y i j) (w : pinned x y) :
    last (plate y) y := by
  refine ⟨?_,?_,?_⟩
  · intro s ms
    have m : s ∈ rest y := by rw [pinnedStock p a w];exact mem_insert_of_mem ms
    exact ⟨late p a w ms,p.2.1 _ (mem_sdiff.mp (mem_filter.mp m).1).1⟩
  · intro k mk
    obtain ⟨l,h⟩ := mem_Ico.mp mk
    rw [←splitLast p a w l h]
    exact capacity p.1 (flip p.2.2.2.2) _
  have eq : (∑ k ∈ Ico 54 69, (138-((∑ s ∈ stock, job y s k) + fixed (plate y) k))) =
      ∑ k ∈ Ico 54 69, (138-load y k) := by
    apply sum_congr rfl
    intro k mk
    obtain ⟨l,h⟩ := mem_Ico.mp mk
    rw [splitLast p a w l (by omega)]
  have idc : Ico 54 69 = range 69 \ range 54 := by
    ext v
    simp only [mem_sdiff,mem_range,mem_Ico]
    omega
  rw [eq,idc]
  have q : (∑ k ∈ range 69 \ range 54, (138-load y k)) + paid y 54 = paid y 69 :=
    sum_sdiff (range_mono (by decide : 54 ≤ 69))
  have lower : paid y 38 ≤ paid y 54 :=
    sum_le_sum_of_subset (range_mono (by decide : 38 ≤ 54))
  have := (caps (flipValid p)).1
  have := credit p a
  omega

def openPair : Prop := ∀ r ∈ ({36,37} : Finset ℕ), ¬∃ z, last r z

theorem reduce (p : valid x y) (mx : 0 ∈ cuts x 4 138) (my : 0 ∈ cuts y 4 138)
    (u : i ∈ cuts x 4 138) (v : j ∈ cuts y 4 138)
    (m : cross x 0 ≠ cross x i) (n : cross y 0 ≠ cross y j) :
    ∃ X Y, valid X Y ∧ pinned X Y ∧ (pattern X Y i j ∨ pattern X Y j i) ∧ last (plate Y) Y := by
  rcases Window38.double p.1 p.2.1 p.2.2.2.2 p.2.2.1 p.2.2.2.1 mx my u v m n with a|a
  · obtain ⟨X,Y,h,t,w⟩ := normalize (i:=i) (j:=j) p a
    exact ⟨X,Y,h,w,.inl t,onlyTwo h t w⟩
  obtain ⟨X,Y,h,t,w⟩ := normalize (i:=j) (j:=i) (flipValid p) a
  exact ⟨X,Y,h,w,.inr t,onlyTwo h t w⟩

theorem exclude (check : openPair) (p : valid x y)
    (mx : 0 ∈ cuts x 4 138) (my : 0 ∈ cuts y 4 138)
    (u : i ∈ cuts x 4 138) (v : j ∈ cuts y 4 138)
    (m : cross x 0 ≠ cross x i) (n : cross y 0 ≠ cross y j) : False := by
  obtain ⟨_,Y,_,_,_,q⟩ := reduce p mx my u v m n
  exact check (plate Y) (by unfold plate;split <;> decide) ⟨Y,q⟩

end Normalize38

/- Further necessary conditions for the special case with two
   changing four-square walls. The earlier part of this file contains
   the normalization argument. FirstNine38.sharpen proves a classification
   for every normalized solution obtained in this case. It does not use
   Normalize38.openPair or a result of the external search. It is not a
   proof of a complete global enumeration or of nonexistence. -/

namespace FirstNine38
open Finset Count38 Squares38 ShortLine38 Space38 Four38 Channel38 Normalize38
set_option maxHeartbeats 30000000
set_option maxRecDepth 60000
variable {x y : Axis} {i j k u r n D t s : ℕ} {S : Batch} {Q : Active}

abbrev Path := List Batch

def steps (y : Axis) : ℕ → ℕ → Batch → Path
  | 0, _, _ => []
  | n+1,t,S => now y t S :: steps y n (t+1) (later y t S)

def possible : ℕ → ℕ → Batch → Active → List Path
  | 0, _, _, _ => [[]]
  | n+1,D,S,Q =>
    let c := 16-score Q 0
    (pick S c).flatMap fun B =>
      let fee := c-B.1.sum
      if fee ≤ D then
        (possible n (D-fee) B.2 (enter B.1 ++ tick Q)).map (fun p => B.1 :: p)
      else []

theorem complete {u : Axis} (lo : ∀ s ∈ S, t ≤ y s) (pos : ∀ s ∈ S, 0 < s)
    (trace : ∀ j < n, u j = score Q j + run y S (t+j))
    (cap : ∀ j < n, u j ≤ 16)
    (fee : (∑ j ∈ range n, (16-u j)) ≤ D) :
    steps y n t S ∈ possible n D S Q := by
  induction n generalizing u t D S Q with
  | zero => simp [steps,possible]
  | succ n ih =>
    let T := now y t S
    let R := later y t S
    let H := score Q 0
    let C := 16-H
    have a := trace 0 (by omega)
    rw [Nat.add_zero,today lo pos] at a
    change u 0 = H + T.sum at a
    have l := cap 0 (by omega)
    have m : T.sum ≤ C := by unfold C;omega
    have h : (T,R) ∈ pick S C := legal m
    rw [sum_range_succ'] at fee
    have e : C-T.sum = 16-u 0 := by unfold C;omega
    have allowed : C-T.sum ≤ D := by omega
    rw [possible,steps]
    apply List.mem_flatMap.mpr
    refine ⟨(T,R),h,?_⟩
    change T :: steps y n (t+1) R ∈
      if C-T.sum ≤ D then
        (possible n (D-(C-T.sum)) R (enter T ++ tick Q)).map (fun v => T::v) else []
    rw [if_pos allowed]
    apply List.mem_map.mpr
    refine ⟨steps y n (t+1) R,ih (t:=t+1) (u:=fun j => u (j+1)) ?_ ?_ ?_ ?_ ?_,rfl⟩
    · intro s r
      obtain ⟨p,q⟩ := List.mem_filter.mp r
      have := lo _ p
      have := of_decide_eq_true q
      omega
    · intro s r
      exact pos _ (List.mem_filter.mp r).1
    · intro j hj
      rw [trace _ (by omega),score_append,score_tick,tomorrow]
      unfold T R
      omega
    · exact fun j hj => cap _ (by omega)
    · omega

theorem inPath (lo : ∀ i ∈ S, t ≤ y i) :
    s ∈ (steps y n t S).flatten ↔ s ∈ S ∧ y s < t+n := by
  induction n generalizing t S with
  | zero =>
    simp only [steps,List.flatten_nil,List.not_mem_nil,false_iff,not_and]
    intro m
    have := lo s m
    omega
  | succ n ih =>
    have h : ∀ i ∈ later y t S, t+1 ≤ y i := by
      intro i m
      obtain ⟨m,v⟩ := List.mem_filter.mp m
      have := of_decide_eq_true v
      have := lo _ m
      omega
    rw [steps,List.flatten_cons,List.mem_append,ih h]
    simp only [now,later,List.mem_filter,decide_eq_true_eq]
    by_cases m : s ∈ S
    · have := lo _ m
      simp only [m,true_and]
      omega
    simp [m]

def listed : List Path := possible 9 10 big []

theorem cnt : listed.length = 38 := by decide +kernel

end FirstNine38

namespace FirstNine38
open Finset Count38 Squares38 ShortLine38 Space38 Four38 Channel38 Normalize38
set_option maxHeartbeats 21000000
set_option maxRecDepth 52000
variable {x y : Axis} {i j k r s : ℕ}

def groups : List (Finset ℕ) := [
  {15},{4,5,11},{4,6,10},{4,7,9},{5,6,10},{5,7,9},{6,7,9},
  {5,7,8,11},{6,7,8,9},{6,7,8,10},
  {4,5,6,7,8},{4,5,6,7,9},{4,5,6,7,10}]

theorem census : listed.Nodup ∧ groups.Nodup ∧ groups.length = 13 ∧
    (listed.map (fun b => b.flatten.toFinset)).toFinset = groups.toFinset := by
  decide +kernel

theorem fifteen : ∀ v ∈ listed, 15 ∈ v.flatten →
    v = [[15],[],[],[],[],[],[],[],[]] := by decide +kernel

theorem short : ∀ f ∈ groups, 15 ∉ f → 3 ≤ f.card ∧ f.card ≤ 5 ∧
    (f ∩ Icc 4 7).card ≥ 2 ∧ 1 ≤ (f ∩ Icc 8 11).card ∧ (f ∩ Icc 8 11).card ≤ 2 ∧ f ⊆ Icc 4 11 := by
  decide +kernel

theorem memBig : s ∈ big ↔ 4 ≤ s ∧ s ≤ 15 := by
  simp [Channel38.big]
  constructor
  · intro h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  · rintro ⟨l,u⟩
    omega

theorem subBig (h : s ∈ big) : s ∈ Normalize38.stock := by
  have := memBig.mp h
  simp only [Normalize38.stock,mem_sdiff,mem_Icc,mem_insert,mem_singleton]
  omega

theorem span (h : last r y) (l : 54 ≤ k) (b : k < 63) :
    (∑ s ∈ Normalize38.stock, job y s k) = run y big k := by
  have u := h.2.1 k (mem_Ico.mpr ⟨l,by omega⟩)
  have f : fixed r k = 122 := by simp only [fixed,if_pos b,if_pos (show k < 65 by omega),
    if_pos (show k < 67 by omega)]
  rw [f] at u
  have ok : big.toFinset ⊆ Normalize38.stock := fun _ m => subBig (List.mem_toFinset.mp m)
  rw [runEq (by decide : big.Nodup)]
  unfold active
  rw [sum_filter]
  change (∑ s ∈ Normalize38.stock, job y s k) = ∑ s ∈ big.toFinset, job y s k
  symm
  apply sum_subset ok
  intro s ms no
  have ns : s ∉ big := fun q => no (List.mem_toFinset.mpr q)
  have gt : 17 ≤ s := by
    have a := ms
    simp only [Normalize38.stock,mem_sdiff,mem_Icc,mem_insert,mem_singleton] at a
    rw [memBig] at ns
    omega
  have q : job y s k ≤ ∑ i ∈ Normalize38.stock, job y i k :=
    single_le_sum (f:=fun i => job y i k) (fun _ _ => Nat.zero_le _) ms
  by_cases e : y s ≤ k ∧ k < y s+s
  · rw [job,if_pos e] at q
    omega
  exact if_neg e

theorem trace (h : last r y) : steps y 9 54 big ∈ listed := by
  have lo (s) (m : s ∈ big) := (h.1 _ (subBig m)).1
  have f (k) (b : k < 9) : fixed r (54+k) = 122 := by
    unfold fixed
    split_ifs <;> omega
  apply complete (u:=fun k => run y big (54+k)) lo (fun s ms => by have := memBig.mp ms;omega)
  · intro k _
    simp [Channel38.score]
  · intro k b
    have u := h.2.1 (54+k) (mem_Ico.mpr ⟨by omega,by omega⟩)
    rw [span h (by omega) (by omega),f k b] at u
    omega
  have q : (∑ k ∈ Ico 54 63, (138-((∑ s ∈ Normalize38.stock, job y s k) + fixed r k))) ≤ 10 :=
    le_trans (sum_le_sum_of_subset (Ico_subset_Ico_right (by decide : 63 ≤ 69))) h.2.2
  have eq : Ico 54 63 = (range 9).image (fun i : ℕ => 54+i) := by decide +kernel
  rw [eq,sum_image (by
    intro i _ j _ d
    change 54+i = 54+j at d
    omega)] at q
  refine le_trans (le_of_eq ?_) q
  apply sum_congr rfl
  intro k mk
  have b := mem_range.mp mk
  rw [span h (by omega) (by omega),f k b]
  omega

def band (y : Axis) := Normalize38.stock.filter (fun s => y s < 63)

theorem bandEq (h : last r y) : band y = (steps y 9 54 big).flatten.toFinset := by
  ext s
  have lo (s) (m : s ∈ big) := (h.1 _ (subBig m)).1
  rw [band,mem_filter,List.mem_toFinset,inPath lo]
  constructor
  · rintro ⟨m,e⟩
    have ly := (h.1 s m).1
    have v := h.2.1 (y s) (mem_Ico.mpr ⟨ly,by omega⟩)
    have price : job y s (y s) ≤ ∑ i ∈ Normalize38.stock, job y i (y s) :=
      single_le_sum (f:=fun i => job y i (y s)) (fun _ _ => Nat.zero_le _) m
    simp only [Normalize38.stock,mem_sdiff,mem_Icc,mem_insert,mem_singleton] at m
    rw [job,if_pos (by omega)] at price
    unfold fixed at v
    split_ifs at v <;> exact ⟨memBig.mpr (by omega),by omega⟩
  rintro ⟨m,e⟩
  exact ⟨subBig m,e⟩

theorem inventory (h : last r y) : band y ∈ groups := by
  rw [bandEq h]
  apply List.mem_toFinset.mp
  rw [← census.2.2.2]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,trace h,rfl⟩)

end FirstNine38

namespace FirstNine38
open Finset Count38 Squares38 ShortLine38 Space38 Four38 Channel38 Normalize38
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {x y : Axis} {i j k r s : ℕ}

theorem alone (h : last r y) (m : 15 ∈ band y) :
    band y = {15} ∧ y 15 = 54 := by
  have e := bandEq h
  have v := fifteen (steps y 9 54 big) (trace h) (List.mem_toFinset.mp (e ▸ m))
  constructor
  · rw [e,v]
    decide
  rw [steps] at v
  have q := (List.cons.inj v).1
  have w : 15 ∈ now y 54 big := by rw [q];simp
  exact of_decide_eq_true (List.mem_filter.mp w).2

def space (r : ℕ) (y : Axis) (k : ℕ) :=
  138 - ((∑ s ∈ Normalize38.stock, job y s k) + fixed r k)

theorem singleGap (h : last r y) (m : 15 ∈ band y) (l : 54 ≤ k) (u : k < 63) :
    space r y k = 1 := by
  obtain ⟨set,ini⟩ := alone h m
  have zero (s) (ms : s ∈ Normalize38.stock) (ne : s ≠ 15) : job y s k = 0 := by
    have a : 63 ≤ y s := by
      by_contra! lt
      have t : s ∈ band y := mem_filter.mpr ⟨ms,lt⟩
      rw [set,mem_singleton] at t
      contradiction
    exact if_neg (by omega)
  have eq : (∑ i ∈ Normalize38.stock, job y i k) = 15 := by
    rw [sum_eq_single_of_mem 15 (by decide) zero]
    rw [job,ini,if_pos (by omega)]
  unfold space
  rw [eq]
  unfold fixed
  split_ifs <;> omega

theorem smallBill (h : last r y) (m : 15 ∈ band y) :
    ∑ k ∈ Ico 63 69, space r y k ≤ 1 := by
  have eq : ∑ k ∈ Ico 54 63, space r y k = 9 := by
    calc
      _ = ∑ _k ∈ Ico 54 63, 1 :=
        sum_congr rfl (fun k mk => singleGap h m (mem_Ico.mp mk).1 (mem_Ico.mp mk).2)
      _ = 9 := by decide +kernel
  have q : (∑ k ∈ Ico 54 69, space r y k) ≤ 10 := h.2.2
  have u : Ico 54 69 = Ico 54 63 ∪ Ico 63 69 := by decide +kernel
  rw [u,sum_union (by decide),eq] at q
  omega

theorem fullOne (h : last r y) (m : 15 ∈ band y) (l : 63 ≤ k) (u : k+1 < 69) :
    space r y k = 0 ∨ space r y (k+1) = 0 := by
  have sub : ({k,k+1} : Finset ℕ) ⊆ Ico 63 69 := by
    intro s ms
    simp only [mem_insert,mem_singleton] at ms
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have c : (∑ t ∈ ({k,k+1} : Finset ℕ), space r y t) ≤ 1 :=
    le_trans (sum_le_sum_of_subset sub) (smallBill h m)
  rw [sum_insert (by simp),sum_singleton] at c
  omega

theorem rowStrip (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (l : 63 ≤ k) (u : k < 69) (c : space (plate y) y k = 0) :
    Strip x (cross y k) := by
  have sx := flip p.2.2.2.2
  refine ⟨?_,?_,?_⟩
  · change load y k = 138
    have b := capacity p.1 sx k
    have e := splitLast p a w (show 54 ≤ k by omega) (by omega)
    unfold space at c
    omega
  · intro s ms
    have v := subset y k ms
    have := bounds v
    exact ⟨by omega,p.1 s v⟩
  exact fun _ m _ n t => separateAt sx m n t

theorem pin15 (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (m : 15 ∈ band y) : x 15 = 57 ∧ y 15 = 54 ∧ x 31 = 73 ∧ x 34 = 104 := by
  have h := onlyTwo p a w
  have y15 := (alone h m).2
  have nd : 15 ∈ cross y 54 \ guardSet :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨by decide,by omega,by simp only [id];omega⟩,by decide⟩
  obtain ⟨_,_,_,u,v⟩ := narrow p a (by decide) (by decide) nd
  have ex : ∃ k, 63 ≤ k ∧ k ≤ 64 ∧ space (plate y) y k = 0 := by
    rcases fullOne h m (show 63 ≤ 63 by decide) (by decide) with e|e
    · exact ⟨63,by decide,by decide,e⟩
    exact ⟨64,by decide,by decide,e⟩
  obtain ⟨k,l,g,f⟩ := ex
  have r := rowStrip p a w l (by omega) f
  have x27 := start27 p a
  have y27 := (corners p a).y27
  have y34 := (level p a).2.1
  have b27 : 27 ∈ cross y k :=
    mem_filter.mpr ⟨by decide,by omega,by simp only [id];omega⟩
  have b15 : 15 ∈ cross y k :=
    mem_filter.mpr ⟨by decide,by omega,by simp only [id];omega⟩
  have b34 : 34 ∈ cross y k :=
    mem_filter.mpr ⟨by decide,by omega,by simp only [id];omega⟩
  have e : x 15 = 57 := by
    by_contra n
    obtain ⟨s,ms,lo,hi⟩ := atLevel r (show 57 < 138 by decide)
    have t := r.separate s ms 27 b27 (by intro h;subst s;omega)
    have t' := r.separate s ms 15 b15 (by intro h;subst s;omega)
    have := bounds (subset y k ms)
    omega
  refine ⟨e,y15,?_⟩
  rcases right p a with ok|⟨bad,_⟩
  · exact ok
  obtain ⟨s,ms,lo,hi⟩ := atLevel r (show 72 < 138 by decide)
  have t := r.separate s ms 34 b34 (by intro h;subst s;omega)
  have t' := r.separate s ms 15 b15 (by intro h;subst s;omega)
  have := bounds (subset y k ms)
  omega

end FirstNine38

namespace FirstNine38
open Finset Count38 Squares38 ShortLine38 Space38 Four38 Channel38 Normalize38
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
variable {x y : Axis} {i j k r s : ℕ}


def tailSet := Normalize38.stock.erase 15

def batch (y : Axis) (k : ℕ) := tailSet.filter (fun s => y s = k)

def bill (y : Axis) (k : ℕ) := ∑ s ∈ batch y k, s

theorem tailStart (h : last r y) (m : 15 ∈ band y) (v : s ∈ tailSet) :
    63 ≤ y s ∧ 4 ≤ s ∧ s ≤ 29 ∧ s ≠ 15 ∧ s ≠ 16 ∧ s ≠ 27 := by
  obtain ⟨ne,u⟩ := mem_erase.mp v
  have l : 63 ≤ y s := by
    by_contra! a
    have t : s ∈ band y := mem_filter.mpr ⟨u,a⟩
    rw [(alone h m).1,mem_singleton] at t
    contradiction
  simp only [Normalize38.stock,mem_sdiff,mem_Icc,mem_insert,mem_singleton] at u
  omega

theorem ceiling (h : last r y) (k : ℕ) (l : 63 ≤ k) (u : k < 69) :
    space r y k + (∑ s ∈ Normalize38.stock, job y s k) + fixed r k = 138 := by
  have := h.2.1 k (mem_Ico.mpr ⟨by omega,by omega⟩)
  unfold space
  omega

theorem launch (h : last r y) (m : 15 ∈ band y) (l : 63 ≤ k) (u : k < 67) :
    (∑ s ∈ Normalize38.stock, job y s k) + bill y (k+1) =
      (∑ s ∈ Normalize38.stock, job y s (k+1)) +
      (if k = 66 ∧ y 4 = 63 then 4 else 0) := by
  have f : bill y (k+1) = ∑ s ∈ Normalize38.stock,
      (if y s = k+1 then s else 0) := by
    unfold bill batch tailSet
    rw [sum_filter]
    apply sum_subset (erase_subset _ _)
    intro s ms ns
    have eq : s = 15 := by simpa [ms] using ns
    rw [eq,(alone h m).2,if_neg (by omega)]
  have e : (if k = 66 ∧ y 4 = 63 then 4 else 0) =
      ∑ s ∈ Normalize38.stock, (if s=4 ∧ k=66 ∧ y s=63 then s else 0) := by
    rw [sum_eq_single_of_mem 4 (by decide) (fun s _ n => if_neg (by tauto))]
    simp
  rw [f,e,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro s ms
  by_cases eq : s = 15
  · subst s
    simp only [job,(alone h m).2]
    split_ifs <;> omega
  have a := tailStart h m (mem_erase.mpr ⟨eq,ms⟩)
  unfold job
  split_ifs <;> omega

theorem noSmallLaunch (y : Axis) (k : ℕ) (u : bill y k < 4) :
    batch y k = ∅ ∧ bill y k = 0 := by
  have e : batch y k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s ms
    have v : s ≤ bill y k := single_le_sum (f:=fun s => s) (fun _ _ => Nat.zero_le _) ms
    have a := (mem_erase.mp (mem_filter.mp ms).1).2
    have t := (mem_Icc.mp (mem_sdiff.mp a).1).1
    omega
  exact ⟨e,by simp [bill,e]⟩

theorem firstBill (h : last r y) (m : 15 ∈ band y) :
    (∑ s ∈ Normalize38.stock, job y s 63) = 15 + bill y 63 := by
  rw [←add_sum_erase _ _ (show 15 ∈ Normalize38.stock by decide)]
  have j : job y 15 63 = 15 := by simp [job,(alone h m).2]
  rw [j]
  unfold bill batch
  rw [sum_filter]
  apply congrArg (fun a : ℕ => 15 + a)
  apply sum_congr rfl
  intro s ms
  have := tailStart h m ms
  unfold job
  split_ifs <;> omega

theorem pairRows (h : last r y) (m : 15 ∈ band y) (v : r = 36 ∨ r = 37) :
    space r y 63 = 0 ∧ space r y 64 = 0 ∧ space r y 65 = 0 ∧ space r y 66 = 0 ∧
    bill y 63 = 32 ∧ batch y 64 = ∅ ∧ bill y 65 = 57-r ∧ batch y 66 = ∅ := by
  have x0 := ceiling h 63 (by decide) (by decide)
  have x1 := ceiling h 64 (by decide) (by decide)
  have x2 := ceiling h 65 (by decide) (by decide)
  have x3 := ceiling h 66 (by decide) (by decide)
  have u0 := launch h m (k:=63) (by decide) (by decide)
  have u1 := launch h m (k:=64) (by decide) (by decide)
  have u2 := launch h m (k:=65) (by decide) (by decide)
  have t := firstBill h m
  have g := smallBill h m
  have e : Ico 63 69 = ({63,64,65,66,67,68}: Finset ℕ) := by decide
  rw [e] at g
  repeat rw [sum_insert (by decide)] at g
  rw [sum_singleton] at g
  simp only [fixed, show 65 < 65+r by omega, show 66 < 65+r by omega] at x0 x1 x2 x3
  norm_num at x0 x1 x2 x3 u0 u1 u2
  obtain ⟨n1,b1⟩ := noSmallLaunch y 64 (by omega)
  obtain ⟨n2,b2⟩ := noSmallLaunch y 66 (by omega)
  exact ⟨by omega,by omega,by omega,by omega,by omega,n1,by omega,n2⟩

end FirstNine38

namespace FirstNine38
open Finset Count38 Squares38 ShortLine38 Space38 Four38 Channel38 Normalize38
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {x y : Axis} {i j k r s : ℕ}

theorem arrive (h : last r y) (m : 15 ∈ band y) (v : r = 36 ∨ r = 37) :
    (∑ s ∈ Normalize38.stock, job y s 67) + bill y 68 =
    (∑ s ∈ Normalize38.stock, job y s 68) + (if y 5 = 63 then 5 else 0) := by
  have f : bill y 68 = ∑ s ∈ Normalize38.stock, (if y s = 68 then s else 0) := by
    unfold bill batch tailSet
    rw [sum_filter]
    apply sum_subset (erase_subset _ _)
    intro s ms ns
    have eq : s = 15 := by simpa [ms] using ns
    rw [eq,(alone h m).2,if_neg (by decide)]
  have e : (if y 5 = 63 then 5 else 0) =
      ∑ s ∈ Normalize38.stock, (if s=5 ∧ y s=63 then s else 0) := by
    rw [sum_eq_single_of_mem 5 (by decide) (fun s _ n => if_neg (by tauto))]
    simp
  have empty := (pairRows h m v).2.2.2.2.2.1
  rw [f,e,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro s ms
  by_cases eq : s = 15
  · subst s
    simp only [job,(alone h m).2]
    split_ifs <;> omega
  have a := tailStart h m (mem_erase.mpr ⟨eq,ms⟩)
  have b : y s ≠ 64 := by
    intro d
    have u : s ∈ batch y 64 := mem_filter.mpr ⟨mem_erase.mpr ⟨eq,ms⟩,d⟩
    rw [empty] at u
    simp at u
  unfold job
  split_ifs <;> omega

theorem tiny (h : last r y) (m : 15 ∈ band y) (u : bill y k ≤ 6) :
    (batch y k = ∅ ∧ bill y k = 0) ∨
    (4 ≤ bill y k ∧ batch y k = {bill y k} ∧ y (bill y k) = k) := by
  by_cases p : bill y k < 4
  · exact .inl (noSmallLaunch y k p)
  have ne : (batch y k).Nonempty := by
    by_contra! e
    simp [bill,e] at p
  obtain ⟨a,ma⟩ := ne
  have ha := (tailStart h m (mem_filter.mp ma).1).2.1
  have eq : batch y k = {a} := by
    ext b
    rw [mem_singleton]
    constructor
    · intro mb
      by_contra n
      have hb := (tailStart h m (mem_filter.mp mb).1).2.1
      have sub : ({b,a}:Finset ℕ) ⊆ batch y k := by
        intro t mt
        simp only [mem_insert,mem_singleton] at mt
        rcases mt with rfl|rfl <;> assumption
      have q : (∑ t ∈ ({b,a}:Finset ℕ), t) ≤ bill y k := sum_le_sum_of_subset sub
      rw [sum_insert (by simpa using n),sum_singleton] at q
      omega
    rintro rfl
    exact ma
  have val : bill y k = a := by simp [bill,eq]
  exact .inr ⟨by omega,by rw [val];exact eq,by rw [val];exact (mem_filter.mp ma).2⟩

theorem finalBills (h : last r y) (m : 15 ∈ band y) (v : r = 36 ∨ r = 37) :
    bill y 67 + space r y 67 = 34 + (if y 4 = 63 then 4 else 0) ∧
    bill y 68 + space r y 68 = space r y 67 + (if y 5 = 63 then 5 else 0) ∧
    space r y 67 + space r y 68 ≤ 1 := by
  have x0 := ceiling h 66 (by decide) (by decide)
  have x1 := ceiling h 67 (by decide) (by decide)
  have x2 := ceiling h 68 (by decide) (by decide)
  have u0 := launch h m (k:=66) (by decide) (by decide)
  have u1 := arrive h m v
  have t := (pairRows h m v).2.2.2.1
  have g := smallBill h m
  have e : Ico 63 69 = ({63,64,65,66,67,68}: Finset ℕ) := by decide
  rw [e] at g
  repeat rw [sum_insert (by decide)] at g
  rw [sum_singleton] at g
  simp only [fixed, show 66 < 65+r by omega, show 67 < 65+r by omega,
    show 68 < 65+r by omega] at x0 x1 x2
  norm_num at x0 x1 x2 u0
  exact ⟨by omega,by omega,by omega⟩

theorem eitherFive (h : last r y) (m : 15 ∈ band y) (v : r = 36 ∨ r = 37) :
    (y 5 ≠ 63 ∧ space r y 67 = 0 ∧ space r y 68 = 0 ∧ batch y 68 = ∅) ∨
    (y 5 = 63 ∧ space r y 67 = 0 ∧ space r y 68 = 1 ∧ batch y 68 = {4} ∧ y 4 = 68) ∨
    (y 5 = 63 ∧ space r y 67 = 1 ∧ space r y 68 = 0 ∧ batch y 68 = {6} ∧ y 6 = 68) := by
  obtain ⟨_,b,g⟩ := finalBills h m v
  split_ifs at b with h5
  · rcases tiny h m (k:=68) (by omega) with ⟨_,w⟩|⟨w,eq,t⟩
    · omega
    have n : bill y 68 ≠ 5 := by intro q;rw [q] at t;omega
    by_cases a : bill y 68 = 4
    · rw [a] at eq t
      exact .inr (.inl ⟨h5,by omega,by omega,eq,t⟩)
    have c : bill y 68 = 6 := by omega
    rw [c] at eq t
    exact .inr (.inr ⟨h5,by omega,by omega,eq,t⟩)
  obtain ⟨z,u⟩ := noSmallLaunch y 68 (by omega)
  exact .inl ⟨h5,by omega,by omega,z⟩

end FirstNine38

namespace FirstNine38
open Finset Count38 Squares38 ShortLine38 Space38 Four38 Channel38 Normalize38
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {x y : Axis} {i j k r s : ℕ}

variable {b t : ℕ}

theorem plateChoice (y : Axis) : plate y = 36 ∨ plate y = 37 := by
  unfold plate; split <;> decide

theorem placed (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (m : 15 ∈ band y) (c : s ∈ batch y 63) :
    72 ≤ x s ∧ x s + s ≤ 104 := by
  obtain ⟨f,e⟩ := mem_filter.mp c
  obtain ⟨_,l,u,n,_,n27⟩ := tailStart (onlyTwo p a w) m f
  obtain ⟨b15,d15,_,b34⟩ := pin15 p a w m
  have z := corners p a
  have h27 := start27 p a
  have h34 := (level p a).2.1
  have f30 := z.x30
  have d30 := z.y30
  have d27 := z.y27
  have sep0 := p.2.2.2.2 s (show s ∈ pieces from mem_Icc.mpr ⟨by omega,by omega⟩)
  have t0 := sep0 30 (by decide) (by omega)
  have t1 := sep0 27 (by decide) n27
  have t2 := sep0 15 (by decide) n
  have t3 := sep0 34 (by decide) (by omega)
  have bs := p.1 s (mem_Icc.mpr ⟨by omega,by omega⟩)
  omega

theorem member63 (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (m : 15 ∈ band y) (l : 72 ≤ b) (u : b < 104) :
    ∃ s ∈ batch y 63, x s ≤ b ∧ b < x s+s := by
  have h := onlyTwo p a w
  have st := rowStrip p a w (k:=63) (by decide) (by decide) (pairRows h m (plateChoice y)).1
  obtain ⟨s,ms,q,t⟩ := atLevel st (show b < 138 by omega)
  refine ⟨s,?_,q,t⟩
  have c := subset y 63 ms
  have g := bounds c
  have g1 := (mem_filter.mp ms).2.1
  have g2 : 63 < y s+s := (mem_filter.mp ms).2.2
  have z := corners p a
  obtain ⟨h15,_,h31,h34⟩ := pin15 p a w m
  have h27 := start27 p a
  obtain ⟨h2,h3,_,_,h16l,h16⟩ := w
  have d31 := (level p a).1
  have e1 : s ≠ 2 ∧ s ≠ 3 ∧ s ≠ 15 ∧ s ≠ 16 ∧ s ≠ 27 := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro r <;> subst s <;> omega
  have e2 : s < 30 := by
    by_contra! ge
    have alt : s=30 ∨ s=31 ∨ s=32 ∨ s=33 ∨ s=34 ∨ s=35 ∨ s=36 ∨ s=37 ∨ s=38 := by omega
    have q0 := z.x30
    have q1 := z.y32
    have q2 := z.y33
    have q3 := z.x35
    have q4 := z.x36
    have q5 := z.x37
    have q6 := z.y38
    rcases alt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have v : s ∈ tailSet := by
    simp only [tailSet,mem_erase,Normalize38.stock,mem_sdiff,mem_Icc,mem_insert,mem_singleton]
    omega
  have := (tailStart h m v).1
  exact mem_filter.mpr ⟨v,by omega⟩

theorem near67 (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (m : 15 ∈ band y) : (missing y x 67).card ≤ 1 := by
  have q := members (flipValid p) 67
  have eq := splitLast p a w (k:=67) (by decide) (by decide)
  have g := (finalBills (onlyTwo p a w) m (plateChoice y)).2.2
  unfold space at g
  omega

theorem hit67 (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (m : 15 ∈ band y) (h : b+1 < 138) :
    ∃ s ∈ cross y 67, x s ≤ b+1 ∧ b < x s+s := by
  by_contra! bad
  have e (k : ℕ) (l : b ≤ k) (u : k ≤ b+1) : k ∈ missing y x 67 := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega),card_eq_zero.mpr ?_⟩
    apply eq_empty_of_forall_notMem
    intro s ms
    obtain ⟨v,j1,j2⟩ := mem_filter.mp ms
    change k < x s+s at j2
    have := bad s v (by omega)
    omega
  have r := card_le_one.mp (near67 p a w m)
    b (e b le_rfl (by omega)) (b+1) (e (b+1) (by omega) le_rfl)
  omega

theorem holds (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (m : 15 ∈ band y) (l : 72 ≤ b) (u : b < 104)
    (off : x 4 + 4 ≤ b ∨ b < x 4 ∨ y 4 ≠ 63) :
    ∃ s ∈ cross y 67, x s ≤ b ∧ b < x s+s ∧ y s = 63 := by
  obtain ⟨s,ms,q,v⟩ := member63 p a w m l u
  obtain ⟨e,f⟩ := mem_filter.mp ms
  obtain ⟨_,sl,su,_⟩ := tailStart (onlyTwo p a w) m e
  have n : s ≠ 4 := by rintro rfl;omega
  exact ⟨s,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,
    by change 67 < y s+s;omega⟩,q,v,f⟩

theorem pin4 (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (m : 15 ∈ band y) (e : y 4 = 63) : x 4 = 100 := by
  obtain ⟨l,u⟩ := placed p a w m (s:=4) (mem_filter.mpr ⟨by decide,e⟩)
  by_contra ne
  obtain ⟨s,ms,q,v⟩ := hit67 p a w m (b:=x 4) (by omega)
  have high := (mem_filter.mp ms).2.1
  have top : 67 < y s+s := (mem_filter.mp ms).2.2
  have n4 : s ≠ 4 := by rintro rfl;omega
  have r := p.2.2.2.2 s (subset y 67 ms) 4 (by decide) n4
  have ini : y s = 67 := by omega
  have sl := (bounds (subset y 67 ms)).1
  have n2 : s ≠ 2 := by rintro rfl;have := w.2.2.1;omega
  have n3 : s ≠ 3 := by rintro rfl;have := w.2.2.2.1;omega
  have rightEdge : x s+s ≤ x 4+4 := by
    obtain ⟨t,mt,d,g,h⟩ := holds p a w m (b:=x 4+4) (by omega) (by omega) (.inl le_rfl)
    have := separateAt (flip p.2.2.2.2) ms mt (by rintro rfl;omega)
    omega
  have leftEdge : x 4 ≤ x s := by
    by_cases b : x 4 = 72
    · obtain ⟨u15,h15,_⟩ := pin15 p a w m
      have := p.2.2.2.2 s (subset y 67 ms) 15 (by decide) (by rintro rfl;omega)
      omega
    obtain ⟨t,mt,d,g,h⟩ := holds p a w m (b:=x 4-1) (by omega) (by omega) (.inr (.inl (by omega)))
    have := separateAt (flip p.2.2.2.2) ms mt (by rintro rfl;omega)
    omega
  omega

end FirstNine38

namespace FirstNine38
open Finset Count38 Squares38 ShortLine38 Space38 Four38 Channel38 Normalize38
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {x y : Axis} {i j k r s : ℕ}

variable {t b : ℕ}

theorem soleEnd (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (m : 15 ∈ band y) (ms : s ∈ cross y 67) (e : y s+s = 68) : s = 5 := by
  have h := onlyTwo p a w
  have z := corners p a
  have g := bounds (subset y 67 ms)
  obtain ⟨_,_,h2,h3,_,h16⟩ := w
  have d15 := (alone h m).2
  have q27 := z.y27
  have b : 4 ≤ s ∧ s ≠ 15 ∧ s ≠ 16 ∧ s ≠ 27 := by
    have n2 : s ≠ 2 := by rintro rfl;omega
    have n3 : s ≠ 3 := by rintro rfl;omega
    have n15 : s ≠ 15 := by rintro rfl;omega
    have n16 : s ≠ 16 := by rintro rfl;omega
    have n27 : s ≠ 27 := by rintro rfl;omega
    omega
  have e2 : s < 30 := by
    by_contra! ge
    have alt : s=30 ∨ s=31 ∨ s=32 ∨ s=33 ∨ s=34 ∨ s=35 ∨ s=36 ∨ s=37 ∨ s=38 := by omega
    obtain ⟨d31,d34,_⟩ := level p a
    have q0 := z.y30
    have q1 := z.y32
    have q2 := z.y33
    have q3 := z.y35
    have q4 := z.tall
    have q6 := z.y38
    rcases alt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have v : s ∈ tailSet := by
    simp only [tailSet,mem_erase,Normalize38.stock,mem_sdiff,mem_Icc,mem_insert,mem_singleton]
    omega
  have l := (tailStart h m v).1
  have d : y s ≠ 64 := by
    intro e0
    have k : s ∈ batch y 64 := mem_filter.mpr ⟨v,e0⟩
    rw [(pairRows h m (plateChoice y)).2.2.2.2.2.1] at k
    simp at k
  omega

theorem replacing (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (m : 15 ∈ band y) (mt : t ∈ pieces) (e : y t = 68) (ms : s ∈ cross y 67)
    (l : x t < x s+s) (u : x s < x t+t) : s = 5 := by
  have v := (mem_filter.mp ms).2.1
  have z : 67 < y s+s := (mem_filter.mp ms).2.2
  have n : s ≠ t := by rintro rfl;omega
  have := p.2.2.2.2 _ (subset y 67 ms) _ mt n
  exact soleEnd p a w m ms (by omega)

theorem fourAfter (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (m : 15 ∈ band y) (e : y 4 = 68) : y 5 = 63 ∧ x 5 ≤ x 4 ∧ x 4 ≤ x 5+1 := by
  have h := onlyTwo p a w
  have w4 : 4 ∈ batch y 68 := mem_filter.mpr ⟨by decide,e⟩
  have f : y 5 = 63 ∧ space (plate y) y 67 = 0 := by
    rcases eitherFive h m (plateChoice y) with j0|j1|j2
    · rw [j0.2.2.2] at w4
      simp at w4
    · exact ⟨j1.1,j1.2.1⟩
    rw [j2.2.2.2.1] at w4
    simp at w4
  have z := rowStrip p a w (by decide) (by decide) f.2
  have b4 := p.1 4 (by decide)
  obtain ⟨s,ms,q,v⟩ := atLevel z (show x 4 < 138 by omega)
  obtain ⟨u,mu,g,d⟩ := atLevel z (show x 4+3 < 138 by omega)
  have b0 := replacing p a w m (t:=4) (by decide) e ms v (by omega)
  have b1 := replacing p a w m (t:=4) (by decide) e mu (by omega) (by omega)
  subst s; subst u
  exact ⟨f.1,q,by omega⟩

def cut (y : Axis) := if y 4 = 63 then 100 else 104

theorem sixAfter (p : valid x y) (a : pattern x y i j) (w : pinned x y)
    (m : 15 ∈ band y) (e : y 6 = 68) :
    y 5 = 63 ∧ x 6 = x 5 ∧ x 5 + 5 = cut y := by
  have h := onlyTwo p a w
  have b6 := p.1 6 (by decide)
  obtain ⟨s,ms,q,v⟩ := hit67 p a w m (b:=x 6) (by omega)
  obtain ⟨u,mu,g,d⟩ := hit67 p a w m (b:=x 6+4) (by omega)
  have b0 := replacing p a w m (t:=6) (by decide) e ms v (by omega)
  have b1 := replacing p a w m (t:=6) (by decide) e mu (by omega) (by omega)
  subst s; subst u
  have f : y 5 = 63 := by
    have v6 : 6 ∈ batch y 68 := mem_filter.mpr ⟨by decide,e⟩
    rcases eitherFive h m (plateChoice y) with j0|j1|j2
    · rw [j0.2.2.2] at v6
      simp at v6
    · exact j1.1
    exact j2.1
  obtain ⟨lo,hi⟩ := placed p a w m (s:=5) (mem_filter.mpr ⟨by decide,f⟩)
  have h4 := pin4 p a w m
  have hi5 : x 5 + 5 ≤ cut y := by
    unfold cut
    split_ifs with c4
    · have hx := h4 c4
      have := p.2.2.2.2 4 (by decide) 5 (by decide) (by decide)
      omega
    omega
  have lo6 : 72 ≤ x 6 := by
    obtain ⟨u15,h15,_⟩ := pin15 p a w m
    have := p.2.2.2.2 6 (by decide) 15 (by decide) (by decide)
    omega
  have far (b : ℕ) (l : x 6 ≤ b) (r : b < x 6+6) (z : b < cut y) :
      x 5 ≤ b ∧ b < x 5+5 := by
    have co : cut y ≤ 104 := by unfold cut;split <;> decide
    have off : x 4+4 ≤ b ∨ b < x 4 ∨ y 4 ≠ 63 := by
      by_cases n : y 4 = 63
      · rw [cut,if_pos n] at z
        have := h4 n
        omega
      tauto
    obtain ⟨s,ms,q,v,_⟩ := holds p a w m (b:=b) (by omega) (by omega) off
    have h5 := replacing p a w m (t:=6) (by decide) e ms (by omega) (by omega)
    subst s
    exact ⟨q,v⟩
  have left := far (x 6) le_rfl (by omega) (by omega)
  have eq : cut y = x 5 + 5 := by
    by_contra ne
    have := far (x 6+5) (by omega) (by omega) (by omega)
    omega
  exact ⟨f,by omega,eq.symm⟩

end FirstNine38

namespace FirstNine38
open Finset Count38 Squares38 ShortLine38 Space38 Four38 Channel38 Normalize38
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {x y : Axis} {i j k r s : ℕ}

def wideCase (x y : Axis) : Prop :=
  band y = {15} ∧ x 15 = 57 ∧ y 15 = 54 ∧ x 31 = 73 ∧ x 34 = 104 ∧
  (y 4 = 63 → x 4 = 100) ∧
  bill y 63 = 32 ∧ batch y 64 = ∅ ∧ bill y 65 = 57-plate y ∧ batch y 66 = ∅ ∧
  bill y 67 + space (plate y) y 67 = 34 + (if y 4 = 63 then 4 else 0) ∧
  ((y 5 ≠ 63 ∧ space (plate y) y 67 = 0 ∧ space (plate y) y 68 = 0 ∧ batch y 68 = ∅) ∨
   (y 5 = 63 ∧ space (plate y) y 67 = 0 ∧ space (plate y) y 68 = 1 ∧ batch y 68 = {4} ∧
     y 4 = 68 ∧ x 5 ≤ x 4 ∧ x 4 ≤ x 5+1) ∨
   (y 5 = 63 ∧ space (plate y) y 67 = 1 ∧ space (plate y) y 68 = 0 ∧ batch y 68 = {6} ∧
     y 6 = 68 ∧ x 6 = x 5 ∧ x 5 + 5 = cut y))

def smallCase (y : Axis) : Prop :=
  3 ≤ (band y).card ∧ (band y).card ≤ 5 ∧ 2 ≤ (band y ∩ Icc 4 7).card ∧
  1 ≤ (band y ∩ Icc 8 11).card ∧ (band y ∩ Icc 8 11).card ≤ 2 ∧ band y ⊆ Icc 4 11

theorem classify (p : valid x y) (a : pattern x y i j) (w : pinned x y) :
    wideCase x y ∨ smallCase y := by
  have h := onlyTwo p a w
  by_cases m : 15 ∈ band y
  · obtain ⟨c,d,e,f⟩ := pin15 p a w m
    have r := plateChoice y
    obtain ⟨_,_,_,_,b0,b1,b2,b3⟩ := pairRows h m r
    refine .inl ⟨(alone h m).1,c,d,e,f,pin4 p a w m,b0,b1,b2,b3,(finalBills h m r).1,?_⟩
    rcases eitherFive h m r with v|⟨t,u,v,b,q⟩|⟨t,u,v,b,q⟩
    · exact .inl v
    · exact .inr (.inl ⟨t,u,v,b,q,(fourAfter p a w m q).2⟩)
    exact .inr (.inr ⟨t,u,v,b,q,(sixAfter p a w m q).2⟩)
  exact .inr (short _ (inventory h) m)

theorem sharpen (p : valid x y) (mx : 0 ∈ cuts x 4 138) (my : 0 ∈ cuts y 4 138)
    (u : i ∈ cuts x 4 138) (v : j ∈ cuts y 4 138)
    (m : cross x 0 ≠ cross x i) (n : cross y 0 ≠ cross y j) :
    ∃ X Y, valid X Y ∧ pinned X Y ∧ (pattern X Y i j ∨ pattern X Y j i) ∧
      last (plate Y) Y ∧ steps Y 9 54 big ∈ listed ∧ band Y ∈ groups ∧
      (wideCase X Y ∨ smallCase Y) := by
  obtain ⟨X,Y,h,w,a,k⟩ := Normalize38.reduce p mx my u v m n
  refine ⟨X,Y,h,w,a,k,trace k,inventory k,?_⟩
  exact a.elim (fun z => classify h z w) (fun z => classify h z w)

end FirstNine38

#print axioms Window38.double
#print axioms Channel38.both
#print axioms Normalize38.normalize
#print axioms Normalize38.onlyTwo
#print axioms Normalize38.reduce
#print axioms FirstNine38.complete
#print axioms FirstNine38.inPath
#print axioms FirstNine38.cnt
#print axioms FirstNine38.census
#print axioms FirstNine38.fifteen
#print axioms FirstNine38.short
#print axioms FirstNine38.memBig
#print axioms FirstNine38.subBig
#print axioms FirstNine38.span
#print axioms FirstNine38.trace
#print axioms FirstNine38.bandEq
#print axioms FirstNine38.inventory
#print axioms FirstNine38.alone
#print axioms FirstNine38.singleGap
#print axioms FirstNine38.smallBill
#print axioms FirstNine38.fullOne
#print axioms FirstNine38.rowStrip
#print axioms FirstNine38.pin15
#print axioms FirstNine38.tailStart
#print axioms FirstNine38.ceiling
#print axioms FirstNine38.launch
#print axioms FirstNine38.noSmallLaunch
#print axioms FirstNine38.firstBill
#print axioms FirstNine38.pairRows
#print axioms FirstNine38.arrive
#print axioms FirstNine38.tiny
#print axioms FirstNine38.finalBills
#print axioms FirstNine38.eitherFive
#print axioms FirstNine38.plateChoice
#print axioms FirstNine38.placed
#print axioms FirstNine38.member63
#print axioms FirstNine38.near67
#print axioms FirstNine38.hit67
#print axioms FirstNine38.holds
#print axioms FirstNine38.pin4
#print axioms FirstNine38.soleEnd
#print axioms FirstNine38.replacing
#print axioms FirstNine38.fourAfter
#print axioms FirstNine38.sixAfter
#print axioms FirstNine38.classify
#print axioms FirstNine38.sharpen
