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

/- MSE 2049089. Five minimal prefixes.
   Under the axis-parallel real-coordinate hypothesis in a square of
   side 138, a sixth minimal prefix must exist. No global enumeration
   is assumed by Head38.lower or the five minimality certificates.
   The bound on the number of minimal prefixes in Head38.negative
   and Head38.exactSize is a hypothesis. The program proving global
   coverage is external to this file. -/


/- Independent certificate for 139. The exact-minimum statement has
   the explicit premise that 138 is impossible. -/
namespace Size139
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def X (i : Fin 38) : ℕ :=
  ([67,64,119,56,85,90,88,56,79,109,45,107,96,45,107,64,122,45,60,119,
    24,23,0,0,86,0,80,111,56,26,32,0,0,33,68,103,102,64] : List ℕ)[i.val]?.getD 0
def Y (i : Fin 38) : ℕ :=
  ([0,89,88,91,109,107,100,83,100,101,84,89,101,95,73,73,73,65,91,91,
    88,65,65,89,114,113,73,111,110,109,34,33,0,0,0,0,36,35] : List ℕ)[i.val]?.getD 0

def packs (W : ℝ) : Prop :=
  ∃ x y : Fin 38 → ℝ,
    (∀ i, 0 ≤ x i ∧ x i + ((i.val:ℝ)+1) ≤ W ∧ 0 ≤ y i ∧ y i + ((i.val:ℝ)+1) ≤ W) ∧
    (∀ i j, i ≠ j → x i + ((i.val:ℝ)+1) ≤ x j ∨ x j + ((j.val:ℝ)+1) ≤ x i ∨
      y i + ((i.val:ℝ)+1) ≤ y j ∨ y j + ((j.val:ℝ)+1) ≤ y i)

theorem box : ∀ i, X i + (i.val+1) ≤ 139 ∧ Y i + (i.val+1) ≤ 139 := by decide +kernel
theorem disjoint : ∀ i j, i ≠ j →
    X i + (i.val+1) ≤ X j ∨ X j + (j.val+1) ≤ X i ∨
    Y i + (i.val+1) ≤ Y j ∨ Y j + (j.val+1) ≤ Y i := by decide +kernel

theorem upper {W : ℝ} (b : 139 ≤ W) : packs W := by
  refine ⟨fun i => X i,fun i => Y i,fun i => ?_,fun i j ne => ?_⟩
  all_goals dsimp only
  · refine ⟨Nat.cast_nonneg _,le_trans ?_ b,Nat.cast_nonneg _,le_trans ?_ b⟩
    · exact_mod_cast (box i).1
    · exact_mod_cast (box i).2
  · exact_mod_cast disjoint i j ne

theorem solution : packs 139 := upper le_rfl

noncomputable def snap (x : ℝ) : ℝ := (⌊x⌋ : ℝ)

theorem inside {x : ℝ} {s : ℕ} (h : 0 ≤ x) (u : x + ((s:ℝ)+1) < 139) :
    0 ≤ snap x ∧ snap x + ((s:ℝ)+1) ≤ 138 := by
  have r : x + ((↑s+1 : ℤ):ℝ) < (↑(139:ℤ):ℝ) := by push_cast; exact u
  have p := Int.floor_lt.mpr r
  rw [Int.floor_add_intCast] at p
  have q : ⌊x⌋ + ((s:ℤ)+1) ≤ 138 := by omega
  unfold snap
  constructor
  · exact_mod_cast (Int.floor_nonneg.mpr h)
  · exact_mod_cast q

theorem preserve {x y : ℝ} {s : ℕ} (h : x + ((s:ℝ)+1) ≤ y) :
    snap x + ((s:ℝ)+1) ≤ snap y := by
  have r : x + ((↑s+1 : ℤ):ℝ) ≤ y := by push_cast; exact h
  have p := Int.floor_mono r
  rw [Int.floor_add_intCast] at p
  unfold snap
  exact_mod_cast p

theorem smaller {W : ℝ} (b : W < 139) (h : packs W) : packs 138 := by
  obtain ⟨x,y,fit,sep⟩ := h
  refine ⟨fun i => snap (x i),fun i => snap (y i),fun i => ?_,fun i j d => ?_⟩
  · obtain ⟨lx,hx,ly,hy⟩ := fit i
    obtain ⟨l,u⟩ := inside lx (hx.trans_lt b)
    exact ⟨l,u,inside ly (hy.trans_lt b)⟩
  · exact (sep i j d).imp preserve (Or.imp preserve (Or.imp preserve preserve))

theorem exactSize (no : ¬ packs 138) (W : ℝ) : packs W ↔ 139 ≤ W :=
  ⟨fun hp => le_of_not_gt fun h => no (smaller h hp),upper⟩

end Size139

/- Terminal certificate for the 138 by 138 instance of MSE 2049089.
   Assume an integral placement of the squares 2..38, with at most 13
   holes in the left half. The ten vectors supplied below cannot be
   componentwise lower bounds for its horizontal starts. The hypothesis
   that every hypothetical packing produces one of these vectors belongs
   to the separate enumeration and is not asserted in this file. -/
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

abbrev Board := List (List ℕ)
def exact (C : Board) (Y : ℕ → ℕ) : Prop := ∀ A ∈ C, Strip Y A.toFinset
def valid (C : Board) (Y D : ℕ → ℕ) : Prop :=
  ∀ A ∈ C, ∀ s ∈ A, (D s).testBit (Y s) = true

theorem reflect {C : Board} (h : exact C Y) : ∃ Z, exact C Z ∧ Z 18 ≤ 60 := by
  by_cases small : Y 18 ≤ 60
  · exact ⟨Y,h,small⟩
  · refine ⟨fun i => 138 - (Y i + i),fun A m => Squares38.reverse (h A m),?_⟩
    dsimp
    omega

def initial (s : ℕ) := 2 ^ (if s = 18 then 61 else 139 - s) - 1

theorem init {C : Board} (h : exact C Y) (small : Y 18 ≤ 60) :
    valid C Y initial := by
  intro A m i mi
  have bound := (h A m).inside i (List.mem_toFinset.mpr mi)
  rw [initial,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  split
  · subst i;omega
  · omega

def gather (f : ℕ → ℕ) (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | t::l => if t = s then gather f s l else f t ||| gather f s l

theorem contains {l : List ℕ} {f : ℕ → ℕ} {k : ℕ} (m : t ∈ l)
    (e : t ≠ s) (bit : (f t).testBit k = true) : (gather f s l).testBit k = true := by
  induction l with
  | nil => simp at m
  | cons j l ih =>
    rw [gather]
    rcases List.mem_cons.mp m with eq | more
    · subst j
      simp [e,Nat.testBit_or,bit]
    · have ok := ih more
      split
      · exact ok
      · simp [Nat.testBit_or,ok]

def floorMask (D : ℕ → ℕ) (l : List ℕ) (s : ℕ) :=
  (2:ℕ)^0 ||| gather (fun t => D t <<< t) s l

def roofMask (D : ℕ → ℕ) (l : List ℕ) (s : ℕ) :=
  ((2:ℕ)^138 ||| gather D s l) >>> s

variable {C : Board} {D : ℕ → ℕ} {l : List ℕ}

theorem contact (h : exact C Y) (d : valid C Y D) (m : l ∈ C) (i : s ∈ l) :
    (floorMask D l s).testBit (Y s) = true ∧ (roofMask D l s).testBit (Y s) = true := by
  have st := h l m
  have it := List.mem_toFinset.mpr i
  constructor
  · rw [floorMask,Nat.testBit_or,Bool.or_eq_true]
    rcases support st it with zero | ⟨j,jm,e,eq⟩
    · left;rw [Nat.testBit_two_pow,decide_eq_true_eq,zero]
    · right
      have mem := List.mem_toFinset.mp jm
      apply contains mem e
      rw [Nat.testBit_shiftLeft,show Y s - j = Y j by omega]
      simp [show Y s ≥ j by omega,d l m j mem]
  · rw [roofMask,Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true]
    rcases ceiling st it with top | ⟨j,jm,e,eq⟩
    · left;rw [Nat.testBit_two_pow,decide_eq_true_eq]; omega
    · right
      have mem := List.mem_toFinset.mp jm
      apply contains mem e
      rw [show s + Y s = Y j by omega]
      exact d l m j mem

/- A singleton window for tile 18 need only be used when it is exactly
   at height 36. Other singleton windows can safely be ignored. -/
def fence (D : ℕ → ℕ) (l : List ℕ) (s x : ℕ) :=
  if s ≠ 18 ∧ 18 ∈ l ∧ D 18 = 2^36 then
    x &&& ((2^(37-s)-1) ||| ((2^85-1) <<< 54))
  else x

theorem unobstructed (h : exact C Y) (d : valid C Y D) (m : l ∈ C) (i : s ∈ l)
    {x : ℕ} (hx : x.testBit (Y s) = true) : (fence D l s x).testBit (Y s) = true := by
  unfold fence
  split
  · rename_i cond
    obtain ⟨ne,mem,eq⟩ := cond
    have fixed := d l m 18 mem
    rw [eq,Nat.testBit_two_pow,decide_eq_true_eq] at fixed
    have st := h l m
    have it := List.mem_toFinset.mpr i
    have top := st.inside s it
    have dis := st.separate s it 18 (List.mem_toFinset.mpr mem) ne
    rw [Nat.testBit_and,hx,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
    simp only [Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega
  · exact hx

def cut (D : ℕ → ℕ) (l : List ℕ) (s : ℕ) :=
  fence D l s (D s &&& floorMask D l s &&& roofMask D l s)

theorem retains (h : exact C Y) (d : valid C Y D) (m : l ∈ C) (i : s ∈ l) :
    (cut D l s).testBit (Y s) = true := by
  obtain ⟨u,v⟩ := contact h d m i
  apply unobstructed h d m i
  simp [Nat.testBit_and,u,v,d l m s i]

/- Each instruction gives a column index, a side length and the claimed
   new mask. The run recomputes every mask. A zero mask ends the proof. -/
abbrev Step := ℕ × ℕ × ℕ

def overwrite (D : ℕ → ℕ) (s w : ℕ) (t : ℕ) := if t = s then w else D t

def run (C : Board) (D : ℕ → ℕ) : List Step → Bool
  | [] => false
  | (k,s,w)::rest =>
    let a := C[k]?.getD []
    decide (s ∈ a) && decide (w = cut D a s) &&
      (decide (w = 0) || run C (overwrite D s w) rest)

theorem readColumn {k : ℕ} (i : s ∈ C[k]?.getD []) : C[k]?.getD [] ∈ C := by
  cases eq : C[k]? with
  | none => simp [eq] at i
  | some a =>
    obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp eq
    exact List.getElem_mem b

theorem sound (h : exact C Y) (d : valid C Y D) (p : List Step) :
    run C D p = false := by
  induction p generalizing D with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨k,i,w⟩ := e
    rw [run]
    by_cases m : i ∈ C[k]?.getD []
    · by_cases b : w = cut D (C[k]?.getD []) i
      · have bit : w.testBit (Y i) = true := b.symm ▸ retains h d (readColumn m) m
        have ne : w ≠ 0 := by intro eq;rw [eq] at bit;simp at bit
        have next : valid C Y (overwrite D i w) := by
          intro A ma j mj
          unfold overwrite
          split
          · subst j;exact bit
          · exact d A ma j mj
        simp [ne,ih next]
      · simp [b]
    · simp [m]

theorem conflict {p : List Step} (cert : run C initial p = true) (h : exact C Y) : False := by
  obtain ⟨Z,zh,small⟩ := reflect h
  exact Bool.noConfusion (cert.symm.trans (sound zh (init zh small) p))

/- A lower bound on the area covered in columns 0 through k-1.
   The two budgets are 13 holes up to the centre, 26 overall. -/
def need (k : ℕ) : ℕ := 138*k - (if k ≤ 69 then 13 else 26)
def mass (x : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ s ∈ Icc 2 38, min s (k - x s) * s

structure Layout (x y : ℕ → ℕ) : Prop where
  inside : ∀ s ∈ Icc 2 38, x s + s ≤ 138 ∧ y s + s ≤ 138
  apart : ∀ s ∈ Icc 2 38, ∀ t ∈ Icc 2 38, s ≠ t →
    x s + s ≤ x t ∨ x t + t ≤ x s ∨ y s + s ≤ y t ∨ y t + t ≤ y s
  prefix_area : ∀ k ≤ 138, need k ≤ mass x k

def starts (row : List ℕ) (s : ℕ) := row[s-2]?.getD 139

def test (z : ℕ → ℕ) (k : ℕ) (S : Finset ℕ) : Bool :=
  decide (k ≤ 138) && decide ((∑ s ∈ S, s) = 138) &&
    decide (∀ s ∈ S, s ∈ Icc 2 38 ∧ z s < k ∧ k ≤ z s+s ∧
      mass z k < need k + (k-z s)*s)

theorem force {x y z : ℕ → ℕ} {k : ℕ} {S : Finset ℕ}
    (h : Layout x y) (lo : ∀ i ∈ Icc 2 38, z i ≤ x i)
    (ok : test z k S = true) : Strip y S := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hk,ht⟩,ok⟩ := ok
  have crosses (s : ℕ) (hs : s ∈ S) : x s < k ∧ k ≤ x s+s := by
    obtain ⟨mem,_,top,loss⟩ := ok s hs
    have l := lo s mem
    refine ⟨?_, by omega⟩
    by_contra! late
    have upper : mass x k + (k-z s)*s ≤ mass z k := by
      have drop : (∑ i ∈ (Icc 2 38).erase s, min i (k-x i) * i) ≤
          ∑ i ∈ (Icc 2 38).erase s, min i (k-z i) * i := by
        refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
        have := lo i (mem_of_mem_erase hi)
        omega
      unfold mass
      rw [← sum_erase_add _ _ mem, ← sum_erase_add _ (fun i => min i (k-z i)*i) mem]
      rw [Nat.sub_eq_zero_of_le late, min_eq_right (Nat.zero_le s), Nat.zero_mul,
        Nat.add_zero, min_eq_right (show k-z s ≤ s by omega)]
      exact Nat.add_le_add_right drop _
    have low := h.prefix_area k hk
    omega
  refine ⟨ht,?_,?_⟩
  · intro i hi
    have mem := (ok i hi).1
    exact ⟨lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp mem).1, (h.inside i mem).2⟩
  · intro i hi j hj ne
    have ti := crosses i hi
    have tj := crosses j hj
    have d := h.apart i (ok i hi).1 j (ok j hj).1 ne
    omega

abbrev Entry := List (List ℕ) × List (ℕ × List ℕ) × List Step
def passes (e : Entry) : Bool :=
  (e.1.all fun r => e.2.1.all fun q => test (starts r) q.1 q.2.toFinset) &&
    run (e.2.1.map Prod.snd) initial e.2.2

def cases38 : List Entry := [
  ([[98, 31, 90, 98, 94, 98, 98, 73, 90, 94, 82, 34, 33, 90, 17, 0, 82, 0, 19, 39, 60, 59, 82, 73, 34, 47, 31, 74, 60, 0, 106, 105, 0, 103, 37, 0, 100]],
  [(1,[17,19,31,34,37]),
   (20,[16,20,31,34,37]),
   (35,[13,14,20,26,28,37]),
   (40,[13,14,21,26,28,36]),
   (48,[21,26,27,28,36]),
   (61,[22,23,27,30,36]),
   (75,[9,22,23,25,29,30]),
   (84,[12,18,24,25,29,30]),
   (96,[6,10,11,15,18,24,25,29]),
   (104,[7,8,11,15,24,35,38]),
   (106,[8,24,33,35,38]),
   (107,[32,33,35,38])],
  [(1,20,0x40007fffffffffffffffffffff0001),
   (2,13,0x2000ffffffffffffffffffffffffc001),
   (2,14,0x10008107fffffffffffffffffc102001),
   (2,20,0x4000001ffffffffffffffffc000001),
   (2,28,0x4003041ffffffffffffffc106001),
   (3,13,0x200081ffffffffffffffffffffe04001),
   (3,14,0x10008007fffffffffffffffffc002001),
   (4,21,0x2000000ffffffffffffffffc000001),
   (4,26,0x10000083ffffffffffffff8200001),
   (5,36,0x400001ffffffffffffffc00001),
   (7,25,0x2003ffffffffffffffffffffff001),
   (7,29,0x2003fffffffffffffffffffff001),
   (9,11,0x81ffffffffffffffffffffffffffff81),
   (11,33,0x200000003ffffffffff00000001),
   (11,35,0x80000000ffffffffff00000001),
   (11,38,0x100000001fffffffff00000001),
   (0,31,0x80007fffffffffffffffffe0001),
   (0,34,0x10000fffffffffffffffffe0001),
   (0,37,0x20001ffffffffffffffffe0001),
   (1,16,0x4009201fffffffc02480100000),
   (1,20,0x400000009600ffffff803480000001),
   (2,13,0x2000800e013fffffffffff201c004001),
   (2,14,0x1000800700bc36ffffed87a01c002001),
   (2,20,0x400000000200dbffed802000000001),
   (2,26,0x1000000300bc16fed07a018000001),
   (2,28,0x4003041802f01bec07a00c106001),
   (2,37,0x2000020e00782d07801c100001),
   (3,13,0x2000800e00387fffffff87001c004001),
   (3,14,0x10008007003c36ffffed87801c002001),
   (4,27,0x800004280861ffff861014200001),
   (4,28,0x4000001800001bec00000c000001),
   (5,22,0x1000003fffffffffffffffff800001),
   (5,23,0x80000213fffffffffffffc8400001),
   (5,30,0x100000620100ffffe01008c00001),
   (6,9,0xd181fffffffffffffe062c00000),
   (6,22,0x10000028f4ffffffffffe5e2800001),
   (6,23,0x80000203a7fffffffffe5c0400001),
   (6,25,0x200000c1e8dfffffffec5e0c00001),
   (6,29,0x200000d0e8c1ffffe0c5c2c00001),
   (6,30,0x100000600000ffffe00000c00001),
   (7,24,0x4007ffffffffffffffffffffff001),
   (8,6,0x1007fffffffffffffffffffffffffffc01),
   (8,10,0x10423ffffffffffffffffffffffff8841),
   (8,11,0x8021ffffffffffffffffffffffff8401),
   (8,15,0x8230fffffffffffffffffffffff0c41),
   (10,8,0x402fffffffffffffffa01000000),
   (10,24,0x40000000692fffffffa4b00000001),
   (1,37,0x2000020000002d000000100001),
   (2,13,0x2000800e003801f1e3e007001c004001),
   (2,14,0x10008007003800e802e003801c002001),
   (2,20,0x4000000002000280a0002000000001),
   (5,36,0x400001890002c9a00048c00001),
   (6,9,0xd1800167f7ffbf9a00062c00000),
   (7,12,0x30000cfeffffffffffffc0001),
   (7,24,0x20cfeeffa4b00000001),
   (8,6,0x1006308ffffffffffffffffffffffd8c01),
   (8,10,0x104238cffffffffffffffffffffff8841),
   (8,11,0x8021c675ffffffffffffffffffff8401),
   (8,25,0x2000008168dfffffffec5e0c00001),
   (8,29,0x2000009068c1ffffe0c5c2c00001),
   (6,25,0x2000008168c147b78a0c5e0c00001),
   (7,12,0x200008f6eeddffffffffc0001),
   (7,30,0x225ba00000c00001),
   (5,22,0x10000020000090eef1200040800001),
   (5,23,0x80000200000480011200040400001),
   (6,22,0x100000200000804af1200040800001),
   (5,27,0x8000000008000030000000000001),
   (5,36,0x40000188000000000000800000),
   (3,21,0x40278008840078008000000),
   (5,27,0x8000000008000030000000000000),
   (3,13,0x2000800e00380090c04007001c004001),
   (3,14,0x1000800700380008004003801c002001),
   (4,26,0x100000030000000c0000010000001),
   (4,28,0x4000001000000000000004000001),
   (2,13,0x2000800e00280010004007001c004001),
   (2,14,0x1000800500280008004003801c002001),
   (4,26,0x10000001000000040000010000001),
   (2,13,0x2000000a00280010004007001c004001),
   (2,14,0x500280008004003801c002001),
   (3,36,0x40000000000000000000000000),
   (4,21,0x40000000000000),
   (3,21,0x0)]),
  ([[108, 66, 48, 105, 29, 110, 67, 66, 38, 106, 36, 66, 79, 93, 92, 75, 48, 86, 66, 117, 116, 29, 67, 91, 79, 52, 38, 0, 108, 36, 106, 105, 35, 0, 0, 69, 0]],
  [(1,[29,35,36,38]),
   (32,[6,23,35,36,38]),
   (37,[12,23,31,34,38]),
   (39,[10,12,23,28,31,34]),
   (50,[4,18,23,28,31,34]),
   (53,[18,27,28,31,34])],
  [(0,38,0x10000000ffffffffffe0000001),
   (1,6,0x1000003fffffffffffffffffffff800001),
   (1,23,0x82000007fffffffffffffe0000041),
   (2,12,0x40000082ffffffffffffffffa0800001),
   (2,31,0x800801043fffffffffc20801001),
   (2,34,0x10010020a24bffffa48a0801001),
   (2,38,0x10000000a60bfffa0ca0000001),
   (4,4,0x40000087fffffffffffffffffffffc0001),
   (4,34,0x10000020a24bffffa48a0800001),
   (5,18,0x1ffffffff8000001),
   (5,27,0x8000000ffffffffffffff0040001),
   (5,28,0x40000008900801ffe80488040001),
   (5,31,0x80000000200001fe00400000001),
   (5,34,0x100000002000003e00080000001),
   (0,35,0x80000007ffffffffffe0000001),
   (0,36,0x40000003ffffffffffe0000001),
   (1,6,0x10000020834001fffffff0005820800001),
   (1,23,0x820000041a6800000165820000041),
   (2,12,0x829100000a28000044a0800000),
   (2,23,0x80000000120000000004000000001),
   (2,31,0x800000002000000400400000001),
   (3,10,0x100004420000804a0810000000),
   (3,28,0x4000000080000004200080000001),
   (4,4,0x9000001a2001ffe00490800000),
   (4,23,0x120000000000000000001),
   (4,28,0x80000000200080000001),
   (1,6,0x34000049f0000005800800000),
   (1,35,0x800000000a0000045020000001),
   (1,36,0x40000000090000124820000001),
   (1,38,0x10000000020000000020000001),
   (2,12,0x20000000400000000),
   (3,10,0x0)]),
  ([[29, 105, 47, 90, 95, 74, 21, 61, 90, 21, 57, 57, 47, 46, 74, 29, 29, 32, 61, 0, 0, 51, 22, 32, 46, 81, 72, 0, 108, 70, 0, 105, 0, 34, 69, 101, 100],
    [29, 105, 47, 96, 90, 74, 21, 61, 90, 21, 57, 57, 47, 46, 74, 29, 29, 32, 61, 0, 0, 51, 22, 32, 46, 81, 72, 0, 108, 70, 0, 105, 0, 34, 69, 101, 100]],
  [(35,[17,18,19,24,25,35]),
   (47,[15,18,19,25,26,35]),
   (52,[14,15,23,25,26,35]),
   (58,[12,13,14,15,23,26,35]),
   (62,[9,12,13,20,23,26,35]),
   (73,[20,23,28,31,36]),
   (75,[7,16,20,28,31,36]),
   (82,[16,27,28,31,36]),
   (102,[27,36,37,38])],
  [(2,14,0x10003fffffffffffffffffffffff8001),
   (2,15,0x800201fffffffffffffffffff804001),
   (2,25,0x2000c07ffffffffffffffff80c001),
   (4,9,0x2003ffffffffffffffffffffffffff001),
   (4,12,0x4023ffffffffffffffffffffffffe201),
   (4,13,0x201203fffffffffffffffffffff01201),
   (4,26,0x100981ffffffffffffffffff03201),
   (5,23,0x80000fffffffffffffffffff00001),
   (7,16,0x4000000fffffffffffffffff8000001),
   (7,28,0x4000400ffffffffffffff8010001),
   (7,31,0x8000801fffffffffffff8010001),
   (8,27,0x800000000ffffffffff000000001),
   (8,36,0x4000000803ffffffe008000001),
   (0,18,0x1ffffffffffe0001),
   (0,19,0x80007ffffffffffffffffffffe0001),
   (1,15,0x800000601fffffffffffff806000001),
   (1,25,0x2000400807ffffffffff804008001),
   (1,26,0x1000000803ffffffffff802000001),
   (1,35,0x800110600ffffffff8060c8001),
   (2,14,0x202c021bfffffffffb0806808000),
   (2,15,0x80000060159fffffffff9a806000001),
   (2,23,0x8000006415c07b6fe03a826000001),
   (5,20,0x848404e4ff93901090800000),
   (6,7,0x8009081fffffffffff81090010000),
   (6,16,0x400000048d0cdfffffd985890000001),
   (7,28,0x4000400884048c18901088010001),
   (7,31,0x800080180809090901018010001),
   (7,36,0x40000008000488900008000001),
   (3,13,0x2002015ffffffffffffffffffea01001),
   (4,9,0x2003015fffffffffffffffffffea03001),
   (4,12,0x402203b15ffffffffffffffd46e02201),
   (4,20,0x800404e4ff93901000800000),
   (5,20,0x4009c80100000000000),
   (5,23,0x0)]),
  ([[23, 25, 31, 100, 31, 23, 29, 53, 90, 51, 23, 90, 37, 90, 35, 51, 87, 68, 62, 82, 31, 0, 29, 0, 25, 79, 51, 0, 0, 0, 106, 105, 66, 103, 30, 53, 100],
    [26, 23, 31, 100, 31, 23, 29, 53, 90, 51, 23, 90, 37, 90, 35, 51, 87, 68, 62, 82, 31, 0, 29, 0, 25, 79, 51, 0, 0, 0, 106, 105, 66, 103, 30, 53, 100]],
  [(30,[7,8,12,24,26,30,31]),
   (38,[14,16,22,24,26,36]),
   (52,[11,17,22,24,28,36]),
   (54,[9,11,17,28,36,37]),
   (63,[17,20,28,36,37]),
   (69,[19,20,28,34,37]),
   (83,[19,21,27,34,37]),
   (91,[10,13,15,18,21,27,34]),
   (104,[5,15,18,27,35,38]),
   (107,[32,33,35,38])],
  [(1,16,0x4001fffffffffffffffffffffffc001),
   (2,11,0x80007ffffffffffffffffffffffe0001),
   (2,22,0x10020ffffffffffffffffffffe0801),
   (2,24,0x40083fffffffffffffffffffe0801),
   (4,17,0x200003ffffffffffffffffffff00001),
   (4,20,0x40002007fffffffffffffff0020001),
   (4,36,0x40002407fffffffffff0120001),
   (5,28,0x40000ffffffffffffffffff80001),
   (6,19,0x800007ffffffffffffffffffe00001),
   (6,21,0x20000407fffffffffffffff8080001),
   (6,27,0x800014003ffffffffffc00280001),
   (6,34,0x1000028200fffffffe008280001),
   (6,37,0x20000504083fffff0408280001),
   (7,10,0x1000fffffffffffffffffffffffffe001),
   (7,13,0x20087fffffffffffffffffffffff8401),
   (7,15,0x802405ffffffffffffffffffffc2401),
   (7,34,0x1000008200fffffffe008280001),
   (9,35,0x80000000ffffffffff00000001),
   (9,38,0x100000001fffffffff00000001),
   (0,7,0x80fffffffffffffffffffffffffffff01),
   (0,8,0x4087ffffffffffffffffffffffffff081),
   (0,12,0x40c0ffffffffffffffffffffffff8181),
   (0,26,0x10313ffffffffffffffffffff9181),
   (1,14,0x100010547fffffffffffffffc5410001),
   (1,16,0x400101513dfffffffffffde45404001),
   (1,22,0x100000144f5fffffffff5e45000001),
   (1,24,0x40000111357ffffffff5644400001),
   (2,11,0x42880ffffffffffffff011420000),
   (2,17,0x200000a21640fffffffc09a11400001),
   (2,22,0x100000100b08ffffffe21a01000001),
   (2,28,0x400001442ca3ffffe29a11400001),
   (4,17,0x2000000202003ffffff001010000001),
   (4,20,0x400020040602160034203010020001),
   (4,36,0x40002404020214202010120001),
   (5,19,0x800000082400a9a595002410000001),
   (5,28,0x40000000000002a0000000000001),
   (6,21,0x200004040900e161a1c02408080001),
   (6,27,0x80001400248105a0812400280001),
   (7,13,0x2008417ffffffffffffffffffffc8401),
   (8,5,0x1606fffffffffffffffffffc8001),
   (8,15,0x12d2dfffffffffffffffc0001),
   (8,18,0x1fffffffff908021),
   (2,11,0x4280080627ebd7e4601001420000),
   (2,17,0x20000002020009fb7e4001010000001),
   (3,9,0x21701413932720a03a10000000),
   (3,37,0x20000000000340b00000000001),
   (4,20,0x400020000602000000203000020001),
   (5,19,0x82400000000002410000001),
   (5,34,0x100000000000200800000080001),
   (6,21,0x200000000900012120002400080001),
   (6,27,0x240005a0002400000000),
   (7,10,0x100080a105fffffffffffffff90a4a001),
   (7,13,0x20080140588bfffffffffffe92a48401),
   (7,15,0x420bfffffffff5692a40001),
   (7,21,0x200000000800012120000400000001),
   (8,5,0x4802105ffffffff5a00848001),
   (8,27,0x420000000000000),
   (6,21,0x0)]),
  ([[23, 85, 86, 86, 23, 23, 23, 91, 76, 75, 63, 76, 86, 85, 89, 50, 67, 31, 85, 31, 63, 0, 52, 0, 52, 25, 78, 0, 0, 0, 106, 105, 29, 103, 67, 30, 100],
    [23, 85, 95, 95, 23, 23, 23, 86, 76, 75, 63, 76, 86, 85, 89, 50, 67, 31, 85, 31, 63, 0, 52, 0, 52, 25, 78, 0, 0, 0, 106, 105, 29, 103, 67, 30, 100],
    [23, 86, 85, 86, 23, 23, 23, 91, 76, 75, 63, 76, 86, 85, 89, 50, 67, 31, 85, 31, 63, 0, 52, 0, 52, 25, 78, 0, 0, 0, 106, 105, 29, 103, 67, 30, 100],
    [23, 86, 86, 85, 23, 23, 23, 90, 76, 75, 63, 76, 86, 85, 89, 50, 67, 31, 85, 31, 63, 0, 52, 0, 52, 25, 78, 0, 0, 0, 106, 105, 29, 103, 67, 30, 100]],
  [(32,[19,21,27,34,37]),
   (53,[17,24,26,34,37]),
   (64,[12,17,22,24,26,37]),
   (68,[12,18,22,24,26,36]),
   (79,[10,11,13,18,22,28,36]),
   (101,[16,20,28,36,38]),
   (107,[32,33,35,38])],
  [(0,21,0x200007fffffffffffffffffff80001),
   (3,24,0x4007ffffffffffffffffffffff001),
   (3,26,0x1001ffffffffffffffffffffff001),
   (4,10,0x1003ffffffffffffffffffffffffff801),
   (4,11,0x8027ffffffffffffffffffffffffe401),
   (4,22,0x1006ffffffffffffffffffffffec01),
   (5,16,0x400007ffffffffffffffffffff00001),
   (5,20,0x40004007fffffffffffffff0010001),
   (5,28,0x4000440007fffffffff000110001),
   (5,36,0x4000440407fffffff010110001),
   (6,32,0x400000003fffffffffe00000001),
   (6,33,0x2000000027ffffffff900000001),
   (6,35,0x80000000c3ffffffc300000001),
   (6,38,0x100000001a0000000b00000001),
   (0,19,0x8000041ffffffffffffffff8200001),
   (0,21,0x20000407fffffffffffffff8080001),
   (0,27,0x800014003ffffffffffc00280001),
   (0,34,0x1000028200fffffffe008280001),
   (0,37,0x200005040820ffc10408280001),
   (1,17,0x200000280bffffffffffff405000001),
   (1,24,0x4000201013fffffffffe404020001),
   (1,26,0x10000810048a06fec0a2401020001),
   (1,34,0x10000000008a06c0a2000000001),
   (2,12,0x21506ffffffffffffffb05420000),
   (2,22,0x1000081485cbbfffffba7425020001),
   (3,12,0x15004a95c5ffffffffb05400000),
   (3,22,0x10000014054a17b5ffba7425000001),
   (3,36,0x4000000005295ad7f010100001),
   (5,16,0x4000040405047ffffff105010100001),
   (5,20,0x400040040504450051105010010001),
   (5,36,0x40000000050040105010100001),
   (1,17,0x200000280914082b5040a2405000001),
   (1,24,0x4000201012281954c0a2404020001),
   (1,26,0x10000810048802548022401020001),
   (2,12,0x15000295846a9494a2005400000),
   (2,22,0x10000014054a06b5ea0a7405000001),
   (3,18,0x1ca14a5004000000),
   (3,24,0x40000010100810540000400000001),
   (3,26,0x10000010040000140000400000001),
   (0,34,0x10000000008006c002000000001),
   (1,17,0x809000800000002400000000),
   (1,24,0x40000010100810540000000000000),
   (1,26,0x10000010040000140000000000000),
   (2,12,0x150000958008849402000400000),
   (2,22,0x100000140540041542002400000001),
   (3,12,0x150000150000840000000400000),
   (3,18,0x1000000000),
   (3,22,0x100000140540040140000000000001),
   (3,36,0x40000000040040000000000001),
   (4,11,0x8027ffffffffffffffc0000003ffe401),
   (4,13,0x200c01ffffffffffffc0000000e00c01),
   (4,10,0x100280fffffffffff0040000004002801),
   (4,11,0x80240789ffffffff0040000000000401),
   (4,13,0x200c01e27fffffff0040000000800001),
   (4,28,0x40000000040b0040000000000000),
   (5,16,0x4000040405004010401005000100001),
   (5,20,0x400040040504010040004000010001),
   (5,16,0x4000040401004000400004000000001),
   (5,36,0x40000000000040000000000000),
   (3,18,0x0)])]


theorem checked : cases38.all passes = true := by decide +kernel

theorem exclude {x y : ℕ → ℕ} (h : Layout x y)
    (entry : Entry) (he : entry ∈ cases38) (row : List ℕ) (hr : row ∈ entry.1)
    (lower : ∀ s ∈ Icc 2 38, starts row s ≤ x s) : False := by
  have cert := List.all_eq_true.mp checked entry he
  unfold passes at cert
  rw [Bool.and_eq_true] at cert
  obtain ⟨all,done⟩ := cert
  apply conflict (Y:=y) done
  intro col hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  exact force h lower (List.all_eq_true.mp (List.all_eq_true.mp all row hr) q hq)

def vectors : List (List ℕ) := cases38.flatMap Prod.fst

theorem inventory : vectors.length = 10 ∧ vectors.Nodup ∧
    ∀ v ∈ vectors, v.length = 37 := by decide +kernel

theorem escapes {x y : ℕ → ℕ} (h : Layout x y) :
    ∀ v ∈ vectors, ∃ s ∈ Icc 2 38, x s < starts v s := by
  intro v hv
  obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp hv
  by_contra! bad
  exact exclude h q hq v mem bad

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
def record (x : Axis) : List ℕ := (List.range 37).map (fun i => x (i+2))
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

theorem reduction (p : Size139.packs 138) :
    ∃ x y, eligible x ∧ Layout x y := by
  have go {u v : Axis} {a b : ℕ} (bu : inside u) (bv : inside v)
      (mu : 9509 ≤ mass u 69) (mv : 9509 ≤ mass v 69)
      (eu : ending u) (ev : ending v) (h : sep u v)
      (fa : a ∈ wall u) (fb : b ∈ wall v)
      (la : ∀ s ∈ wall u, a ≤ s) (lb : ∀ s ∈ wall v, b ≤ s) (ab : a ≤ b) :
      eligible u ∧ Layout u v :=
    ⟨⟨bu,fun k _ => capacity bv h k,mu,eu,edgeOfLeast bu bv mu mv eu ev h fa fb la lb ab⟩,
     ⟨fun i m => ⟨bu i m,bv i m⟩,h,prefixBound bu (capacity bv h) mu⟩⟩
  obtain ⟨u,v,bu,bv,mu,mv,eu,ev,h⟩ := prepare p
  obtain ⟨a,fa,la⟩ := first eu
  obtain ⟨b,fb,lb⟩ := first ev
  rcases le_total a b with ab|ba
  · exact ⟨u,v,go bu bv mu mv eu ev h fa fb la lb ab⟩
  exact ⟨v,u,go bv bu mv mu ev eu (flip h) fb fa lb la ba⟩

theorem recordValue (x : Axis) (s : ℕ) (m : s ∈ pieces) :
    starts (record x) s = x s := by
  obtain ⟨p,q⟩ := bounds m
  have ht : s-2 < 37 := by omega
  simp [starts,record,ht,Nat.sub_add_cancel p]

end Count38

namespace Desk38
open Count38 Finset Squares38
set_option maxHeartbeats 350000
set_option maxRecDepth 6200
variable {x y z : Axis} {a b i j s t v k : ℕ} {B : Finset ℕ}

def blocked (z : Axis) (s : ℕ) : Prop :=
  ∀ v < z s, ∃ k, v ≤ k ∧ k < min (v+s) (z s) ∧ 138 < load z k + s

def base (x : Axis) (B : Finset ℕ) (z : Axis) : Prop :=
  (∀ s ∈ pieces, z s ≤ x s) ∧ (∀ s ∈ B, z s = x s) ∧ (∀ k, load z k ≤ 138)

def shape (a : ℕ) (B : Finset ℕ) (z : Axis) : Prop :=
  (a ≤ 13 ∧ B = ∅) ∨
  (13 < a ∧ B ⊆ pieces ∧ (∀ s ∈ B, a < s) ∧ ∀ k < 138, (active B z id k).card = 1)

def fits (z : Axis) : Prop :=
  inside z ∧ (∀ k < 138, load z k ≤ 138) ∧ 9509 ≤ mass z 69 ∧ ending z ∧
  ∃ a ∈ wall z, (∀ s ∈ wall z, a ≤ s) ∧ ∃ B, shape a B z ∧
    ∀ s ∈ pieces, s ∉ B → blocked z s

def cost (z : Axis) := ∑ s ∈ pieces, z s
def move (z : Axis) (s v : ℕ) : Axis := fun t => if t = s then v else z t

theorem loadSplit (x : Axis) (ms : s ∈ pieces) (k : ℕ) :
    load x k = (if x s ≤ k ∧ k < x s+s then s else 0) +
    ∑ t ∈ pieces.erase s, if x t ≤ k ∧ k < x t+t then t else 0 := by
  unfold load active
  rw [sum_filter]
  exact (add_sum_erase _ _ ms).symm

theorem fitsMove (e : ∀ k, load z k ≤ 138) (ms : s ∈ pieces) (lt : v < z s)
    (room : ∀ k, v ≤ k → k < min (v+s) (z s) → load z k + s ≤ 138) :
    ∀ k, load (move z s v) k ≤ 138 := by
  intro k
  have rest : (∑ t ∈ pieces.erase s, if move z s v t ≤ k ∧ k < move z s v t+t then t else 0) =
      ∑ t ∈ pieces.erase s, if z t ≤ k ∧ k < z t+t then t else 0 := by
    apply sum_congr rfl
    intro t mt
    simp only [move,if_neg (mem_erase.mp mt).1]
  have q := e k
  have f := room k
  rw [loadSplit z ms k] at q f
  rw [loadSplit _ ms k,rest,show move z s v s = v by simp [move]]
  split_ifs at * <;> omega

theorem moveDown (lt : v < z s) (t : ℕ) : move z s v t ≤ z t := by
  unfold move
  split
  next e => exact e.symm ▸ lt.le
  exact le_rfl

theorem lowerCost (ms : s ∈ pieces) (lt : v < z s) :
    cost (move z s v) < cost z := by
  have h : move z s v s < z s := by rw [move,if_pos rfl];exact lt
  unfold cost
  exact sum_lt_sum (fun t _ => moveDown lt t) ⟨s,ms,h⟩

theorem stuck (b : base x B z) (mini : ∀ w, base x B w → cost z ≤ cost w)
    (ms : s ∈ pieces) (ns : s ∉ B) : blocked z s := by
  intro v lt
  by_contra! room
  have fixed (t) (mt : t ∈ B) : move z s v t = x t := by
    have ne : t ≠ s := fun g => ns (g ▸ mt)
    rw [move,if_neg ne,b.2.1 t mt]
  have ok : base x B (move z s v) :=
    ⟨fun t mt => (moveDown lt t).trans (b.1 t mt),fixed,fitsMove b.2.2 ms lt room⟩
  exact (lowerCost ms lt).not_ge (mini _ ok)

theorem choose (h : ∀ k, load x k ≤ 138) (B : Finset ℕ) :
    ∃ z, base x B z ∧ ∀ s ∈ pieces, s ∉ B → blocked z s := by
  classical
  let P (n : ℕ) := ∃ z, base x B z ∧ cost z = n
  have ex : ∃ n, P n := ⟨cost x,x,⟨fun _ _ => le_rfl,fun _ _ => rfl,h⟩,rfl⟩
  obtain ⟨z,b,eq⟩ := Nat.find_spec ex
  have minimal (w) (bw : base x B w) : cost z ≤ cost w :=
    eq.le.trans (Nat.find_min' ex (show P (cost w) from ⟨w,bw,rfl⟩))
  exact ⟨z,b,fun _ ms ns => stuck b minimal ms ns⟩

theorem endFree (e : ∀ k, load z k ≤ 138) (ms : s ∈ pieces) (pos : 0 < z s)
    (p : blocked z s) : ∃ t ∈ pieces, z t+t = z s := by
  have sz := bounds ms
  obtain ⟨k,l,r,hi⟩ := p (z s-1) (by omega)
  by_contra! no
  have sub : insert s (active pieces z id k) ⊆ active pieces z id (z s) := by
    intro t mt
    rcases mem_insert.mp mt with h|m
    · subst t;exact mem_filter.mpr ⟨ms,le_rfl,by simp only [id];omega⟩
    obtain ⟨h,c,d⟩ := mem_filter.mp m
    have := no t h
    simp only [id] at d
    exact mem_filter.mpr ⟨h,by omega,by simp only [id];omega⟩
  have n : s ∉ active pieces z id k := fun m => by have := (mem_filter.mp m).2.1;omega
  have q : (∑ t ∈ insert s (active pieces z id k), t) ≤ load z (z s) :=
    sum_le_sum_of_subset sub
  rw [sum_insert n] at q
  have cap := e (z s)
  unfold load at *
  omega

theorem endFixed (bz : inside z) (h : B ⊆ pieces)
    (chain : ∀ k < 138, (active B z id k).card = 1) (m : s ∈ B) (pos : 0 < z s) :
    ∃ t ∈ pieces, z t+t = z s := by
  have b := bz _ (h m)
  have bs := bounds (h m)
  have one := chain (z s-1) (by omega)
  obtain ⟨t,mt⟩ := card_pos.mp (show 0 < (active B z id (z s-1)).card by omega)
  obtain ⟨n,l,r⟩ := mem_filter.mp mt
  change z s-1 < z t+t at r
  refine ⟨t,h n,?_⟩
  by_contra bad
  have a1 : s ∈ active B z id (z s) := mem_filter.mpr ⟨m,le_rfl,by simp only [id];omega⟩
  have a2 : t ∈ active B z id (z s) := mem_filter.mpr ⟨n,by omega,by simp only [id];omega⟩
  have eq := card_le_one.mp (chain (z s) (by omega)).le t a2 s a1
  subst t
  omega

theorem ends (bz : inside z) (e : ∀ k, load z k ≤ 138) (b : shape a B z)
    (q : ∀ s ∈ pieces, s ∉ B → blocked z s) : ending z := by
  intro s ms pos
  by_cases m : s ∈ B
  · rcases b with ⟨_,rfl⟩|⟨_,u,_,ch⟩
    · simp at m
    exact endFixed bz u ch m pos
  exact endFree e ms pos (q s ms m)

theorem wallSame (p : base x B z) (full : (∑ s ∈ wall x, s) = 138) : wall z = wall x := by
  have incl : wall x ⊆ wall z := by
    intro s m
    obtain ⟨n,u⟩ := mem_filter.mp m
    have := p.1 _ n
    exact mem_filter.mpr ⟨n,by omega⟩
  have h : active pieces z id 0 = wall z := by
    ext s
    by_cases m : s ∈ pieces
    · have := bounds m;simp only [active,wall,mem_filter,id,m,true_and];omega
    simp [active,wall,m]
  have q := p.2.2 0
  rw [load,h,←sum_sdiff incl,full] at q
  refine Subset.antisymm ?_ incl
  intro s ms
  by_contra n
  have le : s ≤ ∑ t ∈ wall z \ wall x, t :=
    single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ms,n⟩)
  have := bounds (mem_filter.mp ms).1
  omega
end Desk38

namespace Desk38
open Count38 Finset Squares38
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
variable {x y z : Axis} {a b i j s t v k : ℕ} {B : Finset ℕ}

theorem half (bx : inside x) (mx : 9509 ≤ mass x 69) (p : base x B z) :
    inside z ∧ 9509 ≤ mass z 69 := by
  refine ⟨fun s m => (Nat.add_le_add_right (p.1 s m) _).trans (bx s m),mx.trans ?_⟩
  apply sum_le_sum
  intro s m
  have := p.1 s m
  apply Nat.mul_le_mul_right
  omega

theorem project (ex : eligible x) (l : Layout x y) :
    ∃ z, fits z ∧ ∀ s ∈ pieces, z s ≤ x s := by
  obtain ⟨bx,_,mx,en,d⟩ := ex
  have byy : inside y := fun t m => (l.inside t m).2
  have c := capacity byy (show sep x y from l.apart)
  obtain ⟨a,ma,la⟩ := first en
  by_cases small : a ≤ 13
  · obtain ⟨z,p,q⟩ := choose c ∅
    obtain ⟨bz,mz⟩ := half bx mx p
    have ez := ends bz p.2.2 (a:=a) (.inl ⟨small,rfl⟩) q
    obtain ⟨b,mb,lb⟩ := first ez
    obtain ⟨m,xe⟩ := mem_filter.mp ma
    have ze := (p.1 a m).trans xe.le
    have le := lb a (mem_filter.mpr ⟨m,Nat.eq_zero_of_le_zero ze⟩)
    exact ⟨z,⟨bz,fun k _ => p.2.2 k,mz,ez,b,mb,lb,∅,.inl ⟨le.trans small,rfl⟩,q⟩,p.1⟩
  have big : 13 < a := lt_of_not_ge small
  have full := (tiled bx byy en mx l.apart (fun s m => big.trans_le (la s m))).total
  obtain ⟨i,mi,xi,more⟩ := d
  have ai := la i (mem_filter.mpr ⟨mi,xi⟩)
  obtain ⟨B,u,r,g⟩ := more.resolve_left (fun h => small (ai.trans h))
  obtain ⟨z,p,q⟩ := choose c B
  obtain ⟨bz,mz⟩ := half bx mx p
  have same := wallSame p full
  have sh : shape a B z := by
    refine .inr ⟨big,u,fun s m => ai.trans_lt (r s m),?_⟩
    intro k hk
    have eq : active B z id k = active B x id k := by
      apply filter_congr
      intro s m
      rw [p.2.1 s m]
    exact eq.symm ▸ g k hk
  refine ⟨z,⟨bz,fun k _ => p.2.2 k,mz,ends bz p.2.2 sh q,a,?_,?_,B,sh,q⟩,p.1⟩
  · rwa [same]
  rwa [same]

theorem omitted (p : Size139.packs 138) :
    ∃ z, fits z ∧ record z ∉ vectors := by
  obtain ⟨x,y,ex,l⟩ := reduction p
  obtain ⟨z,h,le⟩ := project ex l
  refine ⟨z,h,?_⟩
  intro m
  obtain ⟨s,q,lt⟩ := escapes l _ m
  rw [recordValue z s q] at lt
  exact lt.not_ge (le s q)

def Cover : Prop := ∀ z, fits z → record z ∈ vectors

theorem exclude (cover : Cover) : ¬ Size139.packs 138 := by
  intro h
  obtain ⟨z,hz,miss⟩ := omitted h
  exact miss (cover z hz)

theorem minimum (cover : Cover) (W : ℝ) : Size139.packs W ↔ 139 ≤ W :=
  Size139.exactSize (exclude cover) W

end Desk38

namespace Desk38
open Count38 Finset Squares38
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {x y z : Axis} {a b i j s t v k : ℕ} {B : Finset ℕ}

def two (z : Axis) (s v : ℕ) : Bool :=
  decide (138 < load z v + s) ||
    (decide (v+1 < z s) && decide (138 < load z (v+1) + s))

theorem twoOK (ms : s ∈ pieces) (h : ∀ v : Fin (z s), two z s v.val = true) :
    blocked z s := by
  have b := bounds ms
  intro v lt
  have t : two z s v = true := h ⟨v,lt⟩
  simp only [two,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
  rcases t with lo|⟨le,hi⟩
  · exact ⟨v,le_rfl,by omega,lo⟩
  exact ⟨v+1,by omega,by omega,hi⟩

abbrev Label := List ℕ × ℕ × List ℕ
def shield (z : Axis) : Bool :=
  decide (∀ k : Fin 138, 137 ≤ load z k.val ∨
    ∀ s ∈ pieces, k.val < z s → two z s k.val = true)

theorem shieldOK (b : inside z) (p : shield z = true) (s : ℕ) (ms : s ∈ pieces) :
    blocked z s := by
  apply twoOK ms
  rintro ⟨v,lt⟩
  have len := b s ms
  have hs := bounds ms
  have h := of_decide_eq_true p (⟨v,by omega⟩ : Fin 138)
  change 137 ≤ load z v ∨ ∀ i ∈ pieces, v < z i → two z i v = true at h
  rcases h with hi|ok
  · have big : 138 < load z v + s := by omega
    change two z s v = true
    simp only [two,decide_eq_true big,Bool.true_or]
  exact ok s ms lt

def check (w : Label) : Bool :=
  let z := starts w.1
  let a := w.2.1
  let B := w.2.2.toFinset
  decide (w.1 = record z) &&
  decide (∀ s ∈ pieces, z s + s ≤ 138) &&
  decide (∀ k : Fin 138, load z k.val ≤ 138) &&
  decide (9509 ≤ mass z 69) &&
  decide (∀ s ∈ pieces, 0 < z s → ∃ t ∈ pieces, z t + t = z s) &&
  decide (a ∈ wall z ∧ (∀ s ∈ wall z, a ≤ s) ∧ 13 < a ∧ B ⊆ pieces ∧ (∀ i ∈ B, a < i)) &&
  decide (∀ k : Fin 138, (active B z id k.val).card = 1) &&
  shield z

theorem checkOK {w : Label} (h : check w = true) :
    w.1 = record (starts w.1) ∧ fits (starts w.1) ∧ ∀ s ∈ pieces, blocked (starts w.1) s := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨q,b⟩,c⟩,m⟩,e⟩,⟨f,l,a,t,u⟩⟩,g⟩,r⟩ := h
  have allb : ∀ s ∈ pieces, blocked (starts w.1) s := shieldOK b r
  exact ⟨q,⟨b,fun j hj => c ⟨j,hj⟩,m,e,w.2.1,f,l,w.2.2.toFinset,
    .inr ⟨a,t,u,fun j hj => g ⟨j,hj⟩⟩,fun s ms _ => allb s ms⟩,allb⟩

def row0 : Label := ([98, 31, 90, 98, 94, 98, 98, 73, 90, 94, 82, 34, 33, 90, 17, 0, 82, 0, 19, 39, 60, 59, 82, 73, 34, 47, 31, 74, 60, 0, 106, 105, 0, 103, 37, 0, 100],17,[19, 20, 21, 22, 18, 38])

theorem row0OK : check row0 = true := by decide +kernel

def row1 : Label := ([29, 105, 47, 90, 95, 74, 21, 61, 90, 21, 57, 57, 47, 46, 74, 29, 29, 32, 61, 0, 0, 51, 22, 32, 46, 81, 72, 0, 108, 70, 0, 105, 0, 34, 69, 101, 100],21,[22, 24, 26, 28, 38])

theorem row1OK : check row1 = true := by decide +kernel

def row2 : Label := ([29, 105, 47, 96, 90, 74, 21, 61, 90, 21, 57, 57, 47, 46, 74, 29, 29, 32, 61, 0, 0, 51, 22, 32, 46, 81, 72, 0, 108, 70, 0, 105, 0, 34, 69, 101, 100],21,[22, 24, 26, 28, 38])

theorem row2OK : check row2 = true := by decide +kernel

def row3 : Label := ([23, 25, 31, 100, 31, 23, 29, 53, 90, 51, 23, 90, 37, 90, 35, 51, 87, 68, 62, 82, 31, 0, 29, 0, 25, 79, 51, 0, 0, 0, 106, 105, 66, 103, 30, 53, 100],23,[25, 26, 28, 27, 32])

theorem row3OK : check row3 = true := by decide +kernel

def row4 : Label := ([26, 23, 31, 100, 31, 23, 29, 53, 90, 51, 23, 90, 37, 90, 35, 51, 87, 68, 62, 82, 31, 0, 29, 0, 25, 79, 51, 0, 0, 0, 106, 105, 66, 103, 30, 53, 100],23,[25, 26, 28, 27, 32])

theorem row4OK : check row4 = true := by decide +kernel

def row5 : Label := ([23, 85, 86, 86, 23, 23, 23, 91, 76, 75, 63, 76, 86, 85, 89, 50, 67, 31, 85, 31, 63, 0, 52, 0, 52, 25, 78, 0, 0, 0, 106, 105, 29, 103, 67, 30, 100],23,[25, 27, 26, 28, 32])

theorem row5OK : check row5 = true := by decide +kernel

def row6 : Label := ([23, 85, 95, 95, 23, 23, 23, 86, 76, 75, 63, 76, 86, 85, 89, 50, 67, 31, 85, 31, 63, 0, 52, 0, 52, 25, 78, 0, 0, 0, 106, 105, 29, 103, 67, 30, 100],23,[25, 27, 26, 28, 32])

theorem row6OK : check row6 = true := by decide +kernel

def row7 : Label := ([23, 86, 85, 86, 23, 23, 23, 91, 76, 75, 63, 76, 86, 85, 89, 50, 67, 31, 85, 31, 63, 0, 52, 0, 52, 25, 78, 0, 0, 0, 106, 105, 29, 103, 67, 30, 100],23,[25, 27, 26, 28, 32])

theorem row7OK : check row7 = true := by decide +kernel

def row8 : Label := ([23, 86, 86, 85, 23, 23, 23, 90, 76, 75, 63, 76, 86, 85, 89, 50, 67, 31, 85, 31, 63, 0, 52, 0, 52, 25, 78, 0, 0, 0, 106, 105, 29, 103, 67, 30, 100],23,[25, 27, 26, 28, 32])

theorem row8OK : check row8 = true := by decide +kernel

def row9 : Label := ([108, 66, 48, 105, 29, 110, 67, 66, 38, 106, 36, 66, 79, 93, 92, 75, 48, 86, 66, 117, 116, 29, 67, 91, 79, 52, 38, 0, 108, 36, 106, 105, 35, 0, 0, 69, 0],29,[35, 34, 37, 32])

theorem row9OK : check row9 = true := by decide +kernel


def witnesses : List Label := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
theorem checked : witnesses.all check = true := by
  simp only [witnesses,List.all_cons,List.all_nil,row0OK,row1OK,row2OK,row3OK,row4OK,
    row5OK,row6OK,row7OK,row8OK,row9OK,Bool.and_self]

theorem rows : (witnesses.map Prod.fst).toFinset = vectors.toFinset := by decide +kernel

theorem actual {u : List ℕ} (mu : u ∈ vectors) :
    u = record (starts u) ∧ fits (starts u) ∧ ∀ s ∈ pieces, blocked (starts u) s := by
  have m := List.mem_toFinset.mpr mu
  rw [←rows] at m
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  exact checkOK (List.all_eq_true.mp checked _ mw)

def Ten : Prop := ∀ S : Finset (List ℕ),
  (∀ v ∈ S, ∃ z, fits z ∧ v = record z) → S.card ≤ 10

theorem size : vectors.toFinset.card = 10 := by
  rw [List.toFinset_card_of_nodup inventory.2.1,inventory.1]

theorem eleven {z : Axis} (h : fits z) (m : record z ∉ vectors) :
    ∃ S : Finset (List ℕ), S.card = 11 ∧ ∀ v ∈ S, ∃ u, fits u ∧ v = record u := by
  refine ⟨insert (record z) vectors.toFinset,?_,?_⟩
  · rw [card_insert_of_notMem (fun n => m (List.mem_toFinset.mp n)),size]
  intro v mv
  rcases mem_insert.mp mv with eq|n
  · exact ⟨z,h,eq⟩
  obtain ⟨q,g,_⟩ := actual (List.mem_toFinset.mp n)
  exact ⟨_,g,q⟩

theorem lower (h : Size139.packs 138) :
    ∃ S : Finset (List ℕ), S.card = 11 ∧ ∀ v ∈ S, ∃ z, fits z ∧ v = record z := by
  obtain ⟨z,hz,m⟩ := omitted h
  exact eleven hz m

theorem iffTen : Cover ↔ Ten := by
  constructor
  · intro c S h
    have sub : S ⊆ vectors.toFinset := by
      intro v m
      obtain ⟨z,hz,rfl⟩ := h v m
      exact List.mem_toFinset.mpr (c z hz)
    exact (card_le_card sub).trans size.le
  intro t z h
  by_contra m
  obtain ⟨S,n,g⟩ := eleven h m
  have := t S g
  omega

theorem exactSize (t : Ten) (W : ℝ) : Size139.packs W ↔ 139 ≤ W :=
  minimum (iffTen.mpr t) W

end Desk38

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

namespace Pair38
open Finset Count38 Squares38 ShortLine38
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
variable {x y : Axis} {A B C E : Finset ℕ} {i j p q k s t : ℕ}

def under (y : Axis) (p : ℕ) (A : Finset ℕ) := A.filter fun s => y s < y p
def clear (A : Finset ℕ) (y : Axis) := A ⊆ pieces ∧ fit y A
def allowance (A : Finset ℕ) := 138 - length A

theorem cutLeft (h : clear A y) (m : p ∈ A) :
    length (under y p A) ≤ y p := by
  have b (s) (ms : s ∈ under y p A) : y s+s ≤ y p := by
    obtain ⟨a,e⟩ := mem_filter.mp ms
    have ne : s ≠ p := by intro eq; subst s;omega
    have r := h.2 _ a _ m ne
    unfold apart at r
    omega
  have c (j) : (active (under y p A) y id j).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ma b mb
    obtain ⟨u,ua,va⟩ := mem_filter.mp ma
    obtain ⟨v,ub,vb⟩ := mem_filter.mp mb
    by_contra ne
    have r := h.2 a (mem_filter.mp u).1 b (mem_filter.mp v).1 ne
    simp only [apart,id] at r va vb
    omega
  calc
    length (under y p A) = ∑ j ∈ range (y p), (active (under y p A) y id j).card :=
      (Squares38.count (x:=y) (s:=id) (W:=y p) b).symm
    _ ≤ ∑ _j ∈ range (y p), 1 := sum_le_sum fun j _ => c j
    _ = _ := by simp

theorem cutRight (b : inside y) (h : clear A y) (p : ℕ) :
    y p ≤ length (under y p A) + allowance A ∨ 138 < y p := by
  by_cases n : 138 < y p
  · exact .inr n
  left
  let B := A \ under y p A
  let v (s) := y s - y p
  have m (s) (ms : s ∈ B) : y p ≤ y s := by
    obtain ⟨ma,u⟩ := mem_sdiff.mp ms
    by_contra! e
    exact u (mem_filter.mpr ⟨ma,e⟩)
  have w : B ⊆ A := sdiff_subset
  have bv (s) (ms : s ∈ B) : v s+s ≤ 138-y p := by
    have := b s (h.1 (w ms))
    have := m s ms
    unfold v
    omega
  have c (j) : (active B v id j).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ma d md
    obtain ⟨u,ua,va⟩ := mem_filter.mp ma
    obtain ⟨z,ud,vd⟩ := mem_filter.mp md
    by_contra ne
    have r := h.2 a (w u) d (w z) ne
    have := m a u
    have := m d z
    simp only [apart,id,v] at r ua va ud vd
    omega
  have e : length B ≤ 138-y p := by
    calc
      length B = ∑ j ∈ range (138-y p), (active B v id j).card :=
        (Squares38.count (x:=v) (s:=id) (W:=138-y p) bv).symm
      _ ≤ ∑ _j ∈ range (138-y p), 1 := sum_le_sum fun j _ => c j
      _ = _ := by simp
  have z : length B + length (under y p A) = length A :=
    sum_sdiff (filter_subset _ _)
  unfold allowance
  omega

theorem splitLevel (y : Axis) (p : ℕ) (A B : Finset ℕ) :
    length (under y p (A \ B)) + length (under y p (A ∩ B)) =
    length (under y p A) := by
  have eq : under y p (A \ B) = under y p A \ under y p (A ∩ B) := by
    ext s
    simp only [under,mem_sdiff,mem_inter,mem_filter]
    tauto
  have sub : under y p (A ∩ B) ⊆ under y p A :=
    filter_subset_filter _ inter_subset_left
  rw [eq]
  exact sum_sdiff sub

def forced (A B : Finset ℕ) (s t : ℕ) : Prop :=
  s ∈ (A \ B) ∪ (B \ A) ∧ t ∈ (A \ B) ∪ (B \ A) ∧
   ∀ U ∈ (A \ B).powerset, ∀ V ∈ (B \ A).powerset,
      length U ≤ length V + allowance B → length V ≤ length U + allowance A →
      (s ∈ U ∪ V ↔ t ∈ U ∪ V)
instance (A B : Finset ℕ) (s t : ℕ) : Decidable (forced A B s t) := by unfold forced; infer_instance

theorem same (b : inside y) (h : clear A y) (k : clear B y) (mp : p ∈ A ∩ B)
    (z : forced A B s t) : y s < y p ↔ y t < y p := by
  obtain ⟨a,d⟩ := mem_inter.mp mp
  have g := b p (h.1 a)
  have l := cutLeft h a
  have r := cutLeft k d
  have f := (cutRight b h p).resolve_right (by omega)
  have w := (cutRight b k p).resolve_right (by omega)
  have j := splitLevel y p A B
  have m := splitLevel y p B A
  rw [inter_comm B A] at m
  have u := z.2.2 (under y p (A \ B)) (mem_powerset.mpr (filter_subset _ _))
    (under y p (B \ A)) (mem_powerset.mpr (filter_subset _ _)) (by omega) (by omega)
  have matchMem (i : ℕ) (hi : i ∈ (A \ B) ∪ (B \ A)) :
      i ∈ under y p (A \ B) ∪ under y p (B \ A) ↔ y i < y p := by
    simp only [under,mem_union,mem_filter] at hi ⊢
    tauto
  rwa [matchMem s z.1,matchMem t z.2.1] at u

theorem other (b : inside y) (h : clear A y) (k : clear B y) (mp : p ∈ A ∩ B)
    (z : forced A B s t) : y p < y s ↔ y p < y t := by
  have ne (i) (m : i ∈ (A \ B) ∪ (B \ A)) : y i ≠ y p := by
    obtain ⟨a,d⟩ := mem_inter.mp mp
    have := Count38.bounds (h.1 a)
    rcases mem_union.mp m with r | r
    · obtain ⟨mi,n⟩ := mem_sdiff.mp r
      have v := h.2 _ mi _ a (by rintro rfl;contradiction)
      have := Count38.bounds (h.1 mi)
      unfold apart at v
      omega
    obtain ⟨mi,n⟩ := mem_sdiff.mp r
    have v := k.2 _ mi _ d (by rintro rfl;contradiction)
    have := Count38.bounds (k.1 mi)
    unfold apart at v
    omega
  have := ne s z.1
  have := ne t z.2.1
  have := same b h k mp z
  omega
end Pair38

namespace Pair38
open Finset Count38 Squares38 ShortLine38
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
variable {x y : Axis} {A B C E : Finset ℕ} {i j p q k s t : ℕ}


theorem opposite (h : clear A y) (a : s ∈ A) (b : t ∈ A) (n : s ≠ t)
    (r : y s < y t ↔ y t < y s) : False := by
  have sep0 := h.2 s a t b n
  have := Count38.bounds (h.1 a)
  have := Count38.bounds (h.1 b)
  unfold apart at sep0
  omega

def meets (x : Axis) (L : List (Finset ℕ)) : Prop :=
  ∀ A ∈ L, ∃ i < 138, A ⊆ cross x i

theorem atCut {L : List (Finset ℕ)} (h : sep x y) (z : meets x L) (m : A ∈ L) : clear A y := by
  obtain ⟨i,_,p⟩ := z A m
  exact ⟨Subset.trans p (subset x i),fun s a t b n => fit_at h i s (p a) t (p b) n⟩

namespace P1
def a0 : Finset ℕ := {17,19,31,34,37}
def a1 : Finset ℕ := {16,20,31,34,37}
def a2 : Finset ℕ := {16,20,28,34,37}
def a3 : Finset ℕ := {13,14,20,26,28,37}
def a4 : Finset ℕ := {14,21,26,28,36}
def a5 : Finset ℕ := {21,26,27,28,36}
def a6 : Finset ℕ := {22,23,27,30,36}
def pattern := [a0,a1,a2,a3,a4,a5,a6]
theorem avoid (b : inside y) (d : sep x y) : ¬ meets x pattern := by
  intro c
  have h0 : clear a0 y := atCut d c (by decide +kernel)
  have h1 : clear a1 y := atCut d c (by decide +kernel)
  have h2 : clear a2 y := atCut d c (by decide +kernel)
  have h3 : clear a3 y := atCut d c (by decide +kernel)
  have h4 : clear a4 y := atCut d c (by decide +kernel)
  have h5 : clear a5 y := atCut d c (by decide +kernel)
  have h6 : clear a6 y := atCut d c (by decide +kernel)
  apply opposite (s:=16) (t:=31) h1 (by decide) (by decide) (by decide)
  calc
    y 16 < y 31 ↔ y 20 < y 31 := same b h0 h1 (by decide +kernel) (by decide +kernel)
    _ ↔ y 20 < y 14 := other b h1 h3 (by decide +kernel) (by decide +kernel)
    _ ↔ y 21 < y 14 := same b h3 h4 (by decide +kernel) (by decide +kernel)
    _ ↔ y 21 < y 27 := other b h4 h5 (by decide +kernel) (by decide +kernel)
    _ ↔ y 28 < y 27 := same b h5 h6 (by decide +kernel) (by decide +kernel)
    _ ↔ y 28 < y 14 := other b h4 h5 (by decide +kernel) (by decide +kernel)
    _ ↔ y 28 < y 16 := other b h2 h3 (by decide +kernel) (by decide +kernel)
    _ ↔ y 31 < y 16 := same b h1 h2 (by decide +kernel) (by decide +kernel)
end P1
namespace P2
def a0 : Finset ℕ := {21,22,29,32,34}
def a1 : Finset ℕ := {8,11,22,29,32,34}
def a2 : Finset ℕ := {8,11,24,29,32,34}
def a3 : Finset ℕ := {11,17,18,24,32,34}
def a4 : Finset ℕ := {17,18,19,24,25,34}
def pattern := [a0,a1,a2,a3,a4]
theorem avoid (b : inside y) (d : sep x y) : ¬ meets x pattern := by
  intro c
  have h0 : clear a0 y := atCut d c (by decide +kernel)
  have h1 : clear a1 y := atCut d c (by decide +kernel)
  have h2 : clear a2 y := atCut d c (by decide +kernel)
  have h3 : clear a3 y := atCut d c (by decide +kernel)
  have h4 : clear a4 y := atCut d c (by decide +kernel)
  apply opposite (s:=8) (t:=32) h1 (by decide) (by decide) (by decide)
  calc
    y 8 < y 32 ↔ y 24 < y 32 := same b h0 h2 (by decide +kernel) (by decide +kernel)
    _ ↔ y 24 < y 11 := other b h3 h4 (by decide +kernel) (by decide +kernel)
    _ ↔ y 22 < y 11 := same b h1 h2 (by decide +kernel) (by decide +kernel)
    _ ↔ y 22 < y 8 := other b h0 h1 (by decide +kernel) (by decide +kernel)
    _ ↔ y 24 < y 8 := same b h1 h2 (by decide +kernel) (by decide +kernel)
    _ ↔ y 24 < y 29 := other b h2 h3 (by decide +kernel) (by decide +kernel)
    _ ↔ y 11 < y 29 := same b h0 h2 (by decide +kernel) (by decide +kernel)
    _ ↔ y 11 < y 17 := other b h2 h3 (by decide +kernel) (by decide +kernel)
    _ ↔ y 32 < y 17 := same b h3 h4 (by decide +kernel) (by decide +kernel)
    _ ↔ y 32 < y 8 := other b h2 h3 (by decide +kernel) (by decide +kernel)
end P2
namespace P3
def a0 : Finset ℕ := {23,25,29,30,31}
def a1 : Finset ℕ := {7,8,12,24,26,30,31}
def a2 : Finset ℕ := {8,12,24,26,31,36}
def a3 : Finset ℕ := {4,6,8,12,22,24,26,36}
def a4 : Finset ℕ := {6,8,16,22,24,26,36}
def pattern := [a0,a1,a2,a3,a4]
theorem avoid (b : inside y) (d : sep x y) : ¬ meets x pattern := by
  intro c
  have h0 : clear a0 y := atCut d c (by decide +kernel)
  have h1 : clear a1 y := atCut d c (by decide +kernel)
  have h2 : clear a2 y := atCut d c (by decide +kernel)
  have h3 : clear a3 y := atCut d c (by decide +kernel)
  have h4 : clear a4 y := atCut d c (by decide +kernel)
  apply opposite (s:=12) (t:=31) h1 (by decide) (by decide) (by decide)
  calc
    y 12 < y 31 ↔ y 36 < y 31 := same b h0 h2 (by decide +kernel) (by decide +kernel)
    _ ↔ y 36 < y 12 := other b h2 h4 (by decide +kernel) (by decide +kernel)
    _ ↔ y 31 < y 12 := same b h1 h3 (by decide +kernel) (by decide +kernel)
end P3
namespace P4
def a0 : Finset ℕ := {23,25,29,30,31}
def a1 : Finset ℕ := {6,7,25,29,30,31}
def a2 : Finset ℕ := {6,7,8,27,29,30,31}
def a3 : Finset ℕ := {7,8,27,30,31,34}
def a4 : Finset ℕ := {8,27,31,34,37}
def pattern := [a0,a1,a2,a3,a4]
theorem avoid (b : inside y) (d : sep x y) : ¬ meets x pattern := by
  intro c
  have h0 : clear a0 y := atCut d c (by decide +kernel)
  have h1 : clear a1 y := atCut d c (by decide +kernel)
  have h2 : clear a2 y := atCut d c (by decide +kernel)
  have h3 : clear a3 y := atCut d c (by decide +kernel)
  have h4 : clear a4 y := atCut d c (by decide +kernel)
  apply opposite (s:=6) (t:=25) h1 (by decide) (by decide) (by decide)
  calc
    y 6 < y 25 ↔ y 7 < y 25 := same b h0 h1 (by decide +kernel) (by decide +kernel)
    _ ↔ y 7 < y 27 := other b h1 h2 (by decide +kernel) (by decide +kernel)
    _ ↔ y 30 < y 27 := same b h3 h4 (by decide +kernel) (by decide +kernel)
    _ ↔ y 30 < y 34 := other b h0 h3 (by decide +kernel) (by decide +kernel)
    _ ↔ y 7 < y 34 := same b h3 h4 (by decide +kernel) (by decide +kernel)
    _ ↔ y 7 < y 29 := other b h2 h3 (by decide +kernel) (by decide +kernel)
    _ ↔ y 27 < y 29 := same b h0 h2 (by decide +kernel) (by decide +kernel)
    _ ↔ y 27 < y 6 := other b h2 h3 (by decide +kernel) (by decide +kernel)
    _ ↔ y 25 < y 6 := same b h1 h2 (by decide +kernel) (by decide +kernel)
end P4
namespace P5
def a0 : Finset ℕ := {29,35,36,38}
def a1 : Finset ℕ := {23,34,36,38}
def a2 : Finset ℕ := {12,23,31,34,38}
def a3 : Finset ℕ := {18,23,28,31,34}
def a4 : Finset ℕ := {18,27,28,31,34}
def pattern := [a0,a1,a2,a3,a4]
theorem avoid (b : inside y) (d : sep x y) : ¬ meets x pattern := by
  intro c
  have h0 : clear a0 y := atCut d c (by decide +kernel)
  have h1 : clear a1 y := atCut d c (by decide +kernel)
  have h2 : clear a2 y := atCut d c (by decide +kernel)
  have h3 : clear a3 y := atCut d c (by decide +kernel)
  have h4 : clear a4 y := atCut d c (by decide +kernel)
  apply opposite (s:=23) (t:=38) h1 (by decide) (by decide) (by decide)
  calc
    y 23 < y 38 ↔ y 29 < y 38 := same b h0 h1 (by decide +kernel) (by decide +kernel)
    _ ↔ y 31 < y 38 := same b h0 h2 (by decide +kernel) (by decide +kernel)
    _ ↔ y 31 < y 23 := other b h2 h4 (by decide +kernel) (by decide +kernel)
    _ ↔ y 38 < y 23 := same b h1 h3 (by decide +kernel) (by decide +kernel)
end P5
def templates := [P1.pattern,P2.pattern,P3.pattern,P4.pattern,P5.pattern]
theorem avoids (b : inside y) (h : sep x y) :
    ∀ L ∈ templates, ¬ meets x L := by
  intro L m
  simp only [templates,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact P1.avoid b h
  · exact P2.avoid b h
  · exact P3.avoid b h
  · exact P4.avoid b h
  · exact P5.avoid b h
end Pair38

namespace Pair38
open Finset Count38 Squares38 ShortLine38
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
variable {x y : Axis} {A B C E : Finset ℕ} {i j p q k s t : ℕ}
end Pair38

namespace Head38
open Count38 Finset Squares38 Pair38 ShortLine38
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
variable {x y z b : Axis} {i j k s t u : ℕ}

def clip (z : Axis) : Axis := fun s => if 4 ≤ s then min (z s) 61 else 0
def code (z : Axis) := record (clip z)
def le (v w : List ℕ) := ∀ s ∈ pieces, starts v s ≤ starts w s
def limits (z x b : Axis) := ∀ s ∈ pieces, z s ≤ x s ∧ x s ≤ b s

theorem clipBound (x : Axis) (s : ℕ) : clip x s ≤ x s := by
  unfold clip
  split
  · exact min_le_left _ _
  exact Nat.zero_le _

theorem read (x : Axis) (m : s ∈ pieces) : starts (code x) s = clip x s :=
  recordValue (clip x) s m

theorem cap (h : Layout x y) : ∀ k, load x k ≤ 138 :=
  capacity (fun i m => (h.inside i m).2) h.apart

def firstOK (z b : Axis) (K : ℕ) : Prop :=
  ∀ s ∈ pieces, b s = 138 ∨
    (z s ≤ b s ∧ b s < min K (z s+s) ∧
      mass z (min K (z s+s)) < need (min K (z s+s)) + (b s+1-z s)*s)
instance (z b : Axis) (K : ℕ) : Decidable (firstOK z b K) := by unfold firstOK; infer_instance

theorem firstBound (h : Layout x y) (l : ∀ i ∈ pieces, z i ≤ x i)
    (k138 : k ≤ 138) (m : s ∈ pieces) (lo : z s ≤ u) (top : u < k) (last : k ≤ z s+s)
    (test : mass z k < need k + (u+1-z s)*s) : x s ≤ u := by
  by_contra! bad
  have drop : (∑ i ∈ (Icc 2 38).erase s, min i (k-x i) * i) ≤
      ∑ i ∈ (Icc 2 38).erase s, min i (k-z i) * i := by
    refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
    have := l i (mem_of_mem_erase hi)
    omega
  have sum : mass x k + (u+1-z s)*s ≤ mass z k := by
    change s ∈ Icc 2 38 at m
    unfold mass
    rw [← sum_erase_add _ _ m, ← sum_erase_add _ (fun i => min i (k-z i)*i) m,add_assoc,
      ← Nat.add_mul]
    exact Nat.add_le_add drop (Nat.mul_le_mul_right _ (by omega))
  exact test.not_ge ((Nat.add_le_add_right (h.prefix_area k k138) _).trans sum)

theorem initialBounds (h : Layout x y) (l : ∀ i ∈ pieces, z i ≤ x i)
    (lim : k ≤ 138) (ok : firstOK z b k) : limits z x b := by
  intro s m
  refine ⟨l s m,?_⟩
  rcases ok s m with p|⟨o,r,v⟩
  · have a := (h.inside s m).1; omega
  exact firstBound h l ((min_le_left _ _).trans lim) m o r (min_le_right _ _) v

def forcedSet (z b : Axis) (s k : ℕ) :=
  (pieces.erase s).filter fun i => b i ≤ k ∧ k < z i+i
def push (z b : Axis) (s k : ℕ) :=
  s ∈ pieces ∧ b s ≤ k ∧ 138 < s + ∑ i ∈ forcedSet z b s k, i
instance (z b : Axis) (s k : ℕ) : Decidable (push z b s k) := by unfold push; infer_instance

theorem pushBound (h : Layout x y) (e : limits z x b)
    (ok : push z b s k) : x s ≤ k-s := by
  obtain ⟨m,v,w⟩ := ok
  by_contra! bad
  have upper := (e s m).2.trans v
  have incl : insert s (forcedSet z b s k) ⊆ active pieces x id k := by
    intro i a
    rcases mem_insert.mp a with rfl|t
    · exact mem_filter.mpr ⟨m,upper,by simp only [id];omega⟩
    obtain ⟨mt,l,r⟩ := mem_filter.mp t
    have p := mem_of_mem_erase mt
    have q := e i p
    exact mem_filter.mpr ⟨p,q.2.trans l,by simp only [id];omega⟩
  have bound : (∑ i ∈ insert s (forcedSet z b s k),i) ≤ load x k :=
    sum_le_sum_of_subset incl
  have no : s ∉ forcedSet z b s k :=
    fun p => (mem_erase.mp (mem_filter.mp p).1).1 rfl
  rw [sum_insert no] at bound
  exact w.not_ge (bound.trans (cap h k))

def finalOK (z b : Axis) (P : List (Finset ℕ)) (J : List ℕ) : Prop :=
  ∀ A ∈ P, ∃ j ∈ J, j < 61 ∧ ∀ s ∈ A, s ∈ pieces ∧ b s ≤ j ∧ j < z s+s
instance (z b : Axis) (P : List (Finset ℕ)) (J : List ℕ) :
    Decidable (finalOK z b P J) := by unfold finalOK;infer_instance

abbrev Calls := List (ℕ × ℕ)
def verify (z : Axis) (P : List (Finset ℕ)) (J : List ℕ) : Axis → Calls → Bool
  | b,[] => decide (finalOK z b P J)
  | b,(s,k)::l => decide (push z b s k) &&
      verify z P J (fun i => if i = s then k-s else b i) l

theorem sound {P : List (Finset ℕ)} {J : List ℕ} (h : Layout x y)
    (e : limits z x b) (l : Calls) (ok : verify z P J b l = true) : meets x P := by
  induction l generalizing b with
  | nil =>
    simp only [verify,decide_eq_true_eq] at ok
    intro A a
    obtain ⟨j,_,lt,f⟩ := ok A a
    refine ⟨j,by omega,?_⟩
    intro i m
    obtain ⟨mt,p,q⟩ := f i m
    have u := e i mt
    exact mem_filter.mpr ⟨mt,u.2.trans p,by simp only [id];omega⟩
  | cons a l ih =>
    obtain ⟨s,k⟩ := a
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    apply ih _ ok.2
    intro i m
    refine ⟨(e i m).1,?_⟩
    change x i ≤ if i = s then k-s else b i
    split
    next eq => subst i;exact pushBound h e ok.1
    exact (e i m).2

theorem impossible {P : List (Finset ℕ)} {J : List ℕ} {L : Calls}
    (h : Layout x y) (l : ∀ i ∈ pieces, z i ≤ x i)
    (m : P ∈ templates) (lim : k ≤ 138) (init : firstOK z b k)
    (ok : verify z P J b L = true) : False :=
  avoids (fun s a => (h.inside s a).2) h.apart P m
    (sound h (initialBounds h l lim init) L ok)
end Head38

namespace Head38
open Count38 Finset Squares38 Pair38
set_option maxHeartbeats 5400000
set_option maxRecDepth 16000
variable {x y : Axis}

def h1 : List ℕ := [0, 0, 61, 61, 61, 61, 61, 61, 61, 61, 61, 34, 33, 61, 17, 0, 61, 0, 19, 39, 60, 59, 61, 61, 34, 47, 31, 61, 60, 0, 61, 61, 0, 61, 37, 0, 61]
def b1 : Axis := starts [138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 34, 33, 138, 18, 1, 138, 1, 19, 39, 60, 59, 138, 138, 34, 47, 31, 138, 60, 0, 138, 138, 0, 138, 37, 0, 138]

theorem avoid1 (h : Layout x y) (l : ∀ s ∈ pieces, starts h1 s ≤ x s) : False :=
  impossible (P:=P1.pattern) (k:=61) (b:=b1) (J:=[0, 19, 31, 34, 39, 47, 60]) (L:=[(16, 33), (19, 19), (17, 17)])
    h l (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)


def h2 : List ℕ := [0, 0, 47, 61, 61, 61, 21, 61, 61, 21, 57, 57, 47, 46, 61, 29, 29, 32, 61, 0, 0, 51, 22, 32, 46, 61, 61, 0, 61, 61, 0, 61, 0, 34, 61, 61, 61]
def b2 : Axis := starts [138, 138, 138, 138, 138, 138, 24, 138, 138, 22, 138, 138, 138, 138, 138, 29, 29, 32, 138, 1, 1, 138, 22, 32, 138, 138, 138, 0, 138, 138, 0, 138, 0, 138, 138, 138, 138]

theorem avoid2 (h : Layout x y) (l : ∀ s ∈ pieces, starts h2 s ≤ x s) : False :=
  impossible (P:=P2.pattern) (k:=34) (b:=b2) (J:=[0, 21, 22, 29, 32]) (L:=[(8, 29), (11, 32), (22, 22), (21, 21)])
    h l (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)


def h3 : List ℕ := [0, 0, 31, 61, 31, 23, 29, 53, 61, 51, 23, 61, 37, 61, 35, 51, 61, 61, 61, 61, 31, 0, 29, 0, 25, 61, 51, 0, 0, 0, 61, 61, 61, 61, 30, 53, 61]
def b3 : Axis := starts [138, 138, 32, 138, 31, 23, 29, 138, 138, 138, 23, 138, 138, 138, 35, 138, 138, 138, 138, 138, 31, 1, 29, 0, 25, 138, 138, 0, 0, 0, 138, 138, 138, 138, 30, 138, 138]

theorem avoid3 (h : Layout x y) (l : ∀ s ∈ pieces, starts h3 s ≤ x s) : False :=
  impossible (P:=P3.pattern) (k:=36) (b:=b3) (J:=[0, 29, 30, 31, 35]) (L:=[(4, 35), (23, 23)])
    h l (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)


def h4 : List ℕ := [0, 0, 61, 61, 23, 23, 23, 61, 61, 61, 61, 61, 61, 61, 61, 50, 61, 31, 61, 31, 61, 0, 52, 0, 52, 25, 61, 0, 0, 0, 61, 61, 29, 61, 61, 30, 61]
def b4 : Axis := starts [138, 138, 138, 138, 26, 26, 25, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 1, 138, 0, 138, 25, 138, 0, 0, 0, 138, 138, 29, 138, 138, 30, 138]

theorem avoid4 (h : Layout x y) (l : ∀ s ∈ pieces, starts h4 s ≤ x s) : False :=
  impossible (P:=P4.pattern) (k:=31) (b:=b4) (J:=[0, 23, 25, 29, 30]) (L:=[(6, 29), (7, 30), (23, 23)])
    h l (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)


def h5 : List ℕ := [0, 0, 48, 61, 29, 61, 61, 61, 38, 61, 36, 61, 61, 61, 61, 61, 48, 61, 61, 61, 61, 29, 61, 61, 61, 52, 38, 0, 61, 36, 61, 61, 35, 0, 0, 61, 0]
def b5 : Axis := starts [138, 138, 138, 138, 33, 138, 138, 138, 39, 138, 37, 138, 138, 138, 138, 138, 49, 138, 138, 138, 138, 29, 138, 138, 138, 52, 38, 0, 138, 36, 138, 138, 35, 0, 0, 138, 0]

theorem avoid5 (h : Layout x y) (l : ∀ s ∈ pieces, starts h5 s ≤ x s) : False :=
  impossible (P:=P5.pattern) (k:=53) (b:=b5) (J:=[0, 35, 37, 49, 52]) (L:=[(6, 37)])
    h l (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)


def heads := [h1,h2,h3,h4,h5]
theorem excludes (h : Layout x y) {v : List ℕ} (m : v ∈ heads)
    (l : ∀ s ∈ pieces, starts v s ≤ x s) : False := by
  simp only [heads,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact avoid1 h l
  · exact avoid2 h l
  · exact avoid3 h l
  · exact avoid4 h l
  exact avoid5 h l
theorem checkedHeads : (Desk38.witnesses.map (fun w => code (starts w.1))).toFinset =
    heads.toFinset := by decide +kernel
theorem distinct : heads.toFinset.card = 5 := by decide +kernel

theorem qualified {v : List ℕ} (m : v ∈ heads) :
    ∃ z, Desk38.fits z ∧ v = code z := by
  have t := List.mem_toFinset.mpr m
  rw [←checkedHeads] at t
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp t)
  exact ⟨starts w.1,(Desk38.checkOK (List.all_eq_true.mp Desk38.checked _ mw)).2.1,rfl⟩

end Head38

namespace Head38
open Count38 Finset Squares38
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
variable {x y z : Axis} {s t i j k : ℕ} {v w : List ℕ}

def big := Icc 4 38
def high (h : Axis) (j : ℕ) := ∑ s ∈ active big h id j, s
def solid (h : Axis) :=
  (∀ s ∈ big, h s ≤ 61) ∧
  ∀ i : Fin 61, 135 ≤ high h i.val ∨
    ∀ s ∈ big, i.val < h s →
      ∃ k ∈ [i.val,i.val+1,i.val+2], k < h s ∧ 138 < high h k + s
instance (h : Axis) : Decidable (solid h) := by unfold solid;infer_instance

theorem solidHeads : ∀ v ∈ heads, solid (starts v) := by decide +kernel

theorem bigMem (m : s ∈ big) : s ∈ pieces := by
  have := mem_Icc.mp m
  exact mem_Icc.mpr ⟨by omega,this.2⟩

theorem refuse {h : Axis} (d : solid h) (m : s ∈ big) (lt : i < h s) :
    ∃ k, i ≤ k ∧ k < i+s ∧ k < h s ∧ 138 < high h k + s := by
  have sz := (mem_Icc.mp m).1
  have q := d.2 ⟨i,lt.trans_le (d.1 s m)⟩
  change 135 ≤ high h i ∨ ∀ r ∈ big, i < h r →
    ∃ k ∈ [i,i+1,i+2], k < h r ∧ 138 < high h k + r at q
  rcases q with q|q
  · exact ⟨i,le_rfl,by omega,lt,by omega⟩
  obtain ⟨k,a,g,l⟩ := q s m lt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  exact ⟨k,by omega,by omega,g,l⟩

theorem minimal {h : Axis} (d : solid h) (e : ∀ k < 61, load x k ≤ 138)
    (l : ∀ i ∈ big, clip x i ≤ h i) (s : ℕ) (m : s ∈ big) : clip x s = h s := by
  by_contra bad
  let A := big.filter fun r => x r < h r
  have sm := (mem_Icc.mp m).1
  have sa : s ∈ A := by
    have := l s m
    have := d.1 s m
    simp only [clip,if_pos sm] at *
    apply mem_filter.mpr
    exact ⟨m,by omega⟩
  obtain ⟨r,a,minEnd⟩ := exists_min_image A (fun i => x i+i) ⟨s,sa⟩
  obtain ⟨mr,lr⟩ := mem_filter.mp a
  obtain ⟨k,u,b,c,v⟩ := refuse d mr lr
  have kl := c.trans_le (d.1 r mr)
  have incl : insert r (active big h id k) ⊆ active pieces x id k := by
    intro i mi
    rcases mem_insert.mp mi with eq|q
    · subst i; exact mem_filter.mpr ⟨bigMem mr,u,b⟩
    obtain ⟨n,st,en⟩ := mem_filter.mp q
    change k < h i + i at en
    have p := l i n
    rw [clip,if_pos (mem_Icc.mp n).1] at p
    refine mem_filter.mpr ⟨bigMem n,by omega,?_⟩
    change k < x i+i
    by_cases small : x i < h i
    · exact b.trans_le (minEnd i (mem_filter.mpr ⟨n,small⟩))
    omega
  have miss : r ∉ active big h id k := fun n => c.not_ge (mem_filter.mp n).2.1
  have low : (∑ i ∈ insert r (active big h id k),i) ≤ load x k := sum_le_sum_of_subset incl
  rw [sum_insert miss,add_comm] at low
  exact v.not_ge (low.trans (e k kl))

theorem recordExt (h : ∀ s ∈ pieces, x s = y s) : record x = record y := by
  apply List.map_congr_left
  intro i mi
  have : i < 37 := List.mem_range.mp mi
  exact h (i+2) (mem_Icc.mpr ⟨by omega,by omega⟩)

theorem regular (x : Axis) : record (starts (code x)) = code x :=
  recordExt (fun _ m => read x m)

theorem least (m : v ∈ heads) (h : ∀ j < 61, load x j ≤ 138)
    (b : le (code x) v) : code x = v := by
  obtain ⟨z,_,rfl⟩ := qualified m
  have t := solidHeads _ m
  have l (s) (ms : s ∈ big) : clip x s ≤ starts (code z) s := by
    have r := b s (bigMem ms)
    rwa [read x (bigMem ms)] at r
  apply recordExt
  intro s ms
  by_cases u : 4 ≤ s
  · have q := minimal t h l s (mem_Icc.mpr ⟨u,(bounds ms).2⟩)
    rwa [read z ms] at q
  simp only [clip,if_neg u]

end Head38

namespace Head38
open Count38 Finset Squares38
set_option maxHeartbeats 750000
set_option maxRecDepth 4400
variable {v w r : List ℕ} {x y z : Axis}

def appears (v : List ℕ) := ∃ z, Desk38.fits z ∧ v = code z
def leastHead (v : List ℕ) := appears v ∧ ∀ w, appears w → le w v → w = v
def bound : Prop := ∀ S : Finset (List ℕ), (∀ v ∈ S, leastHead v) → S.card ≤ 5
def cover : Prop := ∀ z, Desk38.fits z → ∃ v ∈ heads, le v (code z)
def cost (v : List ℕ) := ∑ i ∈ pieces, starts v i

theorem transitive (a : le v w) (b : le w r) : le v r :=
  fun i m => (a i m).trans (b i m)

theorem unique (a : appears v) (b : appears w) (l : le v w) (e : cost w ≤ cost v) : v = w := by
  obtain ⟨x,_,rfl⟩ := a
  obtain ⟨y,_,rfl⟩ := b
  refine (regular x).symm.trans (Eq.trans ?_ (regular y))
  apply recordExt
  intro s m
  by_contra ne
  have lt := lt_of_le_of_ne (l s m) ne
  unfold cost at e
  exact (sum_lt_sum (fun t p => l t p) ⟨s,m,lt⟩).not_ge e

theorem below (a : appears v) : ∃ w, leastHead w ∧ le w v := by
  classical
  let P (n : ℕ) := ∃ w, appears w ∧ le w v ∧ cost w = n
  have ex : ∃ n, P n := ⟨cost v,v,a,fun _ _ => le_rfl,rfl⟩
  obtain ⟨w,b,l,e⟩ := Nat.find_spec ex
  refine ⟨w,⟨b,?_⟩,l⟩
  intro t g r
  apply unique g b r
  exact e.le.trans (Nat.find_min' ex (show P (cost t) from ⟨t,g,transitive r l,rfl⟩))

theorem five (m : v ∈ heads) : leastHead v := by
  refine ⟨qualified m,?_⟩
  rintro _ ⟨x,g,rfl⟩ l
  exact least m (fun j hj => g.2.1 j (hj.trans (by decide : 61 < 138))) l

theorem ceiling (p : bound) (m : leastHead v) : v ∈ heads := by
  by_contra bad
  have n : v ∉ heads.toFinset := fun a => bad (List.mem_toFinset.mp a)
  have b := p (insert v heads.toFinset) (by
    intro w mw
    rcases mem_insert.mp mw with rfl|t
    · exact m
    exact five (List.mem_toFinset.mp t))
  rw [card_insert_of_notMem n,distinct] at b
  omega

theorem criterion : cover ↔ bound := by
  constructor
  · intro h S a
    have r : S ⊆ heads.toFinset := by
      intro v m
      have g := a v m
      obtain ⟨z,b,rfl⟩ := g.1
      obtain ⟨w,t,l⟩ := h z b
      exact List.mem_toFinset.mpr ((g.2 w (qualified t) l) ▸ t)
    exact (card_le_card r).trans distinct.le
  intro p z hz
  obtain ⟨w,a,l⟩ := below (v:=code z) ⟨z,hz,rfl⟩
  exact ⟨w,ceiling p a,l⟩

theorem covered (h : Desk38.Cover) : cover := by
  intro z hz
  have r := List.mem_toFinset.mpr (h z hz)
  rw [←Desk38.rows] at r
  obtain ⟨w,m,e⟩ := List.mem_map.mp (List.mem_toFinset.mp r)
  have f : code z ∈ heads.toFinset := by
    rw [←checkedHeads]
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨w,m,?_⟩
    rw [e]
    apply recordExt
    intro s p
    rw [clip,clip,recordValue z s p]
  exact ⟨code z,List.mem_toFinset.mp f,fun _ _ => le_rfl⟩

theorem fresh (h : Size139.packs 138) : ∃ v, leastHead v ∧ v ∉ heads := by
  obtain ⟨x,y,e,f⟩ := reduction h
  obtain ⟨z,g,l⟩ := Desk38.project e f
  obtain ⟨v,a,b⟩ := below (v:=code z) ⟨z,g,rfl⟩
  refine ⟨v,a,?_⟩
  intro m
  apply excludes f m
  intro s ms
  have t := b s ms
  rw [read z ms] at t
  exact t.trans ((clipBound z _).trans (l s ms))

theorem lower (h : Size139.packs 138) : ∃ S : Finset (List ℕ),
    S.card = 6 ∧ ∀ v ∈ S, leastHead v := by
  obtain ⟨v,a,m⟩ := fresh h
  refine ⟨insert v heads.toFinset,?_,?_⟩
  · rw [card_insert_of_notMem (fun n => m (List.mem_toFinset.mp n)),distinct]
  intro w mw
  rcases mem_insert.mp mw with rfl|t
  · exact a
  exact five (List.mem_toFinset.mp t)

theorem negative (p : bound) : ¬ Size139.packs 138 := by
  intro h
  obtain ⟨v,a,m⟩ := fresh h
  exact m (ceiling p a)

theorem exactSize (p : bound) (W : ℝ) : Size139.packs W ↔ 139 ≤ W :=
  Size139.exactSize (negative p) W

end Head38

#print axioms Size139.solution
#print axioms Count38.reduction
#print axioms Desk38.project
#print axioms Desk38.checked
#print axioms Desk38.lower
#print axioms Pair38.same
#print axioms Pair38.other
#print axioms Pair38.avoids
#print axioms Head38.firstBound
#print axioms Head38.initialBounds
#print axioms Head38.pushBound
#print axioms Head38.sound
#print axioms Head38.impossible
#print axioms Head38.avoid1
#print axioms Head38.avoid2
#print axioms Head38.avoid3
#print axioms Head38.avoid4
#print axioms Head38.avoid5
#print axioms Head38.excludes
#print axioms Head38.checkedHeads
#print axioms Head38.distinct
#print axioms Head38.qualified
#print axioms Head38.solidHeads
#print axioms Head38.refuse
#print axioms Head38.minimal
#print axioms Head38.least
#print axioms Head38.unique
#print axioms Head38.below
#print axioms Head38.five
#print axioms Head38.ceiling
#print axioms Head38.criterion
#print axioms Head38.covered
#print axioms Head38.fresh
#print axioms Head38.lower
#print axioms Head38.negative
#print axioms Head38.exactSize
