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

/- MSE 2049089, axis-parallel squares, boundary contact allowed.
   All decimal and hexadecimal data in this file are kernel checked.
   Desk38.omitted and Desk38.lower reduce a hypothetical packing in
   138 to an additional compressed row. Desk38.iffTen proves that the
   two explicit finite classification statements are equivalent.
   Neither the cardinality upper bound nor coverage is proved here.
   Lean 4.33.1 and Mathlib. -/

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

/- Additional results for MSE 2049089. The first part reproduces the
   projection lemmas in Desk38. Local38.iffLocal and Delay38.dominates
   prove necessary conditions with local tests. Delay38.transfer
   implies the previous coverage statement from FreeCover. The direct
   splitCover theorem instead uses the original rigid schedules.
   structureOf and atHalf analyze every additional left compression.
   Border38.rangeOf and costOfChange sharpen the initial minimum.
   Border38.criterion splits full coverage into noRare and reduced.
   No theorem here infers an upper bound on the search output without
   an explicit hypothesis. Use Lean 4.33.1 with Mathlib. -/

/- Local movement bounds for a normalized horizontal projection.
   Only sides 2 through 5 can fit an entire earlier empty run.
   A fixed chain can have at most one member free to move left. -/
namespace Local38
open Count38 Desk38 Squares38 Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {z : Axis} {s t a u v k n : ℕ} {B : Finset ℕ}

def holes (z : Axis) (n : ℕ) := ∑ i ∈ range n, (138-load z i)

def Room (z : Axis) : Prop :=
  inside z ∧ (∀ i < 138, load z i ≤ 138) ∧ 9509 ≤ mass z 69

theorem account (r : Room z) (hn : n ≤ 138) : holes z n + mass z n = n*138 := by
  unfold holes
  rw [← area, ← sum_add_distrib]
  calc
    _ = ∑ _i ∈ range n, 138 := by
      refine sum_congr rfl fun i mi => ?_
      exact Nat.sub_add_cancel (r.2.1 i ((mem_range.mp mi).trans_le hn))
    _ = _ := by simp

theorem budget (r : Room z) : holes z 69 ≤ 13 ∧ holes z 138 = 26 := by
  have eq := account r (show 138 ≤ 138 from le_rfl)
  rw [total r.1] at eq
  have e := account r (show 69 ≤ 138 by decide)
  have := r.2.2
  omega

theorem grow (z : Axis) (h : k ≤ n) : holes z k ≤ holes z n :=
  sum_le_sum_of_subset (range_mono h)

theorem succ (z : Axis) (k : ℕ) : holes z (k+1) = holes z k + (138-load z k) := by
  unfold holes
  rw [sum_range_succ]

theorem cost (z : Axis) (h : k < n) (p : load z k+s ≤ 138) :
    holes z k+s ≤ holes z n := by
  have q := grow z (show k+1 ≤ n by omega)
  rw [succ] at q
  omega

theorem wide (r : Room z) (h : k < 138) (p : load z k+s ≤ 138) (big : 14 ≤ s) :
    69 ≤ k ∧ holes z 69 + s ≤ 26 := by
  obtain ⟨f,e⟩ := budget r
  have l : 69 ≤ k := by
    by_contra! j
    have := cost z j p
    omega
  have := cost z h p
  have := grow z l
  exact ⟨l,by omega⟩

theorem unique (r : Room z) (ku : u < 138) (kv : v < 138)
    (a1 : load z u+14 ≤ 138) (a2 : load z v+14 ≤ 138) : u = v := by
  have e := (budget r).2
  rcases lt_trichotomy u v with lt|eq|gt
  · have := cost z lt a1
    have := cost z kv a2
    omega
  · exact eq
  have := cost z gt a2
  have := cost z ku a1
  omega

theorem square (r : Room z) (hi : v+s ≤ 138)
    (openRun : ∀ i, v ≤ i → i < v+s → load z i+s ≤ 138) :
    s ≤ 5 := by
  have q : s*s ≤ holes z 138 := by
    calc
      s*s = ∑ _i ∈ Ico v (v+s), s := by simp [Nat.card_Ico]
      _ ≤ ∑ i ∈ Ico v (v+s), (138 - load z i) := by
        refine sum_le_sum fun i mi => ?_
        have := openRun i (mem_Ico.mp mi).1 (mem_Ico.mp mi).2
        omega
      _ ≤ holes z 138 := by
        apply sum_le_sum_of_subset
        intro i m
        exact mem_range.mpr ((mem_Ico.mp m).2.trans_le hi)
  by_contra! d
  have h := Nat.mul_le_mul (show 6 ≤ s by omega) (show 6 ≤ s by omega)
  have := (budget r).2
  omega

def one (z : Axis) (s : ℕ) : Prop :=
  z s = 0 ∨ 138 < load z (z s-1)+s

def shortTest (z : Axis) (s : ℕ) : Prop :=
  one z s ∧ (s ≤ 5 → ∀ v, v+s ≤ z s →
    ∃ i, v ≤ i ∧ i < v+s ∧ 138 < load z i+s)

theorem test (r : Room z) (m : s ∈ pieces) : blocked z s ↔ shortTest z s := by
  have b := r.1 s m
  have p := bounds m
  constructor
  · intro ok
    constructor
    · by_cases e : z s = 0
      · exact .inl e
      obtain ⟨i,l,h,q⟩ := ok (z s-1) (by omega)
      have eq : i = z s-1 := by omega
      exact .inr (eq ▸ q)
    intro _ v l
    obtain ⟨i,x,y,q⟩ := ok v (by omega)
    exact ⟨i,x,by omega,q⟩
  rintro ⟨j,u⟩ v h
  by_cases e : v+s ≤ z s
  · by_cases sm : s ≤ 5
    · obtain ⟨i,d,f,g⟩ := u sm v e
      exact ⟨i,d,by omega,g⟩
    by_contra! no
    apply sm
    exact square r (by omega : v+s ≤ 138) (fun i l t => no i l (by omega))
  exact ⟨z s-1,by omega,by omega,j.resolve_left (by omega)⟩

theorem adjacent (r : Room z) (m : s ∈ pieces) (big : 6 ≤ s) :
    blocked z s ↔ one z s := by
  rw [test r m]
  exact ⟨fun h => h.1,fun h => ⟨h,fun q => by omega⟩⟩

theorem single (r : Room z) (m : s ∈ pieces) (big : 14 ≤ s)
    (vlt : v < z s) (fit : ∀ i, v ≤ i → i < min (v+s) (z s) → load z i+s ≤ 138) :
    v+1 = z s ∧ 69 ≤ v ∧ holes z 69+s ≤ 26 := by
  have h := r.1 s m
  have p := fit v le_rfl (by omega)
  have e : v+1 = z s := by
    by_contra ne
    have q := fit (v+1) (by omega) (by omega)
    have u := unique r (show v < 138 by omega) (show v+1 < 138 by omega)
      (by omega) (by omega)
    omega
  exact ⟨e,wide r (by omega) p big⟩

end Local38

namespace Local38
open Count38 Desk38 Squares38 Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
variable {z : Axis} {s t a u v k n : ℕ} {B : Finset ℕ}

theorem room (h : fits z) : Room z := ⟨h.1,h.2.1,h.2.2.1⟩

theorem exception (r : Room z) (w : shape a B z)
    (f : ∀ i ∈ pieces, i ∉ B → blocked z i)
    (m : s ∈ pieces) (l : ¬ blocked z s) :
    s ∈ B ∧ 14 ≤ a ∧ a < s ∧ 70 ≤ z s ∧ holes z 69+s ≤ 26 ∧
    load z (z s-1)+s ≤ 138 := by
  have b : s ∈ B := Classical.byContradiction fun n => l (f s m n)
  rcases w with ⟨_,rfl⟩|⟨big,_,lt,_⟩
  · simp at b
  have gt := lt s b
  have d : ¬ one z s := fun h => l ((adjacent r m (by omega)).mpr h)
  unfold one at d
  push Not at d
  have k := r.1 s m
  have u := wide r (k:=z s-1) (by omega) d.2 (by omega)
  exact ⟨b,big,gt,by omega,u.2,d.2⟩

theorem atMostOne (h : fits z) (ms : s ∈ pieces) (mt : t ∈ pieces)
    (p : ¬ blocked z s) (q : ¬ blocked z t) : s = t := by
  obtain ⟨a,_,_,B,w,f⟩ := h.2.2.2.2
  obtain ⟨b,l,u,i,_,g⟩ := exception (room h) w f ms p
  obtain ⟨c,_,v,j,_,k⟩ := exception (room h) w f mt q
  have xs := h.1 s ms
  have xt := h.1 t mt
  have r := unique (room h) (show z s-1 < 138 by omega) (show z t-1 < 138 by omega)
    (by omega) (by omega)
  rcases w with ⟨small,_⟩|⟨_,_,_,chain⟩
  · omega
  have oneB := chain (z s) (by omega)
  have a1 : s ∈ active B z id (z s) :=
    mem_filter.mpr ⟨b,le_rfl,by simp only [id];omega⟩
  have a2 : t ∈ active B z id (z s) :=
    mem_filter.mpr ⟨c,by omega,by simp only [id];omega⟩
  exact card_le_one.mp oneB.le s a1 t a2

def simple (z : Axis) : Prop := ∀ s ∈ pieces, shortTest z s

def late (a : ℕ) (B : Finset ℕ) (z : Axis) : Prop :=
  ∃ s ∈ B, 14 ≤ a ∧ a < s ∧ s ≤ 26 ∧ 70 ≤ z s ∧ holes z 69+s ≤ 26 ∧
    load z (z s-1)+s ≤ 138 ∧
    ∀ t ∈ pieces, t ≠ s → shortTest z t

theorem casesOf (h : fits z) (w : shape a B z)
    (f : ∀ s ∈ pieces, s ∉ B → blocked z s) : simple z ∨ late a B z := by
  by_cases ok : simple z
  · exact .inl ok
  unfold simple at ok
  push Not at ok
  obtain ⟨s,ms,ns⟩ := ok
  have bad : ¬ blocked z s := fun q => ns ((test (room h) ms).mp q)
  obtain ⟨mb,la,lt,t,g,u⟩ := exception (room h) w f ms bad
  refine .inr ⟨s,mb,la,lt,by omega,t,g,u,?_⟩
  intro j mj ne
  apply (test (room h) mj).mp
  by_contra d
  exact ne (atMostOne h mj ms d bad)

def localForm (z : Axis) : Prop :=
  Room z ∧ ending z ∧ ∃ a ∈ wall z, (∀ s ∈ wall z, a ≤ s) ∧
    ∃ B, shape a B z ∧ (simple z ∨ late a B z)

theorem iffLocal : fits z ↔ localForm z := by
  constructor
  · intro h
    obtain ⟨a,ma,la,B,w,f⟩ := h.2.2.2.2
    exact ⟨room h,h.2.2.2.1,a,ma,la,B,w,casesOf h w f⟩
  rintro ⟨r,e,a,ma,la,B,w,k⟩
  refine ⟨r.1,r.2.1,r.2.2,e,a,ma,la,B,w,?_⟩
  intro s ms ns
  apply (test r ms).mpr
  rcases k with ok|⟨t,mt,_,_,_,_,_,_,rest⟩
  · exact ok s ms
  exact rest s ms (fun eq => ns (eq.symm ▸ mt))

theorem cutoff (h : fits z) (m : ∀ a ∈ wall z, 26 ≤ holes z 69+a) :
    simple z := by
  obtain ⟨a,ma,_,B,w,f⟩ := h.2.2.2.2
  rcases casesOf h w f with p|⟨s,_,_,l,_,_,u,_⟩
  · exact p
  have := m a ma
  omega

theorem necessary (h : Size139.packs 138) :
    ∃ z, localForm z ∧ record z ∉ vectors := by
  obtain ⟨z,g,l⟩ := omitted h
  exact ⟨z,iffLocal.mp g,l⟩

end Local38

/- The actual and the earlier horizontal placements have small cumulative
   losses. An interval has not been moved by this lemma. -/
namespace Delay38
open Count38 Desk38 Squares38 Local38 Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
variable {z x : Axis} {s t k : ℕ}

def before (z x : Axis) : Prop := ∀ s ∈ pieces, z s ≤ x s

def loss (z x : Axis) (k s : ℕ) : ℕ :=
  (min s (k-z s) - min s (k-x s))*s

def moved (z x : Axis) := pieces.filter (fun s => 14 ≤ s ∧ z s < x s)

theorem ledger (rz : Room z) (rx : Room x) (l : before z x) (hk : k ≤ 138) :
    holes z k + (∑ s ∈ pieces, loss z x k s) = holes x k := by
  have eq : (∑ s ∈ pieces, loss z x k s) + mass x k = mass z k := by
    change (∑ s ∈ pieces, loss z x k s) + (∑ s ∈ pieces, min s (k-x s)*s) =
      ∑ s ∈ pieces, min s (k-z s)*s
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i mi => ?_
    have := l i mi
    rw [loss,← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have := account rx hk
  have := account rz hk
  omega

theorem limit (rz : Room z) (rx : Room x) (l : before z x) (ms : s ∈ pieces)
    (hk : k ≤ 138) : holes z k + loss z x k s ≤ holes x k := by
  have h : loss z x k s ≤ ∑ i ∈ pieces, loss z x k i :=
    single_le_sum (f:=loss z x k) (fun _ _ => Nat.zero_le _) ms
  rw [← ledger rz rx l hk]
  omega

theorem startLoss (rz : Room z) (rx : Room x) (l : before z x) (ms : s ∈ pieces) :
    holes z (x s) + min s (x s-z s)*s ≤ holes x (x s) := by
  have b := rx.1 s ms
  have h := limit rz rx l ms (show x s ≤ 138 by omega)
  simpa only [loss,Nat.sub_self,min_zero,Nat.sub_zero] using h

theorem scalar (rz : Room z) (rx : Room x) (l : before z x)
    (ms : s ∈ pieces) (bs : 6 ≤ s) :
    holes z (x s) + (x s-z s)*s ≤ holes x (x s) := by
  have h := startLoss rz rx l ms
  have b := rx.1 s ms
  have q := grow x (show x s ≤ 138 by omega)
  have e := (budget rx).2
  have h1 : x s-z s ≤ s := by
    by_contra! n
    rw [min_eq_left n.le] at h
    have := Nat.mul_le_mul bs bs
    omega
  rwa [min_eq_right h1] at h

theorem unit (rz : Room z) (rx : Room x) (l : before z x) (m : s ∈ moved z x) :
    69 ≤ z s ∧ x s = z s+1 ∧ z s+s ≤ 137 ∧ s ≤ 26 := by
  obtain ⟨ms,bs,p⟩ := mem_filter.mp m
  have h := scalar rz rx l ms (by omega)
  have b := rx.1 s ms
  have q := grow x (show x s ≤ 138 by omega)
  have e := (budget rx).2
  have d : x s-z s = 1 := by
    by_contra n
    have u := Nat.mul_le_mul (show 2 ≤ x s-z s by omega) bs
    omega
  rw [d,one_mul] at h
  have r : 69 ≤ z s := by
    by_contra! u
    have := grow x (show x s ≤ 69 by omega)
    have := (budget rx).1
    omega
  omega

theorem point (rz : Room z) (rx : Room x) (l : before z x) (m : s ∈ moved z x)
    (left : z s ≤ k) (right : k < z s+s) :
    loss z x (k+1) s = s := by
  have := unit rz rx l m
  unfold loss
  rw [show min s (k+1-z s) - min s (k+1-x s) = 1 by omega,one_mul]

theorem window (rz : Room z) (rx : Room x) (l : before z x) (m : s ∈ moved z x) :
    holes z (z s+s) + s ≤ 26 := by
  obtain ⟨ms,bs,p⟩ := mem_filter.mp m
  have := unit rz rx l m
  have u := point (k:=z s+s-1) rz rx l m (by omega) (by omega)
  rw [show z s+s-1+1 = z s+s by omega] at u
  have h := limit rz rx l ms (show z s+s ≤ 138 by omega)
  rw [u] at h
  have := grow x (show z s+s ≤ 138 by omega)
  have := (budget rx).2
  omega

theorem noOverlap (rz : Room z) (rx : Room x) (l : before z x)
    (ms : s ∈ moved z x) (mt : t ∈ moved z x) (ds : s ≠ t) :
    z s+s ≤ z t ∨ z t+t ≤ z s := by
  by_contra! h
  obtain ⟨ps,bs,_⟩ := mem_filter.mp ms
  obtain ⟨pt,bt,_⟩ := mem_filter.mp mt
  let k := max (z s) (z t)
  have fs := point (k:=k) rz rx l ms (le_max_left _ _) (by unfold k;omega)
  have ft := point (k:=k) rz rx l mt (le_max_right _ _) (by unfold k;omega)
  have sub : ({s,t} : Finset ℕ) ⊆ pieces := by
    intro i mi
    simp only [mem_insert,mem_singleton] at mi
    rcases mi with rfl|rfl
    · exact ps
    exact pt
  have c : (∑ i ∈ ({s,t} : Finset ℕ), loss z x (k+1) i) ≤
      ∑ i ∈ pieces, loss z x (k+1) i := sum_le_sum_of_subset sub
  rw [sum_insert (by simp [ds]),sum_singleton,fs,ft] at c
  have u := rz.1 s ps
  have u' := rz.1 t pt
  have m : k+1 ≤ 138 := by unfold k;omega
  have := ledger rz rx l m
  have := grow x m
  have := (budget rx).2
  omega

theorem length (rz : Room z) (rx : Room x) (l : before z x) :
    (∑ s ∈ moved z x, s) ≤ 68 := by
  let M := moved z x
  have card (i : ℕ) : (active M z id i).card ≤ if 69 ≤ i ∧ i < 137 then 1 else 0 := by
    split
    · apply card_le_one.mpr
      intro s ms t mt
      obtain ⟨ps,ls,rs⟩ := mem_filter.mp ms
      obtain ⟨pt,lt,rt⟩ := mem_filter.mp mt
      by_contra ne
      have := noOverlap rz rx l ps pt ne
      simp only [id] at rs rt
      omega
    next bad =>
      have eq : active M z id i = ∅ := by
        apply eq_empty_of_forall_notMem
        intro s ms
        obtain ⟨ps,ls,rs⟩ := mem_filter.mp ms
        have := unit rz rx l ps
        simp only [id] at rs
        omega
      simp [eq]
  calc
    (∑ s ∈ moved z x, s) = ∑ i ∈ range 138, (active M z id i).card :=
      (Squares38.count (S:=M) (s:=id) (x:=z) (W:=138)
        (fun s m => rz.1 s (mem_filter.mp m).1)).symm
    _ ≤ ∑ i ∈ range 138, (if 69 ≤ i ∧ i < 137 then 1 else (0:ℕ)) :=
      sum_le_sum fun i _ => card i
    _ = 68 := by decide +kernel

theorem four (rz : Room z) (rx : Room x) (l : before z x) :
    (moved z x).card ≤ 4 := by
  have h : ∑ _s ∈ moved z x, 14 ≤ ∑ s ∈ moved z x, s :=
    sum_le_sum fun _ m => (mem_filter.mp m).2.1
  rw [sum_const,smul_eq_mul] at h
  have := length rz rx l
  omega

end Delay38

namespace Delay38
open Count38 Desk38 Squares38 Local38 Finset
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000
variable {x y z : Axis} {s t i j a b k : ℕ} {B : Finset ℕ}

def fix (z : Axis) (D : Finset ℕ) : Axis := fun i => z i + if i ∈ D then 1 else 0

def repair (z : Axis) (a : ℕ) (B D : Finset ℕ) : Prop :=
  shape a B (fix z D) ∧ D ⊆ B ∧ D.card ≤ 4 ∧ (∑ s ∈ D, s) ≤ 68 ∧
  (∀ s ∈ D, 69 ≤ z s ∧ z s+s ≤ 137 ∧ holes z (z s+s) + s ≤ 26) ∧
  (∀ s ∈ D, ∀ t ∈ D, s ≠ t → z s+s ≤ z t ∨ z t+t ≤ z s)

def free (z : Axis) : Prop := Room z ∧ ending z ∧ simple z ∧
    ∃ a ∈ wall z, (∀ i ∈ wall z, a ≤ i) ∧ ∃ B D, repair z a B D

theorem zeroRepair (st : shape a B z) : repair z a B ∅ := by
  have f : fix z ∅ = z := by ext i; simp [fix]
  simp [repair, f, st]

theorem exactRepair (rx : Room x) (rz : Room z) (l : before z x)
    (st : shape a B x) (le : b ≤ a) (big : 13 < b) :
    repair z b B (B ∩ moved z x) := by
  have sub : B ∩ moved z x ⊆ moved z x := inter_subset_right
  rcases st with ⟨old,_⟩|⟨_,bs,above,chain⟩
  · omega
  have eq (s) (m : s ∈ B) : fix z (B ∩ moved z x) s = x s := by
    have ms := bs m
    have lower := above s m
    have ll := l s ms
    by_cases e : z s = x s
    · have n : s ∉ B ∩ moved z x := by
        intro u
        have := (mem_filter.mp (sub u)).2.2
        omega
      simp [fix,n,e]
    have q : s ∈ moved z x := mem_filter.mpr ⟨ms,by omega,by omega⟩
    have := (unit rz rx l q).2.1
    simp only [fix,if_pos (mem_inter.mpr ⟨m,q⟩ : s ∈ B ∩ moved z x)]
    omega
  have sh : shape b B (fix z (B ∩ moved z x)) := by
    refine .inr ⟨big,bs,fun i mi => le.trans_lt (above i mi),?_⟩
    intro k hk
    have u : active B (fix z (B ∩ moved z x)) id k = active B x id k := by
      apply filter_congr
      intro s ms
      rw [eq s ms]
    rw [u,chain k hk]
  refine ⟨sh,inter_subset_left,(card_le_card sub).trans (four rz rx l),
    (sum_le_sum_of_subset sub).trans (length rz rx l),?_,?_⟩
  · intro s m
    have q := unit rz rx l (sub m)
    exact ⟨q.1,q.2.2.1,window rz rx l (sub m)⟩
  exact fun s ms t mt ne => noOverlap rz rx l (sub ms) (sub mt) ne

theorem allCap (rx : Room x) : ∀ k, load x k ≤ 138 := by
  intro k
  by_cases lt : k < 138
  · exact rx.2.1 k lt
  have h : active pieces x id k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s ms
    obtain ⟨p,_,d⟩ := mem_filter.mp ms
    have := rx.1 s p
    simp only [id] at d
    omega
  simp [load,h]

theorem chooseFree (h : fits x) : ∃ z, free z ∧ before z x := by
  obtain ⟨a,ma,_,B,st,_⟩ := h.2.2.2.2
  have rx := room h
  obtain ⟨z,p,q⟩ := choose (allCap rx) ∅
  obtain ⟨bz,mz⟩ := half rx.1 rx.2.2 p
  have rz : Room z := ⟨bz,fun k _ => p.2.2 k,mz⟩
  have en := ends bz p.2.2 (a:=0) (.inl ⟨by decide,rfl⟩) q
  obtain ⟨b,mb,lb⟩ := first en
  have good : simple z := fun i mi => (test rz mi).mp (q i mi (by simp))
  refine ⟨z,⟨rz,en,good,b,mb,lb,?_⟩,p.1⟩
  by_cases small : b ≤ 13
  · exact ⟨∅,∅,zeroRepair (.inl ⟨small,rfl⟩)⟩
  obtain ⟨m,eq⟩ := mem_filter.mp ma
  have le := p.1 a m
  have ba := lb a (mem_filter.mpr ⟨m,by omega⟩)
  exact ⟨_,_,exactRepair rx rz p.1 st ba (by omega)⟩

theorem dominates (p : Size139.packs 138) :
    ∃ x y z, Layout x y ∧ free z ∧ before z x ∧ record z ∉ vectors := by
  obtain ⟨x,y,cx,l⟩ := reduction p
  obtain ⟨w,h,bw⟩ := project cx l
  obtain ⟨z,r,bz⟩ := chooseFree h
  have lo : before z x := fun s m => (bz s m).trans (bw s m)
  refine ⟨x,y,z,l,r,lo,?_⟩
  intro m
  obtain ⟨s,q,lt⟩ := escapes l _ m
  rw [recordValue z s q] at lt
  exact lt.not_ge (lo s q)

end Delay38

namespace Delay38
open Count38 Desk38 Squares38 Local38 Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
variable {x y z : Axis} {s t i j a b k : ℕ}

theorem equalWhenSimple (rx : Room x) (sx : simple x) (rz : Room z)
    (l : before z x) : record z = record x := by
  let D := pieces.filter (fun s => z s < x s)
  have nil : D = ∅ := by
    by_contra n
    obtain ⟨s,ms,minimal⟩ := exists_min_image D (fun i => z i+i) (nonempty_iff_ne_empty.mpr n)
    obtain ⟨m,u⟩ := mem_filter.mp ms
    have ok := (test rx m).mpr (sx s m)
    obtain ⟨k,left,right,over⟩ := ok (z s) u
    have sub : insert s (active pieces x id k) ⊆ active pieces z id k := by
      intro i mi
      rcases mem_insert.mp mi with eq|p
      · subst i
        exact mem_filter.mpr ⟨m,left,by simp only [id];omega⟩
      obtain ⟨hi,a1,a2⟩ := mem_filter.mp p
      have dl := l i hi
      have zf : k < z i+i := by
        by_cases e : z i < x i
        · have q : z s+s ≤ z i+i := minimal i (mem_filter.mpr ⟨hi,e⟩)
          omega
        simp only [id] at a2
        omega
      exact mem_filter.mpr ⟨hi,dl.trans a1,zf⟩
    have nh : s ∉ active pieces x id k := by
      intro bad
      have := (mem_filter.mp bad).2.1
      omega
    have g : (∑ i ∈ insert s (active pieces x id k), i) ≤ load z k :=
      sum_le_sum_of_subset sub
    rw [sum_insert nh] at g
    have := allCap rz k
    unfold load at *
    omega
  unfold record
  apply List.map_congr_left
  intro i mi
  have lt := List.mem_range.mp mi
  have m : i+2 ∈ pieces := mem_Icc.mpr ⟨by omega,by omega⟩
  have le := l (i+2) m
  by_contra ne
  have bad : i+2 ∈ D := mem_filter.mpr ⟨m,by omega⟩
  rw [nil] at bad
  exact notMem_empty _ bad

def secure (z : Axis) : Prop := ∀ s ∈ wall z, mass z 69 ≤ 9496+s

theorem inspect : ∀ v ∈ vectors, ∀ s ∈ pieces, starts v s = 0 →
    mass (starts v) 69 ≤ 9496+s := by decide +kernel

theorem locked (m : record z ∈ vectors) : secure z := by
  intro s ms
  obtain ⟨h,e⟩ := mem_filter.mp ms
  have eq : mass z 69 = mass (starts (record z)) 69 := by
    apply sum_congr rfl
    intro i mi
    rw [recordValue z i mi]
  rw [eq]
  exact inspect _ m s h ((recordValue z s h).trans e)

theorem secureAbove (l : before z x) (b : secure z) : secure x := by
  intro s ms
  obtain ⟨h,e⟩ := mem_filter.mp ms
  have q := l s h
  refine le_trans ?_ (b s (mem_filter.mpr ⟨h,by omega⟩))
  apply sum_le_sum
  intro t mt
  have := l t mt
  apply Nat.mul_le_mul_right
  omega

theorem secureTest (h : fits x) (b : secure x) : simple x := by
  apply cutoff h
  intro i mi
  have := b i mi
  have := account (room h) (show 69 ≤ 138 by decide)
  omega

theorem survives (h : fits x) (rz : Room z) (l : before z x)
    (m : record z ∈ vectors) : record x ∈ vectors := by
  have a := secureTest h (secureAbove l (locked m))
  rwa [← equalWhenSimple (room h) a rz l]

def FreeCover : Prop := ∀ z, free z → record z ∈ vectors

theorem transfer (c : FreeCover) : Cover := by
  intro x h
  obtain ⟨z,f,b⟩ := chooseFree h
  exact survives h f.1 b (c z f)

def low (z : Axis) : Prop := ∃ a ∈ wall z, 14 ≤ a ∧
  (∀ i ∈ wall z, a ≤ i) ∧ holes z 69+a ≤ 25

theorem smallFirst (r : free z) (q : ¬fits z) : low z := by
  obtain ⟨rz,en,simpleZ,a,ma,la,B,D,w,sub,_,_,time,_⟩ := r
  have notShape : ¬shape a B z := by
    intro h
    exact q ⟨rz.1,rz.2.1,rz.2.2,en,a,ma,la,B,h,
      fun s ms _ => (test rz ms).mpr (simpleZ s ms)⟩
  have non : D.Nonempty := by
    by_contra d
    have e := not_nonempty_iff_eq_empty.mp d
    have f : fix z D = z := by ext i;simp [fix,e]
    exact notShape (f ▸ w)
  obtain ⟨s,ms⟩ := non
  rcases w with ⟨small,emp⟩|⟨big,_,lt,_⟩
  · exact (notShape (.inl ⟨small,emp⟩)).elim
  have := lt s (sub ms)
  have ⟨u,_,v⟩ := time s ms
  have := grow z (show 69 ≤ z s+s by omega)
  exact ⟨a,ma,big,la,by omega⟩

theorem alternative (h : Size139.packs 138) :
    ∃ z, free z ∧ record z ∉ vectors ∧ (fits z ∨ low z) := by
  obtain ⟨x,y,z,_,f,_,m⟩ := dominates h
  exact ⟨z,f,m,or_iff_not_imp_left.mpr (smallFirst f)⟩

theorem minimumFree (c : FreeCover) (W : ℝ) : Size139.packs W ↔ 139 ≤ W :=
  minimum (transfer c) W

end Delay38

/- The first change made by releasing a fixed bottom chain. -/
namespace Delay38
open Count38 Desk38 Squares38 Local38 Finset
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000
variable {x z : Axis} {s t i j k a : ℕ} {B : Finset ℕ}

def changes (z x : Axis) := pieces.filter (fun t => z t < x t)

/-- A blocked job advanced in a feasible schedule needs a different,
strictly earlier finishing advance. Its new end is also before the old
start of the job being tested. -/
theorem earlier (rz : Room z) (l : before z x)
    (mt : t ∈ changes z x) (b : blocked x t) :
    ∃ s ∈ changes z x, z s+s < z t+t ∧ z s+s < x t := by
  obtain ⟨pt,lt⟩ := mem_filter.mp mt
  obtain ⟨k,left,right,high⟩ := b (z t) lt
  have need : ∃ s ∈ active pieces x id k, z s+s ≤ k := by
    by_contra! h
    have sub : insert t (active pieces x id k) ⊆ active pieces z id k := by
      intro i mi
      rcases mem_insert.mp mi with eq|p
      · subst i
        exact mem_filter.mpr ⟨pt,left,by simp only [id];omega⟩
      obtain ⟨hi,a1,_⟩ := mem_filter.mp p
      exact mem_filter.mpr ⟨hi,(l i hi).trans a1,h i p⟩
    have nh : t ∉ active pieces x id k := by
      intro bad
      have := (mem_filter.mp bad).2.1
      omega
    have g : (∑ i ∈ insert t (active pieces x id k), i) ≤ load z k :=
      sum_le_sum_of_subset sub
    rw [sum_insert nh] at g
    have := allCap rz k
    unfold load at *
    omega
  obtain ⟨s,ms,e⟩ := need
  obtain ⟨ps,_,r⟩ := mem_filter.mp ms
  simp only [id] at r
  exact ⟨s,mem_filter.mpr ⟨ps,by omega⟩,by omega,by omega⟩

theorem firstEnd (h : fits x) (rz : Room z) (l : before z x)
    (ne : (changes z x).Nonempty) :
    ∃ s ∈ changes z x, ¬ blocked x s ∧
      ∀ t ∈ changes z x, t ≠ s → z s+s < z t+t ∧ z s+s < x t := by
  obtain ⟨s,ms,minimal⟩ := exists_min_image (changes z x) (fun i => z i+i) ne
  have bad : ¬ blocked x s := by
    intro b
    obtain ⟨u,mu,e,_⟩ := earlier rz l ms b
    exact e.not_ge (minimal u mu)
  refine ⟨s,ms,bad,?_⟩
  intro t mt d
  have b : blocked x t := by
    by_contra n
    exact d (atMostOne h (mem_filter.mp mt).1 (mem_filter.mp ms).1 n bad)
  obtain ⟨u,mu,e,f⟩ := earlier rz l mt b
  exact ⟨lt_of_le_of_lt (minimal u mu) e,lt_of_le_of_lt (minimal u mu) f⟩

theorem startOfFirst (h : fits x) (rz : Room z) (l : before z x)
    (st : shape a B x) (fr : ∀ i ∈ pieces, i ∉ B → blocked x i)
    (m : s ∈ changes z x) (bad : ¬ blocked x s) :
    s ∈ B ∧ 14 ≤ a ∧ a < s ∧ 69 ≤ z s ∧ x s = z s+1 ∧
    holes x 69+s ≤ 26 ∧ load x (z s)+s ≤ 138 := by
  obtain ⟨ps,d⟩ := mem_filter.mp m
  obtain ⟨b,la,lt,_,u,w⟩ := exception (room h) st fr ps bad
  have big : s ∈ moved z x := mem_filter.mpr ⟨ps,by omega,d⟩
  obtain ⟨start,one,_,_⟩ := unit rz (room h) l big
  rw [show x s-1 = z s by omega] at w
  exact ⟨b,la,lt,start,one,u,w⟩

end Delay38

namespace Delay38
open Count38 Desk38 Squares38 Local38 Finset
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000
variable {x z : Axis} {s t i j k a : ℕ} {B : Finset ℕ}

theorem combined (rz : Room z) (rx : Room x) (l : before z x)
    (ms : s ∈ moved z x) (mt : t ∈ pieces) (ne : t ≠ s) :
    holes z (z s+s) + s + loss z x (z s+s) t ≤ 26 := by
  obtain ⟨ps,big,_⟩ := mem_filter.mp ms
  obtain ⟨_,_,ed,_⟩ := unit rz rx l ms
  let k := z s+s
  have hk : k ≤ 138 := by unfold k;omega
  have debit : loss z x k s = s := by
    have g := point (k:=k-1) rz rx l ms (by unfold k;omega) (by unfold k;omega)
    rwa [show k-1+1=k by unfold k;omega] at g
  have sub : ({s,t} : Finset ℕ) ⊆ pieces := by
    intro i mi
    simp only [mem_insert,mem_singleton] at mi
    rcases mi with rfl|rfl
    · exact ps
    exact mt
  have c : (∑ i ∈ ({s,t} : Finset ℕ), loss z x k i) ≤
      ∑ i ∈ pieces, loss z x k i := sum_le_sum_of_subset sub
  rw [sum_insert (by simp [ne.symm]),sum_singleton,debit] at c
  have := ledger rz rx l hk
  have := grow x hk
  have := (budget rx).2
  change holes z k + s + loss z x k t ≤ 26
  omega

theorem overlapCost (rz : Room z) (rx : Room x) (l : before z x)
    (ms : s ∈ moved z x) (mt : t ∈ pieces) (ne : t ≠ s)
    (d : z s+s < z t+t ∧ z s+s < x t) :
    holes z (z s+s)+s + (z s+s-z t)*t ≤ 26 := by
  have q := combined rz rx l ms mt ne
  rw [loss,show z s+s - x t = 0 by omega,min_zero,Nat.sub_zero,
    min_eq_right (by omega : z s+s-z t ≤ t)] at q
  exact q

theorem nearEnd (rz : Room z) (rx : Room x) (l : before z x)
    (ms : s ∈ moved z x) (bs : 15 ≤ s) (mt : t ∈ pieces) (ne : t ≠ s)
    (d : z s+s < z t+t ∧ z s+s < x t) :
    z s+s ≤ z t+2 ∧ (z t < z s+s → t ≤ 11) ∧
    (z t+1 < z s+s → 3 ≤ t ∧ t ≤ 5) := by
  have c := overlapCost rz rx l ms mt ne d
  refine ⟨?_,?_,?_⟩
  · by_contra! u
    have := Nat.mul_le_mul (show 3 ≤ z s+s-z t by omega) (show 4 ≤ t by omega)
    omega
  · intro u
    have := Nat.mul_le_mul (show 1 ≤ z s+s-z t by omega) (le_refl t)
    omega
  intro u
  have := Nat.mul_le_mul (show 2 ≤ z s+s-z t by omega) (le_refl t)
  omega

def laterChanges (z x : Axis) (s : ℕ) : Prop :=
  ∀ t ∈ changes z x, t ≠ s →
    z s+s < z t+t ∧ z s+s < x t ∧ 82 ≤ z t ∧ z s+s ≤ z t+2 ∧
    (z t < z s+s → t ≤ 11) ∧ (z t+1 < z s+s → 3 ≤ t ∧ t ≤ 5)

theorem structureOf (h : fits x) (rz : Room z) (l : before z x)
    (st : shape a B x) (fr : ∀ i ∈ pieces, i ∉ B → blocked x i)
    (ne : (changes z x).Nonempty) :
    ∃ s ∈ changes z x, s ∈ B ∧ 14 ≤ a ∧ a < s ∧ 69 ≤ z s ∧ x s = z s+1 ∧
      holes x 69+s ≤ 26 ∧ load x (z s)+s ≤ 138 ∧ laterChanges z x s := by
  obtain ⟨s,ms,bad,r⟩ := firstEnd h rz l ne
  obtain ⟨b,la,lt,lb,one,cap,sp⟩ := startOfFirst h rz l st fr ms bad
  refine ⟨s,ms,b,la,lt,lb,one,cap,sp,?_⟩
  intro t mt n
  have u := r t mt n
  obtain ⟨ps,e⟩ := mem_filter.mp ms
  have bs : s ∈ moved z x := mem_filter.mpr ⟨ps,by omega,e⟩
  have v := nearEnd rz (room h) l bs (by omega) (mem_filter.mp mt).1 n u
  exact ⟨u.1,u.2,by omega,v⟩

theorem firstHalf (h : fits x) (rz : Room z) (l : before z x)
    (mt : t ∈ pieces) : min 69 (z t) = min 69 (x t) := by
  have q := l t mt
  by_cases e : z t = x t
  · rw [e]
  have c : t ∈ changes z x := mem_filter.mpr ⟨mt,by omega⟩
  obtain ⟨a,_,_,B,st,fr⟩ := h.2.2.2.2
  obtain ⟨s,_,_,_,_,start,_,_,_,p⟩ := structureOf h rz l st fr ⟨t,c⟩
  by_cases n : t = s
  · subst s
    omega
  have := p t c n
  omega

theorem atHalf (h : fits x) (rz : Room z) (l : before z x) :
    holes z 69 = holes x 69 := by
  have eq : mass z 69 = mass x 69 := by
    apply sum_congr rfl
    intro t m
    have := firstHalf h rz l m
    rw [show 69-z t = 69-x t by omega]
  have := account rz (show 69 ≤ 138 by decide)
  have := account (room h) (show 69 ≤ 138 by decide)
  omega

end Delay38

namespace Delay38
open Count38 Desk38 Squares38 Local38 Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 12500
variable {x z : Axis} {s t i j k a : ℕ} {B : Finset ℕ}

/-- The exceptional case to test in the *original* rigid search. -/
def noLow : Prop := ∀ x, fits x → ¬low x
def simpleCover : Prop := ∀ x, fits x → simple x → record x ∈ vectors

theorem lowOfChange (h : fits x) (rz : Room z) (l : before z x)
    (m : (changes z x).Nonempty) : low x ∧ low z := by
  obtain ⟨a,ma,la,B,st,fr⟩ := h.2.2.2.2
  obtain ⟨s,_,_,big,lt,_,_,u,_⟩ := structureOf h rz l st fr m
  have same : wall z = wall x := by
    ext i
    by_cases p : i ∈ pieces
    · have := firstHalf h rz l p
      simp only [wall,mem_filter,p,true_and]
      omega
    simp [wall,p]
  have := atHalf h rz l
  refine ⟨⟨a,ma,big,la,by omega⟩,?_⟩
  unfold low
  rw [same]
  exact ⟨a,ma,big,la,by omega⟩

theorem sameOutside (h : fits x) (rz : Room z) (l : before z x) (n : ¬low x)
    (ms : s ∈ pieces) : z s = x s := by
  have u := l s ms
  by_contra ne
  exact n (lowOfChange h rz l ⟨s,mem_filter.mpr ⟨ms,by omega⟩⟩).1

theorem testOutside (h : fits x) (n : ¬low x) : simple x := by
  obtain ⟨a,ma,la,B,st,fr⟩ := h.2.2.2.2
  rcases casesOf h st fr with ok | ⟨s,_,big,lt,_,_,u,_⟩
  · exact ok
  exact (n ⟨a,ma,big,la,by omega⟩).elim

theorem knownHigh (h : fits x) (m : record x ∈ vectors) : ¬low x := by
  rintro ⟨a,ma,_,_,d⟩
  have := locked m a ma
  have := account (room h) (show 69 ≤ 138 by decide)
  omega

theorem splitCover : Cover ↔ noLow ∧ simpleCover := by
  constructor
  · intro c
    exact ⟨fun _ h => knownHigh h (c _ h),fun _ h _ => c _ h⟩
  rintro ⟨l,c⟩ x h
  exact c x h (testOutside h (l _ h))

theorem projected (p : Size139.packs 138) :
    ∃ x y w z, Layout x y ∧ fits w ∧ free z ∧ before z w ∧ before w x ∧
      (∀ t ∈ pieces, min 69 (z t) = min 69 (w t)) ∧ holes z 69 = holes w 69 ∧
      record w ∉ vectors ∧ record z ∉ vectors ∧
      ((∀ t ∈ pieces, z t = w t) ∨ (low w ∧ low z)) := by
  obtain ⟨x,y,cx,d⟩ := reduction p
  obtain ⟨w,h,l⟩ := project cx d
  obtain ⟨z,f,r⟩ := chooseFree h
  have no (u : Axis) (le : before u x) : record u ∉ vectors := by
    intro m
    obtain ⟨s,v,e⟩ := escapes d _ m
    rw [recordValue u s v] at e
    exact e.not_ge (le s v)
  refine ⟨x,y,w,z,d,h,f,r,l,fun t mt => firstHalf h f.1 r mt,atHalf h f.1 r,
    no w l,no z (fun t m => (r t m).trans (l t m)),?_⟩
  by_cases n : (changes z w).Nonempty
  · exact .inr (lowOfChange h f.1 r n)
  left
  intro t m
  have := r t m
  by_contra ne
  exact n ⟨t,mem_filter.mpr ⟨m,by omega⟩⟩

theorem minimumSplit (u : noLow) (v : simpleCover) (W : ℝ) :
    Size139.packs W ↔ 139 ≤ W := minimum (splitCover.mpr ⟨u,v⟩) W

end Delay38

namespace Border38
open Count38 Desk38 Squares38 Local38 Delay38 Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
variable {x z : Axis} {s t i j k a b : ℕ} {A B : Finset ℕ}

def rims (a b : ℕ) (A B : Finset ℕ) : Prop :=
  A ⊆ pieces ∧ B ⊆ pieces ∧ (∑ i ∈ A,i) = 138 ∧ (∑ i ∈ B,i) = 138 ∧
  A ∩ B = {b} ∧ a ∈ A ∧ (∀ i ∈ A, a ≤ i) ∧ (∀ i ∈ B, a < i)

theorem full (h : fits x) (big : ∀ s ∈ wall x, 14 ≤ s) :
    (∑ i ∈ wall x, i) = 138 := by
  have e := h.2.2.2.1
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
  have cap := allCap (room h) 0
  unfold load at cap
  rw [eq] at cap
  have low := prefixBound h.1 (allCap (room h)) h.2.2.1 14 (by decide)
  rw [A,show need 14 = 1919 by decide] at low
  omega

theorem pair (h : fits x) (ma : a ∈ wall x) (la : ∀ i ∈ wall x, a ≤ i)
    (big : 14 ≤ a) (st : shape a B x) : ∃ b, rims a b (wall x) B := by
  obtain ⟨_,sub,lt,ch⟩ := st.resolve_left (fun u => by omega)
  have total : (∑ i ∈ B, i) = 138 := by
    calc
      _ = ∑ k ∈ range 138, (active B x id k).card :=
        (Squares38.count (S:=B) (s:=id) (x:=x) (W:=138)
          (fun i mi => h.1 i (sub mi))).symm
      _ = ∑ _k ∈ range 138, 1 := sum_congr rfl fun _ n => ch _ (mem_range.mp n)
      _ = 138 := by simp
  have ix : wall x ∩ B = active B x id 0 := by
    ext i
    by_cases n : i ∈ B
    · have p := bounds (sub n)
      simp only [mem_inter,wall,mem_filter,active,id,sub n,n,true_and,and_true]
      omega
    simp [active,n]
  obtain ⟨c,ec⟩ := card_eq_one.mp (ch 0 (by decide))
  exact ⟨c,filter_subset _ _,sub,full h (fun i mi => big.trans (la i mi)),
    total,ix.trans ec,ma,la,lt⟩

theorem basic (p : rims a b A B) :
    a < b ∧ b ≤ 38 ∧ (∑ i ∈ A ∪ B, i) + b = 276 ∧
    (A ∪ B).card+1 = A.card+B.card ∧ A ∪ B ⊆ Icc a 38 := by
  obtain ⟨u,v,s1,s2,e,_,g,t⟩ := p
  have mb : b ∈ A ∩ B := by simp [e]
  have q := (mem_inter.mp mb).2
  have l : (∑ i ∈ A ∪ B, i) + (∑ i ∈ A ∩ B, i) = (∑ i ∈ A, i) + (∑ i ∈ B, i) := sum_union_inter
  have w := card_union_add_card_inter A B
  rw [e,sum_singleton,s1,s2] at l
  rw [e,card_singleton] at w
  refine ⟨t b q,(bounds (v q)).2,l,w,?_⟩
  intro i mi
  rcases mem_union.mp mi with m|m
  · exact mem_Icc.mpr ⟨g i m,(bounds (u m)).2⟩
  exact mem_Icc.mpr ⟨(t i m).le,(bounds (v m)).2⟩

theorem high (p : rims a b A B) : a ≤ 30 := by
  obtain ⟨lt,hi,s,_,sub⟩ := basic p
  by_contra! la
  let U := A ∪ B
  let T : Finset ℕ := Icc 31 38
  have su : U ⊆ T := by
    intro i m
    obtain ⟨d,w⟩ := mem_Icc.mp (sub m)
    exact mem_Icc.mpr ⟨by omega,w⟩
  have tot : (∑ i ∈ T, i) = 276 := by decide +kernel
  have e := sum_sdiff su (f:=fun i => i)
  have A1 : ∑ i ∈ T \ U, i = b := by
    rw [tot] at e
    change (∑ i ∈ U, i) + b = 276 at s
    omega
  have c : ∑ _i ∈ T \ U, 31 ≤ ∑ i ∈ T \ U, i :=
    sum_le_sum fun _ m => (mem_Icc.mp (mem_sdiff.mp m).1).1
  rw [sum_const,smul_eq_mul,A1] at c
  have cl : (T \ U).card ≤ 1 := by omega
  have m : (T \ U).Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty.mp n,sum_empty] at A1
    omega
  have one : (T \ U).card = 1 := le_antisymm cl (card_pos.mpr m)
  obtain ⟨j,eq⟩ := card_eq_one.mp one
  rw [eq,sum_singleton] at A1
  have nj : j ∈ T \ U := by simp [eq]
  have bb : b ∈ A ∩ B := by rw [p.2.2.2.2.1];simp
  apply (mem_sdiff.mp nj).2
  rw [A1]
  exact mem_union.mpr (.inl (mem_inter.mp bb).1)

theorem three (sub : A ⊆ pieces) (m : A.card ≤ 3) : ∑ i ∈ A, i ≤ 111 := by
  have b : (∑ i ∈ A, (i-36)) ≤ ∑ i ∈ pieces, (i-36) := sum_le_sum_of_subset sub
  have c : (∑ i ∈ pieces, (i-36)) = 3 := by decide +kernel
  have k : (∑ i ∈ A, i) ≤ ∑ i ∈ A, (36 + (i-36)) := sum_le_sum (fun i _ => by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at k
  omega

theorem five (sub : A ⊆ pieces) (tot : (∑ i ∈ A, i) = 138)
    (m : s ∈ A) (lo : s ≤ 26) : 5 ≤ A.card := by
  by_contra! short
  have k : (A.erase s).card ≤ 3 := by rw [card_erase_of_mem m];omega
  have e := three (Subset.trans (erase_subset s A) sub) k
  rw [← add_sum_erase _ (fun i => i) m] at tot
  omega

theorem low (p : rims a b A B) (ms : s ∈ B) (ls : s ≤ 26) : a ≤ 23 := by
  obtain ⟨lt,_,s1,ca,sub⟩ := basic p
  obtain ⟨u,v,t1,t2,_,ma,_,gt⟩ := p
  have := gt s ms
  have c := five u t1 ma (by omega)
  have d := five v t2 ms ls
  by_contra! la
  have le : A ∪ B ⊆ Icc 24 38 := by
    intro i m
    obtain ⟨l,g⟩ := mem_Icc.mp (sub m)
    exact mem_Icc.mpr ⟨by omega,g⟩
  have bound : (∑ i ∈ A ∪ B, (32-i)) ≤ ∑ i ∈ Icc (24:ℕ) 38, (32-i) :=
    sum_le_sum_of_subset le
  have eq : (∑ i ∈ Icc 24 38, (32-i)) = 36 := by decide +kernel
  have y : (∑ _i ∈ A ∪ B, 32) ≤ ∑ i ∈ A ∪ B, (i + (32-i)) :=
    sum_le_sum (fun i _ => by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at y
  omega

end Border38

namespace Border38
open Count38 Desk38 Squares38 Local38 Delay38 Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {x z : Axis} {s t i j k a b : ℕ} {A B : Finset ℕ}

theorem not26 (p : rims a b A B) : a ≠ 26 := by
  obtain ⟨u,_,t,_,_,ma,g,_⟩ := p
  intro eq
  have c := five u t ma eq.le
  have sub : A ⊆ Icc 26 38 := by
    intro i m
    exact mem_Icc.mpr ⟨eq ▸ g i m,(bounds (u m)).2⟩
  have bound : (∑ i ∈ A, (30-i)) ≤ ∑ i ∈ Icc 26 38, (30-i) :=
    sum_le_sum_of_subset sub
  have v : (∑ i ∈ Icc (26:ℕ) 38, (30-i)) = 10 := by decide +kernel
  have y : (∑ _i ∈ A, 30) ≤ ∑ i ∈ A, (i + (30-i)) :=
    sum_le_sum (fun i _ => by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at y
  omega

theorem rangeOf (h : fits x) (ma : a ∈ wall x) (la : ∀ i ∈ wall x, a ≤ i) :
    2 ≤ a ∧ a ≤ 30 ∧ a ≠ 26 := by
  obtain ⟨q,mm,ll,B,st,_⟩ := h.2.2.2.2
  have qa := la q mm
  have aq := ll a ma
  have e : q = a := by omega
  subst q
  refine ⟨(bounds (mem_filter.mp ma).1).1,?_⟩
  by_cases sm : a ≤ 13
  · omega
  obtain ⟨b,p⟩ := pair h ma la (by omega) st
  exact ⟨high p,not26 p⟩

theorem costOfChange (h : fits x) (rz : Room z) (l : before z x)
    (n : (changes z x).Nonempty) :
    ∃ a ∈ wall x, (∀ i ∈ wall x, a ≤ i) ∧ 14 ≤ a ∧ a ≤ 23 ∧
      holes x 69 + a ≤ 25 ∧ holes z 69 = holes x 69 ∧
      ∃ s ∈ changes z x, a < s ∧ s ≤ 26 ∧ 69 ≤ z s ∧ x s = z s+1 ∧
        load x (z s)+s ≤ 138 ∧ laterChanges z x s := by
  obtain ⟨a,ma,la,B,st,fr⟩ := h.2.2.2.2
  obtain ⟨s,ms,mb,big,lt,u,eq,g,k,q⟩ := structureOf h rz l st fr n
  obtain ⟨b,p⟩ := pair h ma la big st
  have v := low p mb (by omega)
  exact ⟨a,ma,la,big,v,by omega,atHalf h rz l,s,ms,lt,by omega,u,eq,k,q⟩

def rare (x : Axis) : Prop :=
  ∃ a ∈ wall x, (∀ i ∈ wall x, a ≤ i) ∧ 14 ≤ a ∧ a ≤ 23 ∧ holes x 69+a ≤ 25

theorem rareOfLoose (h : fits x) (no : ¬simple x) : rare x := by
  obtain ⟨a,ma,la,B,st,fr⟩ := h.2.2.2.2
  obtain ⟨s,m,big,lt,u,_,budget,_,_⟩ := (casesOf h st fr).resolve_left no
  obtain ⟨b,p⟩ := pair h ma la big st
  exact ⟨a,ma,la,big,low p m u,by omega⟩

theorem noMove (h : fits x) (m : ¬rare x) (rz : Room z) (l : before z x) :
    record z = record x := by
  exact equalWhenSimple (room h) (Classical.byContradiction fun u => m (rareOfLoose h u)) rz l

def noRare : Prop := ∀ x, fits x → ¬rare x
def reduced : Prop := ∀ x, fits x → simple x → ¬rare x →
  ∀ a ∈ wall x, (∀ i ∈ wall x, a ≤ i) → 2 ≤ a → a ≤ 30 → a ≠ 26 → record x ∈ vectors

theorem criterion : Cover ↔ noRare ∧ reduced := by
  constructor
  · intro c
    refine ⟨?_,fun _ h _ _ _ _ _ _ _ _ => c _ h⟩
    rintro x h ⟨a,ma,la,big,_,e⟩
    exact knownHigh h (c x h) ⟨a,ma,big,la,e⟩
  rintro ⟨p,q⟩ x h
  have n := p x h
  have sim : simple x := Classical.byContradiction fun d => n (rareOfLoose h d)
  obtain ⟨a,ma,la⟩ := first h.2.2.2.1
  obtain ⟨l,u,r⟩ := rangeOf h ma la
  exact q _ h sim n a ma la l u r

theorem excluded (u : noRare) (v : reduced) : ¬Size139.packs 138 :=
  Desk38.exclude (criterion.mpr ⟨u,v⟩)

theorem optimum (u : noRare) (v : reduced) (W : ℝ) :
    Size139.packs W ↔ 139 ≤ W := Size139.exactSize (excluded u v) W

end Border38

#print axioms Size139.solution
#print axioms Squares38.escapes
#print axioms Count38.reduction
#print axioms Desk38.choose
#print axioms Desk38.project
#print axioms Desk38.actual
#print axioms Desk38.iffTen
#print axioms Local38.account
#print axioms Local38.budget
#print axioms Local38.grow
#print axioms Local38.succ
#print axioms Local38.cost
#print axioms Local38.wide
#print axioms Local38.unique
#print axioms Local38.square
#print axioms Local38.test
#print axioms Local38.adjacent
#print axioms Local38.single
#print axioms Local38.room
#print axioms Local38.exception
#print axioms Local38.atMostOne
#print axioms Local38.casesOf
#print axioms Local38.iffLocal
#print axioms Local38.cutoff
#print axioms Local38.necessary
#print axioms Delay38.ledger
#print axioms Delay38.limit
#print axioms Delay38.startLoss
#print axioms Delay38.scalar
#print axioms Delay38.unit
#print axioms Delay38.point
#print axioms Delay38.window
#print axioms Delay38.noOverlap
#print axioms Delay38.length
#print axioms Delay38.four
#print axioms Delay38.zeroRepair
#print axioms Delay38.exactRepair
#print axioms Delay38.allCap
#print axioms Delay38.chooseFree
#print axioms Delay38.dominates
#print axioms Delay38.equalWhenSimple
#print axioms Delay38.inspect
#print axioms Delay38.locked
#print axioms Delay38.secureAbove
#print axioms Delay38.secureTest
#print axioms Delay38.survives
#print axioms Delay38.transfer
#print axioms Delay38.smallFirst
#print axioms Delay38.alternative
#print axioms Delay38.minimumFree
#print axioms Delay38.earlier
#print axioms Delay38.firstEnd
#print axioms Delay38.startOfFirst
#print axioms Delay38.combined
#print axioms Delay38.overlapCost
#print axioms Delay38.nearEnd
#print axioms Delay38.structureOf
#print axioms Delay38.firstHalf
#print axioms Delay38.atHalf
#print axioms Delay38.lowOfChange
#print axioms Delay38.sameOutside
#print axioms Delay38.testOutside
#print axioms Delay38.knownHigh
#print axioms Delay38.splitCover
#print axioms Delay38.projected
#print axioms Delay38.minimumSplit
#print axioms Border38.full
#print axioms Border38.pair
#print axioms Border38.basic
#print axioms Border38.high
#print axioms Border38.three
#print axioms Border38.five
#print axioms Border38.low
#print axioms Border38.not26
#print axioms Border38.rangeOf
#print axioms Border38.costOfChange
#print axioms Border38.rareOfLoose
#print axioms Border38.noMove
#print axioms Border38.criterion
#print axioms Border38.excluded
#print axioms Border38.optimum
