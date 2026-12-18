import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Bitwise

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
