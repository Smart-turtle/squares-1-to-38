import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

/- Axis-parallel unit-spaced sizes in a square. Coordinates and container
   size are real. This file is independent of search code or certificates. -/
namespace Near138
open Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 15000

def fits (S : Finset ℕ) (W : ℝ) : Prop :=
  ∃ x y : ℕ → ℝ,
    (∀ i ∈ S, 0 ≤ x i ∧ x i + i ≤ W ∧ 0 ≤ y i ∧ y i + i ≤ W) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i)

def area (S : Finset ℕ) := ∑ i ∈ S, i*i
def allSizes : Finset ℕ := Icc 1 38
def frame := allSizes.erase 6
def X (i : ℕ) : ℕ :=
  ([0,25,108,56,85,90,0,56,87,78,108,45,106,95,45,106,63,121,45,59,118,24,
    23,0,0,85,0,79,110,56,26,32,0,0,33,67,102,101,63] : List ℕ)[i]?.getD 0
def Y (i : ℕ) : ℕ :=
  ([0,108,110,91,109,108,0,83,100,100,100,83,88,100,94,73,73,73,65,90,90,87,
    65,65,88,113,112,73,110,109,108,34,33,0,0,0,0,36,35] : List ℕ)[i]?.getD 0

theorem box : ∀ i ∈ frame, X i + i ≤ 138 ∧ Y i + i ≤ 138 := by decide +kernel
theorem separate : ∀ i ∈ frame, ∀ j ∈ frame, i ≠ j →
    X i + i ≤ X j ∨ X j + j ≤ X i ∨ Y i + i ≤ Y j ∨ Y j + j ≤ Y i := by
  decide +kernel
theorem occupied : frame.card = 37 ∧ area frame = 18983 := by decide +kernel

variable {W : ℝ} {S T : Finset ℕ} {t : ℕ}

theorem reference (b : 138 ≤ W) : fits frame W := by
  refine ⟨fun i => X i,fun i => Y i,?_,?_⟩
  all_goals dsimp only
  · intro i h
    refine ⟨Nat.cast_nonneg _,le_trans ?_ b,Nat.cast_nonneg _,le_trans ?_ b⟩
    · exact_mod_cast (box i h).1
    · exact_mod_cast (box i h).2
  intro i hi j hj ne
  exact_mod_cast separate i hi j hj ne

theorem restrict (p : fits T W) (f : ℕ → ℕ)
    (inT : ∀ i ∈ S, f i ∈ T) (le : ∀ i ∈ S, i ≤ f i)
    (distinct : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i ≠ f j) : fits S W := by
  obtain ⟨x,y,b,z⟩ := p
  refine ⟨fun i => x (f i),fun i => y (f i),?_,?_⟩
  · intro i a
    have c : (i:ℝ) ≤ f i := by exact_mod_cast le i a
    obtain ⟨l,r,d,u⟩ := b _ (inT _ a)
    exact ⟨l,(add_le_add_right c _).trans r,d,(add_le_add_right c _).trans u⟩
  intro i a j g ne
  have c : (i:ℝ) ≤ f i := by exact_mod_cast le i a
  have d : (j:ℝ) ≤ f j := by exact_mod_cast le j g
  rcases z _ (inT _ a) _ (inT _ g) (distinct _ a _ g ne) with L|R|D|U
  · exact .inl ((add_le_add_right c _).trans L)
  · exact .inr (.inl ((add_le_add_right d _).trans R))
  · exact .inr (.inr (.inl ((add_le_add_right c _).trans D)))
  · exact .inr (.inr (.inr ((add_le_add_right d _).trans U)))

theorem replace (sub : S ⊆ allSizes) (slot : t ∈ Icc 6 38) (miss : t ∉ S)
    (b : 138 ≤ W) : fits S W := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp slot
  refine restrict (reference b) (fun i => if i = 6 then t else i) ?_ ?_ ?_
  · intro i m
    have other : i ≠ t := by rintro rfl;contradiction
    have := mem_Icc.mp (sub m)
    rw [frame,mem_erase,allSizes,mem_Icc]
    split_ifs <;> omega
  · intro i m
    split_ifs <;> omega
  intro i mi j mj ne
  have eit : i ≠ t := by rintro rfl;contradiction
  have ejt : j ≠ t := by rintro rfl;contradiction
  split_ifs <;> omega

def tiles (x y : ℕ → ℕ) (i : ℕ) :=
  (Ico (x i) (x i+i)) ×ˢ (Ico (y i) (y i+i))

theorem count (x y : ℕ → ℕ) (n : ℕ)
    (box : ∀ i ∈ S, x i + i ≤ n ∧ y i + i ≤ n)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + i ≤ x j ∨ x j + j ≤ x i ∨
      y i + i ≤ y j ∨ y j + j ≤ y i) : area S ≤ n*n := by
  have dis : (↑S : Set ℕ).PairwiseDisjoint (tiles x y) := by
    intro i mi j mj ne
    apply Finset.disjoint_left.mpr
    intro p a b
    obtain ⟨u,v⟩ := mem_product.mp a
    obtain ⟨r,s⟩ := mem_product.mp b
    have := mem_Ico.mp u
    have := mem_Ico.mp v
    have := mem_Ico.mp r
    have := mem_Ico.mp s
    have := sep i mi j mj ne
    omega
  have sub : S.biUnion (tiles x y) ⊆ (range n) ×ˢ (range n) := by
    intro p m
    obtain ⟨i,mi,h⟩ := mem_biUnion.mp m
    obtain ⟨u,v⟩ := mem_product.mp h
    exact mem_product.mpr ⟨mem_range.mpr ((mem_Ico.mp u).2.trans_le (box i mi).1),
      mem_range.mpr ((mem_Ico.mp v).2.trans_le (box i mi).2)⟩
  have c := card_le_card sub
  rw [card_biUnion dis,card_product,card_range] at c
  simpa only [area,tiles,card_product,Nat.card_Ico,Nat.add_sub_cancel_left] using c

theorem lower (p : fits S W) (n : ℕ) (small : W < (n:ℝ)+1) : area S ≤ n*n := by
  obtain ⟨x,y,b,z⟩ := p
  have lim {a : ℝ} {i : ℕ} (h : 0 ≤ a) (top : a+i ≤ W) : ⌊a⌋₊ + i ≤ n := by
    have lt : a+i < ((n+1 : ℕ) : ℝ) := by push_cast;exact top.trans_lt small
    have r := (Nat.floor_lt (add_nonneg h (Nat.cast_nonneg i))).mpr lt
    rw [Nat.floor_add_natCast h] at r
    omega
  have mono {a b : ℝ} {i : ℕ} (h : 0 ≤ a) (sep : a+i ≤ b) : ⌊a⌋₊ + i ≤ ⌊b⌋₊ := by
    rw [←Nat.floor_add_natCast h]
    exact Nat.floor_mono sep
  apply count (fun i => ⌊x i⌋₊) (fun i => ⌊y i⌋₊)
  · intro i m
    obtain ⟨l,r,d,u⟩ := b i m
    exact ⟨lim l r,lim d u⟩
  intro i mi j mj ne
  exact (z i mi j mj ne).imp (mono (b i mi).1)
    (Or.imp (mono (b j mj).1) (Or.imp (mono (b i mi).2.2.1) (mono (b j mj).2.2.1)))

theorem minimum (sub : S ⊆ allSizes) (slot : t ∈ Icc 6 38) (miss : t ∉ S)
    (large : 18769 < area S) (W : ℝ) : fits S W ↔ 138 ≤ W := by
  refine ⟨?_,replace sub slot miss⟩
  intro p
  by_contra! low
  have := lower p 137 (by norm_num;exact low)
  omega

theorem exceptOne (h : t ∈ Icc 6 15) (W : ℝ) : fits (allSizes.erase t) W ↔ 138 ≤ W := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp h
  apply minimum (erase_subset _ _) (t:=t) (mem_Icc.mpr ⟨lo,by omega⟩) (notMem_erase _ _)
  have p : t ∈ allSizes := mem_Icc.mpr ⟨by omega,by omega⟩
  have sum : area allSizes = 19019 := by decide +kernel
  have e : area (allSizes.erase t)+t*t = area allSizes := sum_erase_add _ (fun i => i*i) p
  have b : t*t ≤ 15*15 := Nat.mul_le_mul hi hi
  omega

theorem fromSeven (W : ℝ) : fits (Icc 7 38) W ↔ 138 ≤ W :=
  minimum (by decide +kernel) (t:=6) (by decide) (by decide) (by decide +kernel) W
theorem fromEight (W : ℝ) : fits (Icc 8 38) W ↔ 138 ≤ W :=
  minimum (by decide +kernel) (t:=6) (by decide) (by decide) (by decide +kernel) W
theorem fromNine (W : ℝ) : fits (Icc 9 38) W ↔ 138 ≤ W :=
  minimum (by decide +kernel) (t:=6) (by decide) (by decide) (by decide +kernel) W

end Near138

namespace Size139
theorem possible_values (W : ℝ) (h : packs W) : 138 ≤ W := by
  obtain ⟨x,y,b,sep⟩ := h
  have h7 : Near138.fits (Finset.Icc 7 38) W := by
    let ix (i : ℕ) : Fin 38 := ⟨(i - 1) % 38, Nat.mod_lt _ (by decide)⟩
    have side (i : ℕ) (hi : i ∈ Finset.Icc 7 38) : ((ix i).val : ℝ) + 1 = i := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
      have eq : (ix i).val + 1 = i := by
        change (i-1)%38+1=i
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      exact_mod_cast eq
    refine ⟨fun i => x (ix i),fun i => y (ix i),?_,?_⟩
    · intro i hi
      simpa only [side i hi] using b (ix i)
    · intro i hi j hj ne
      have nij : ix i ≠ ix j := by
        intro e
        have ee : (i:ℝ) = j := (side i hi).symm.trans (e.symm ▸ side j hj)
        exact ne (by exact_mod_cast ee)
      simpa only [side i hi, side j hj] using sep _ _ nij
  exact (Near138.fromSeven W).mp h7

theorem classification :
    (∀ W : ℝ, packs W ↔ 138 ≤ W) ∨ (∀ W : ℝ, packs W ↔ 139 ≤ W) := by
  by_cases h : packs 138
  · left
    intro W
    refine ⟨possible_values W, fun b => ?_⟩
    obtain ⟨x,y,q,sep⟩ := h
    exact ⟨x,y,fun i => ⟨(q i).1, (q i).2.1.trans b,(q i).2.2.1,(q i).2.2.2.trans b⟩,sep⟩
  · exact Or.inr (exactSize h)
end Size139
