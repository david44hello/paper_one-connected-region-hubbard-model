-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Block

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] (c : V → I)
  (B : V → V → ℝ) (f p : V → ℝ) {M δ r : ℝ}

def withinCell (i : I) :=
  ∑ x, ∑ y, if c x = i ∧ c y = i then B x y else 0

def fiber (i : I) := Finset.univ.filter fun x => c x = i

def weigh (W : V → V → ℝ) :=
  ∑ x, ∑ y, W x y * B x y

lemma disjoint_le (hb : ∀ x y, 0 ≤ B x y) :
    (∑ i, withinCell c B i) ≤ ∑ x, ∑ y, B x y := by
  unfold withinCell
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [ite_and,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  split
  · exact le_rfl
  exact hb x y

lemma by_fiber (f : V → ℝ) :
    (∑ i, ∑ z ∈ fiber c i, f z) = ∑ x, f x := by
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

variable {c B f p} {W : V → V → ℝ}

lemma local_bound (hb : ∀ x y, 0 ≤ B x y)
    (hw : ∀ x y z, c x = c z → c y = c z → W x y ≤ f z)
    (hf : ∀ z, 0 ≤ f z)
    (hp : ∀ z, withinCell c B (c z) ≤ p z * (fiber c (c z)).card) (i : I) :
    withinCell c (fun x y => W x y * B x y) i ≤ ∑ z ∈ fiber c i, f z * p z := by
  by_cases hi : (fiber c i).Nonempty
  · have hn : 0 < ((fiber c i).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hi
    apply le_of_mul_le_mul_right _ hn
    rw [Finset.sum_mul]
    conv_lhs => rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun z hz => ?_
    have he := (Finset.mem_filter.mp hz).2
    have ha := hp z
    rw [he] at ha
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (hf z))
    simp only [withinCell,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split
    · rename_i h
      exact mul_le_mul_of_nonneg_right (hw x y z (h.1.trans he.symm)
        (h.2.trans he.symm)) (hb x y)
    rw [mul_zero]
  have h0 (x) : c x ≠ i := fun he =>
    hi ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  simp [withinCell,h0,Finset.not_nonempty_iff_eq_empty.mp hi]

lemma test_upper (hb : ∀ x y, 0 ≤ B x y)
    (hw : ∀ x y z, c x = c z → c y = c z → W x y ≤ f z)
    (hf : ∀ z, 0 ≤ f z) (hu : ∀ x y, W x y ≤ M) (hm : 0 ≤ M)
    (hp : ∀ z, withinCell c B (c z) ≤ p z * (fiber c (c z)).card)
    (hc : (∑ x, ∑ y, B x y) ≤ (∑ i, withinCell c B i) + r) :
    weigh B W ≤ (∑ z, f z * p z) + M*r := by
  have h1 := disjoint_le c (fun x y => (M-W x y)*B x y)
    (fun x y => mul_nonneg (sub_nonneg.mpr (hu x y)) (hb x y))
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => local_bound hb hw hf hp i
  rw [by_fiber] at h2
  have he (i) : withinCell c (fun x y => (M-W x y)*B x y) i =
      M*withinCell c B i - withinCell c (fun x y => W x y * B x y) i := by
    simp only [withinCell,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split <;> ring
  simp only [he] at h1
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at h1
  unfold weigh
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hc hm]

end Joint

end HubbardRegion
