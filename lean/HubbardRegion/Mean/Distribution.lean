-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mean.Kernel
public import HubbardRegion.Boundary.Mean

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mean
open Contact
variable {d : Dim} {U : Set (Space d)} {v q : Space d → ℝ} {dv : Space d → Space d}
  {s r C M : ℝ} {z : Space d}

open Boundary
variable {φ : Space d → ℝ}

/-- The nonnegative test form of distributional subharmonicity. -/
def Sub (U : Set (Space d)) (v : Space d → ℝ) :=
  ∀ φ, InteriorTest U φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, Boundary.lap φ x * v x

lemma partial_test (h : InteriorTest U φ) (a : Fin d.toNat) : InteriorTest U (partialχ φ a) :=
  ⟨smooth_partial h.1 _,h.2.1.fderiv_apply ℝ _,(Pieces.tsupport_fderiv_dir_subset d φ _).trans h.2.2⟩

lemma gradient_sum (x : Space d) (φ : Space d → ℝ) (w : Space d) :
    ⟪w,gradient φ x⟫_ℝ = ∑ a, partialχ φ a x * ⟪w,axis (d := d) a⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin d.toNat) ℝ
  have he := e.sum_inner_mul_inner (gradient φ x) w
  rw [real_inner_comm,← he]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_gradient_left,real_inner_comm w]
  simp [e,axis,partialχ]

lemma weak_lap (hv : WeakLower U v dv C) (h : InteriorTest U φ) (hn : ∀ x, 0 ≤ φ x) :
    -(∫ x in U, Boundary.lap φ x * v x) ≤ C * ∫ x in U, φ x := by
  have hi (a : Fin d.toNat) : Integrable
      (fun x => partialχ φ a x * ⟪dv x,axis (d := d) a⟫_ℝ) (volume.restrict U) :=
    (show OAI.Bernoulli.Test U (partialχ φ a) from partial_test h a).memLp.integrable_mul
      (OAI.Bernoulli.memLp_inner_const hv.1.2.1 _)
  have hj (a : Fin d.toNat) : Integrable
      (fun x => partialχ (partialχ φ a) a x * v x) (volume.restrict U) :=
    (show OAI.Bernoulli.Test U (partialχ (partialχ φ a) a) from
      partial_test (partial_test h a) a).memLp.integrable_mul hv.1.1
  refine le_trans (le_of_eq ?_) (hv.2 φ h hn)
  simp only [gradient_sum,Boundary.lap,Finset.sum_mul]
  rw [integral_finsetSum _ (fun a _ => hj a),integral_finsetSum _ (fun a _ => hi a),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => (hv.1.2.2 _ (partial_test h a) (axis (d := d) a)).symm

lemma lap_cont (hf : ContDiff ℝ ∞ φ) : Continuous (Boundary.lap φ) :=
  continuous_finsetSum _ fun a _ => (smooth_partial (smooth_partial hf a) a).continuous

lemma lap_off (h : InteriorTest U φ) (x : Space d) (hx : x ∉ U) : Boundary.lap φ x = 0 :=
  Finset.sum_eq_zero fun a _ => image_eq_zero_of_notMem_tsupport
    (f := partialχ (partialχ φ a) a) (fun hy => hx ((partial_test (partial_test h a) a).2.2 hy))

lemma lap_compact (h : InteriorTest U φ) : HasCompactSupport (Boundary.lap φ) := by
  have hh : InteriorTest (tsupport φ) φ := ⟨h.1,h.2.1,Set.Subset.rfl⟩
  exact HasCompactSupport.intro h.2.1.isCompact (lap_off hh)

lemma smooth_parts (h : InteriorTest U φ) (hq : ContDiff ℝ ∞ q) (a : Fin d.toNat) :
    (∫ x, φ x * partialχ q a x) = -(∫ x, partialχ φ a x * q x) := by
  have ht := partial_test h a
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((ht.1.continuous.mul hq.continuous).integrable_of_hasCompactSupport ht.2.1.mul_right)
    ((h.1.continuous.mul (smooth_partial hq a).continuous).integrable_of_hasCompactSupport
      h.2.1.mul_right)
    ((h.1.continuous.mul hq.continuous).integrable_of_hasCompactSupport h.2.1.mul_right)
    (fun x _ => h.1.differentiable (by simp) x)
    (fun x _ => hq.differentiable (by simp) x)

lemma lap_transfer (h : InteriorTest U φ) (hq : ContDiff ℝ ∞ q) :
    (∫ x, Boundary.lap φ x * q x) = ∫ x, φ x * Boundary.lap q x := by
  simp only [Boundary.lap,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum,integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [smooth_parts h (smooth_partial hq a) a,smooth_parts (partial_test h a) hq a,neg_neg]
  · exact fun a _ => (h.1.continuous.mul (smooth_partial (smooth_partial hq a) a).continuous
      ).integrable_of_hasCompactSupport h.2.1.mul_right
  · intro a _
    have hh := partial_test (partial_test h a) a
    exact (hh.1.continuous.mul hq.continuous).integrable_of_hasCompactSupport hh.2.1.mul_right

end Mean

end HubbardRegion
