-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Pieces.Radial

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variation
open Ortho

variable {d : Dim} {j : ℕ} {X : Type} {F : Field d X j} {x : X}

lemma fixes (hx : x ∈ phase F) (hr : ∃ w, LineAt F x w) (i : Fin j) :
    project F x (F.value i x) = F.value i x := by
  obtain ⟨w,hw⟩ := hr
  obtain ⟨v,hv,hl⟩ := line_unit hx hw
  obtain ⟨z,hz⟩ := hl i
  rw [projected_unit hx hv hl, hz, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
  simp

def Chain (F : Field d X j) (du : Fin d.toNat → X → ℝ) (x : X) : Prop :=
  ∀ a, magnitude F x * du a x = ∑ i, ⟪F.value i x,F.grad i a x⟫_ℝ

lemma angular_nonneg (hx : x ∈ phase F) (hr : ∃ w, LineAt F x w)
    {du : Fin d.toNat → X → ℝ} (hd : Chain F du x) :
    gradientSq (d := d) du x ≤ kineticDensity F x := by
  unfold gradientSq kineticDensity
  rw [Finset.sum_comm (s := Finset.univ (α := Fin j))]
  refine Finset.sum_le_sum fun a _ => ?_
  apply (Pieces.radial_ineq F x (fun i => F.grad i a x) (du a x) hx (fixes hx hr) (hd a)).trans
  exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (mul_nonneg (alpha_pos d).le (sq_nonneg _))

lemma scaled_project (a : ℝ) (ha : a ≠ 0) (G : Field d X j)
    (hs : ∀ i, G.value i x = a • F.value i x) (v : Spinor) :
    project G x v = project F x v := by
  have he : density G x = a ^ 2 * density F x := by
    simp [density, hs, norm_smul, mul_pow, Finset.mul_sum]
  have hv (i) : ⟪G.value i x, v⟫_ℂ • G.value i x =
      ((a:ℂ)^2) • (⟪F.value i x, v⟫_ℂ • F.value i x) := by
    rw [hs, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
      inner_smul_left, Complex.conj_ofReal, smul_smul, smul_smul]
    congr 1
    ring
  rw [project, he, Complex.ofReal_mul, Complex.ofReal_pow, mul_inv_rev]
  simp_rw [hv, ← Finset.smul_sum]
  rw [mul_smul, inv_smul_smul₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha))]
  rfl

lemma projected_mul_add (F : Field d X j) (x : X) (v w : Spinor) (a b : ℝ) :
    project F x (a • v + b • w) = a • project F x v + b • project F x w := by
  simp only [project, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
    inner_add_right,inner_smul_right, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add]
  rw [smul_comm (a : ℂ),smul_comm (b : ℂ)]

end Variation

end HubbardRegion
