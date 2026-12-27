-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Gram.Rows
public import HubbardRegion.Join
public import HubbardRegion.Energy

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Ortho
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate ComplexOrder
variable {d : Dim} {j : ℕ} {X : Type}

def corrected (A : Matrix (Fin j) (Fin j) ℂ) (F : Field d X j) : Field d X j where
  value k x := mix A (fun i => F.value i x) k
  grad k a x := mix A (fun i => F.grad i a x) k

def LineAt (F : Field d X j) (x : X) (w : Spinor) : Prop :=
  ∀ i, ∃ z : ℂ, F.value i x = z • w

lemma corrected_line (A : Matrix (Fin j) (Fin j) ℂ) {F : Field d X j} {x : X} {w : Spinor}
    (h : LineAt F x w) : LineAt (corrected A F) x w := by
  choose z hz using h
  intro k
  refine ⟨∑ i, A i k * z i, ?_⟩
  simp [corrected, mix, hz, Finset.sum_smul, mul_smul]

lemma corrected_phase (A : Matrix (Fin j) (Fin j) ℂ) (F : Field d X j) :
    phase (corrected A F) ⊆ phase F := by
  intro x hx
  by_contra h
  have hz := zero_off_phase F h
  simp [phase, density, corrected, mix, hz] at hx

lemma line_unit {F : Field d X j} {x : X} {w : Spinor} (hx : x ∈ phase F)
    (h : LineAt F x w) : ∃ u : Spinor, ‖u‖ = 1 ∧ LineAt F x u := by
  have hw : w ≠ 0 := by
    intro hw
    have hv (i : Fin j) : F.value i x = 0 := by
      obtain ⟨z, hz⟩ := h i
      simp [hz, hw]
    simp [phase, density, hv] at hx
  have hr : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  refine ⟨(‖w‖ : ℂ)⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · intro i
    obtain ⟨z, hz⟩ := h i
    exact ⟨z * ‖w‖, by rw [hz, smul_smul, mul_assoc, mul_inv_cancel₀ hr, mul_one]⟩

lemma projected_unit {F : Field d X j} {x : X} {w : Spinor}
    (hx : x ∈ phase F) (hw : ‖w‖ = 1) (h : LineAt F x w) (v : Spinor) :
    project F x v = ⟪w, v⟫_ℂ • w := by
  have he (i : Fin j) :
      ⟪F.value i x, v⟫_ℂ • F.value i x = ((‖F.value i x‖^2 : ℝ) : ℂ) • (⟪w,v⟫_ℂ • w) := by
    obtain ⟨z, hz⟩ := h i
    rw [hz, norm_smul, hw, mul_one, inner_smul_left, smul_smul, smul_smul,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    congr 1
    ring
  have hp : 0 < density F x := hx
  rw [project]
  simp_rw [he]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum]
  exact inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne') _

lemma project_contraction (F : Field d X j) (x : X) (v : Spinor) :
    ‖project F x v‖ ≤ ‖v‖ := by
  by_cases h : density F x = 0
  · simp [project, h]
  have hp := lt_of_le_of_ne (density_nonneg F x) (Ne.symm h)
  rw [project, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    inv_mul_le_iff₀ hp, density, Finset.sum_mul]
  apply le_trans (norm_sum_le _ _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, sq, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)

end Ortho

end HubbardRegion
