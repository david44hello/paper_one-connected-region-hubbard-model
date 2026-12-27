-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Gram.Projection

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Ortho
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate ComplexOrder
variable {d : Dim} {j : ℕ} {X : Type}

variable {F : Field d X j} {x : X} {A : Matrix (Fin j) (Fin j) ℂ}

lemma project_mix (F : Field d X j) (x : X) (A : Matrix (Fin j) (Fin j) ℂ)
    (v : Fin j → Spinor) (k : Fin j) :
    project F x (mix A v k) = mix A (fun i => project F x (v i)) k := by
  simp only [project, mix, inner_sum, inner_smul_right, Finset.sum_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul, smul_comm]

lemma complement_mix (F : Field d X j) (x : X) (A : Matrix (Fin j) (Fin j) ℂ)
    (v : Fin j → Spinor) (k : Fin j) :
    mix A v k - project F x (mix A v k) =
      mix A (fun i => v i - project F x (v i)) k := by
  rw [project_mix]
  simp [mix, smul_sub, Finset.sum_sub_distrib]

lemma cost_mix_le (h : ∃ χ, LineAt F x χ) (hx : x ∈ phase (corrected A F)) :
    kineticDensity (corrected A F) x ≤ ‖A‖ ^ 2 * kineticDensity F x := by
  obtain ⟨χ, hχ⟩ := h
  have hx' := corrected_phase A F hx
  obtain ⟨u, hu, hline⟩ := line_unit hx' hχ
  have he : project (corrected A F) x = project F x := by
    funext v
    rw [projected_unit hx hu (corrected_line A hline), projected_unit hx' hu hline]
  unfold kineticDensity
  simp only [he]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin j))
    (t := Finset.univ (α := Fin d.toNat)), Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  let v := fun i => F.grad i a x
  have hgrad (k : Fin j) : (corrected A F).grad k a x = mix A v k := rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add]
  apply add_le_add
  · simp_rw [hgrad, project_mix]
    exact mix_bound A (fun i => project F x (v i))
  · simp_rw [hgrad, complement_mix]
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mix_bound A (fun i => v i - project F x (v i)))
      (alpha_pos d).le

end Ortho

end HubbardRegion
