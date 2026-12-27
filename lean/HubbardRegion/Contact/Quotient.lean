-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Direction

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

variable {χ : Space d → ℝ} {ν : Space d} {β : ℝ}

lemma divide_test (hβ : 0 < β) {φ : Space d → ℝ} (hφ : InteriorTest (half ν) φ) :
    ∃ ψ : Space d → ℝ, InteriorTest (half ν) ψ ∧ φ = fun x => ψ x * slope ν β x := by
  let ψ := fun x => φ x / slope ν β x
  have hs : tsupport ψ ⊆ tsupport φ := by
    apply closure_mono
    intro x hx
    exact fun hz => hx (by simp [ψ,show φ x = 0 from hz])
  refine ⟨ψ,⟨contDiff_iff_contDiffAt.mpr (fun x => ?_),
    hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hφ.2.2⟩,?_⟩
  · by_cases hx : x ∈ tsupport φ
    · exact hφ.1.contDiffAt.div (slope_smooth ν β).contDiffAt
        (half_slope hβ (hφ.2.2 hx)).ne'
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h)))
  · funext x
    by_cases hx : x ∈ tsupport φ
    · exact (div_mul_cancel₀ _ (half_slope hβ (hφ.2.2 hx)).ne').symm
    simp [ψ,image_eq_zero_of_notMem_tsupport hx]

lemma quotient_identity {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hβ : 0 < β) {x : Space d} (hx : x ∈ half ν) (k : Fin d.toNat) (v : Spinor) :
    fderiv ℝ (fun y => φ y * slope ν β y) x (axis (d := d) k) •
        ((slope ν β x)⁻¹ • v) =
      φ x • (((-β * ν k) / slope ν β x) • v) + fderiv ℝ φ x (axis (d := d) k) • v := by
  rw [fderiv_fun_mul (hφ.differentiable (by simp) x)
    ((slope_smooth ν β).differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul,slope_deriv,← mul_smul,← add_smul]
  congr 1
  have hn := half_slope hβ hx
  field_simp

end Contact

end HubbardRegion
