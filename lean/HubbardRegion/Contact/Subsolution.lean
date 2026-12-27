-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Scalar
public import HubbardRegion.Contact.Test

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Growth Variation
variable {R r : ℝ} {U : Set (Space d)} {u : X → ℝ}
  {du : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]
  [IsLocallyFiniteMeasure D.vol] {Λ C : ℝ}

lemma subsolution_local (h : Atlas D R) (hd : Density.Domain D U) (hr : r ≤ R)
    (hs : Metric.ball 0 r ⊆ U) (hu : RealSobolev D (magnitude F) du)
    (hw : ∀ (ψ : X → ℝ) (dψ : Fin d.toNat → X → ℝ),
      RealSobolev D ψ dψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
      (∃ K, LipschitzWith K (ψ ∘ D.cover)) →
      (∫ x, gradPair d dψ du x ∂D.vol) ≤ Λ * ∫ x, ψ x * magnitude F x ∂D.vol)
    (hb : ∀ᵐ x ∂D.vol, magnitude F x ≤ C)
    (hφ : InteriorTest (Metric.ball 0 r) φ) (hn : ∀ x, 0 ≤ φ x) :
    (∫ x in Metric.ball 0 r, ⟪derivative D du x,gradient φ x⟫_ℝ) ≤
      (|Λ| * C+1) * ∫ x in Metric.ball 0 r, φ x := by
  obtain ⟨ψ,dψ,hψ,hc,hl,he,hpos⟩ := descend_test h hd hr hs hφ
  have hg : Integrable (gradPair d dψ du) D.vol :=
    integrable_finsetSum _ fun i _ => (hψ.2 i).1.integrable_mul (hu.2 i).1
  have hi := hψ.1.integrable_mul hu.1
  have heq : (∫ x, gradPair d dψ du x ∂D.vol) =
      ∫ x in Metric.ball 0 r, ⟪derivative D du x,gradient φ x⟫_ℝ := by
    have hz (x) (hx : x ∉ Metric.ball 0 r) : ⟪derivative D du x,gradient φ x⟫_ℝ = 0 := by
      rw [derivative_inner]
      simp [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun hy => hx (hφ.2.2 hy))]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    apply transport hd.chart hg.aestronglyMeasurable _ (fun x hx => hz x fun hy => hx (hs hy))
    intro x hx
    rw [derivative_inner]
    simp only [gradPair,(he x hx).2]
  have hm : Integrable ψ D.vol := (h.down_cont (b := ψ) (by
    obtain ⟨_,hh⟩ := hl
    exact hh.continuous)).integrable_of_hasCompactSupport hc
  have hψeq : (∫ x, ψ x ∂D.vol) = ∫ x in Metric.ball 0 r, φ x := by
    have hz (x) (hx : x ∉ Metric.ball 0 r) : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hy => hx (hφ.2.2 hy))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact transport hd.chart hψ.1.aestronglyMeasurable (fun x hx => (he x hx).1)
      (fun x hx => hz x fun hy => hx (hs hy))
  rw [← heq,← hψeq]
  refine (hw ψ dψ hψ hc (hpos hn) hl).trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (hi.const_mul Λ) (hm.const_mul _) ?_
  filter_upwards [hb] with x hx
  have hu' : 0 ≤ magnitude F x := Real.sqrt_nonneg _
  have hle := mul_le_mul (le_abs_self Λ) hx hu' (abs_nonneg _)
  have hpx := hpos hn x
  linarith only [mul_le_mul_of_nonneg_right hle hpx,hpx]

end Contact

end HubbardRegion
