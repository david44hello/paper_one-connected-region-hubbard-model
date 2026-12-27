-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Bound

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture Readout Orbital Discrete HubbardDoping.Body
variable {d : Dim} {s : Sample} {j k : ℕ}
  {sg : Sites d s → Sites d s → ℝ} {f : Finset (Sites d s) → ℂ} {χ : Sites d s → Spinor}

variable {c : Cut d (s.R d) k} {P : Finset (Sites d s) → ℝ} {B : ℝ}

/-- The pointwise upper estimate can be integrated directly. No measurable
choice of normalized amplitudes or directions is needed. -/
theorem of_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : Ω → Finset (Sites d s) → ℂ) (U : Ω → ℝ)
    (hf : ∀ X, Integrable (fun ξ => ‖F ξ X‖^2) μ)
    (hl : ∀ X, (∫ ξ, ‖F ξ X‖^2 ∂μ) = P X) (hu : Integrable U μ)
    (hb : (∫ ξ, U ξ ∂μ) ≤ B)
    (h : ∀ᵐ ξ ∂μ, (∀ X : Finset (Sites d s), X.card ≠ j → F ξ X = 0) ∧
      ∃ χ, (∀ x, ‖χ x‖ = 1) ∧ raw (s := s) c sg (F ξ) χ ≤ U ξ) :
    Bound d j s c sg P B := by
  intro g p hp ht
  have hi : Integrable (fun ξ => ∑ X, g X * ‖F ξ X‖^2) μ :=
    integrable_finsetSum _ fun X _ => (hf X).const_mul _
  have hh : (∫ ξ, ∑ X, g X * ‖F ξ X‖^2 ∂μ) ≤ ∫ ξ, p * U ξ ∂μ := by
    refine integral_mono_ae hi (hu.const_mul _) ?_
    filter_upwards [h] with ξ hξ
    obtain ⟨hz,χ,hχ,he⟩ := hξ
    exact (ht _ χ hz hχ).trans (mul_le_mul_of_nonneg_left he hp)
  rw [integral_finsetSum _ (fun X _ => (hf X).const_mul _),integral_const_mul] at hh
  simp only [integral_const_mul,hl] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hb hp)

end Cubature

end HubbardRegion
