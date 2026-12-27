-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Scalar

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

lemma unique_derivative (hc : Chart D U) {dv : Fin d.toNat → X → ℝ}
    (hu : RealSobolev D u du) (hv : RealSobolev D u dv) :
    ∀ᵐ x ∂D.vol, ∀ k, du k x = dv k x := by
  have he := (lifted_h1 hc hu).gradient_unique hc.1 (lifted_h1 hc hv)
  refine ae_all_iff.mpr fun k => ?_
  have hm : NullMeasurableSet {x | ¬ du k x = dv k x} D.vol := by
    have h := ((hu.2 k).1.sub (hv.2 k).1).aemeasurable.nullMeasurableSet_preimage
      (measurableSet_singleton (0:ℝ))
    simpa only [Set.preimage,Set.mem_singleton_iff,Pi.sub_apply,sub_eq_zero,Set.compl_ofPred]
      using h.compl
  rw [ae_iff, ← hc.2.map_eq, Measure.map_apply₀ hc.2.measurable.aemeasurable
    (by rw [hc.2.map_eq]; exact hm)]
  exact ae_iff.mp (show ∀ᵐ x ∂volume.restrict U, du k (D.cover x) = dv k (D.cover x)
    from he.mono fun x hx => congrArg (fun z : Space d => z k) hx)

def WeakBound [TopologicalSpace X] (D : Geometry d X) (u : X → ℝ)
    (du : Fin d.toNat → X → ℝ) (Λ : ℝ) : Prop :=
  ∀ (ψ : X → ℝ) (dψ : Fin d.toNat → X → ℝ), RealSobolev D ψ dψ →
    HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) → (∃ K, LipschitzWith K (ψ ∘ D.cover)) →
    (∫ x, gradPair d dψ du x ∂D.vol) ≤ Λ * ∫ x, ψ x * u x ∂D.vol

variable [TopologicalSpace X] {Λ : ℝ}

lemma weak_bound (hc : Chart D U) (hr : NormRule D j) (hf : Admissible D F)
    (hu : RealSobolev D (magnitude F) du) (hi : subInequality D F Λ du) :
    WeakBound D (magnitude F) du Λ := by
  obtain ⟨dv,hv,hd,_⟩ := hr F hf.1
  have he := unique_derivative hc hu hv
  intro φ dφ hφ ht hn hl
  have hk : 0 ≤ ∫ x in phase F, φ x * (kineticDensity F x -
      gradientSq (d := d) du x) / magnitude F x ∂D.vol := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem₀ (phase_nullMeasurable hf.1),ae_restrict_of_ae hf.2.2,
      ae_restrict_of_ae he,ae_restrict_of_ae hd] with x hx hr' he' hd'
    have h : Chain F du x := fun k => by rw [he' k,hd' k]
    exact div_nonneg (mul_nonneg (hn x) (sub_nonneg.mpr
      (angular_nonneg hx hr' h))) (Real.sqrt_nonneg _)
  have hp : 0 ≤ -(∫ x, gradPair d dφ du x ∂D.vol) + Λ * ∫ x, φ x * magnitude F x ∂D.vol :=
    hk.trans (hi φ dφ hφ ht hn hl).2
  linarith only [hp]

lemma centered_bound (h : WeakBound D u du Λ) (p : Space d) :
    WeakBound (center D p) u du Λ := by
  rintro φ dφ hφ hc hn ⟨K,hK⟩
  refine h φ dφ (recenter_real_iff.mp hφ) hc hn ⟨K,?_⟩
  have ht : Isometry (fun x : Space d => x + -p) := isometry_add_right (-p)
  simpa [Function.comp_def,center] using hK.comp ht.lipschitzWith

end Contact

end HubbardRegion
