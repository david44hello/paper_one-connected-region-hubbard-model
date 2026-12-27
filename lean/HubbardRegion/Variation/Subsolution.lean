-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.Limit
public import HubbardRegion.Existence.Lemma

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variation
open Ortho
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Matrix
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

/-- Chain rule for the Euclidean norm of an arbitrary Sobolev tuple. -/
def NormRule (D : Geometry d X) (j : ℕ) : Prop :=
  ∀ F : Field d X j, SobolevTuple D F →
    ∃ du, RealSobolev D (magnitude F) du ∧
      (∀ᵐ x ∂D.vol, Chain F du x) ∧
      (∀ᵐ x ∂D.vol, x ∉ phase F → ∀ a, du a x = 0)

/-- Product and chain rules for a bounded regularized quotient.
This statement concerns a single arbitrary vector-valued function. -/
def ProductRule (D : Geometry d X) : Prop :=
  ∀ f df u du φ dφ, H1 D f df → RealSobolev D u du → RealSobolev D φ dφ →
    (∀ x, ‖f x‖ ≤ u x) → (∃ M, ∀ x, |φ x| ≤ M) → ∀ ε : ℝ, 0 < ε →
      H1 D (fun x => (φ x / (u x + ε)) • f x)
        (fun a x => (φ x / (u x + ε)) • df a x +
          (dφ a x / (u x + ε) - φ x * du a x / (u x + ε)^2) • f x)

variable [TopologicalSpace X]

/-- A scalar weak mean-value theorem. The norm and the coefficient are fixed.
The scalar test inequality here does not involve the angular term. -/
def WeakMean (D : Geometry d X) (m Λ R : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u du, RealSobolev D u du → (∀ x, 0 ≤ u x) →
    (∫ x, u x ^ 2 ∂D.vol) ≤ m →
    (∀ φ dφ, RealSobolev D φ dφ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      (∃ K, LipschitzWith K (φ ∘ D.cover)) →
      (∫ x, gradPair d dφ du x ∂D.vol) ≤ Λ * ∫ x, φ x * u x ∂D.vol) →
    ∃ v : X → ℝ, v =ᵐ[D.vol] u ∧ (∀ x, 0 ≤ v x ∧ v x ≤ C) ∧
      ∀ (y : Space d) (r : ℝ), 0 < r → r ≤ R →
      v (D.cover y) ≤ C / r ^ d.toNat * ∫ x in localBall D y r, v x ∂D.vol

omit [MeasurableSpace X] [TopologicalSpace X] in
lemma component_le (F : Field d X j) (x : X) (i : Fin j) :
    ‖F.value i x‖ ≤ magnitude F x :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖F.value i x‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma bounded_test {φ : X → ℝ} (hop : IsOpenMap D.cover) (hs : Function.Surjective D.cover)
    (hc : HasCompactSupport φ) (hl : ∃ K, LipschitzWith K (φ ∘ D.cover)) :
    ∃ M, ∀ x, |φ x| ≤ M := by
  obtain ⟨K,hK⟩ := hl
  have hφ : Continuous φ := by
    rw [continuous_def]
    intro s ho
    have he : D.cover '' (D.cover ⁻¹' (φ ⁻¹' s)) = φ ⁻¹' s := by
      ext x
      obtain ⟨y,rfl⟩ := hs x
      exact ⟨by rintro ⟨z,hz,he⟩; rw [← he]; exact hz, fun h => ⟨y,h,rfl⟩⟩
    rw [← he]
    exact hop _ (ho.preimage hK.continuous)
  obtain ⟨M,hM⟩ := hφ.norm.bddAbove_range_of_hasCompactSupport hc.norm
  refine ⟨M,fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact hM (Set.mem_range_self x)

lemma subsolution [NeZero j] {Λ : ℝ} {du : Fin d.toNat → X → ℝ}
    (hop : IsOpenMap D.cover) (hs : Function.Surjective D.cover)
    (hp : ProductRule D) (hf : MinimalInside D F Λ)
    (hu : RealSobolev D (magnitude F) du) (hc : ∀ᵐ x ∂D.vol, Chain F du x)
    (hz : ∀ᵐ x ∂D.vol, x ∉ phase F → ∀ a, du a x = 0) :
    subInequality D F Λ du := by
  intro φ dφ hφ ht hn hl
  have hb := bounded_test hop hs ht hl
  refine radial_limit hf hu hc hz hφ hn ?_ (fun ε hε i =>
    hp _ _ _ _ _ _ (hf.1.1.1 i) hu hφ (fun x => component_le F x i) hb ε hε)
  obtain ⟨M,hM⟩ := hb
  exact ⟨M,fun x => (le_abs_self _).trans (hM x)⟩

omit [TopologicalSpace X] in
lemma magnitude_mass (hf : Admissible D F) :
    (∫ x, magnitude F x ^ 2 ∂D.vol) = (j : ℝ) := by
  simp_rw [sq_magnitude]
  rw [← trace_gram hf.1, hf.2.1]
  simp

theorem from_calculus [NeZero j] {Λ R : ℝ} {family : Field d X j → Prop}
    (hop : IsOpenMap D.cover) (hs : Function.Surjective D.cover)
    (hn : NormRule D j) (hp : ProductRule D) (hm : WeakMean D j Λ R)
    (hf : ∀ F, family F → MinimalInside D F Λ) :
    SubharmonicEstimate D j family Λ R := by
  obtain ⟨C,hC,hm⟩ := hm
  refine ⟨C,hC,fun F hF => ?_⟩
  have h := hf F hF
  obtain ⟨du,hu,hc,hz⟩ := hn F h.1.1.1
  have hi := subsolution hop hs hp h hu hc hz
  refine ⟨⟨du,hu,hi⟩,hm _ _ hu (fun _ => Real.sqrt_nonneg _) (magnitude_mass h.1.1).le ?_⟩
  intro φ dφ hφ ht hnn hl
  have he := (hi φ dφ hφ ht hnn hl).2
  have hk : 0 ≤ ∫ x in phase F, φ x * (kineticDensity F x -
      gradientSq (d := d) du x) / magnitude F x ∂D.vol := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem₀ (phase_nullMeasurable h.1.1.1),
      ae_restrict_of_ae h.1.1.2.2,ae_restrict_of_ae hc] with x hx hr hx'
    exact div_nonneg (mul_nonneg (hnn x) (sub_nonneg.mpr
      (angular_nonneg hx hr hx'))) (Real.sqrt_nonneg _)
  have hpos : 0 ≤ -(∫ x, gradPair d dφ du x ∂D.vol) + Λ * ∫ x, φ x * magnitude F x ∂D.vol :=
    hk.trans he
  linarith only [hpos]

end Variation

end HubbardRegion
