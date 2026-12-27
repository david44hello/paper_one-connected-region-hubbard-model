-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Center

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
  [IsLocallyFiniteMeasure D.vol]

omit [T2Space X] [IsLocallyFiniteMeasure D.vol] [TopologicalSpace X]
  [OpensMeasurableSpace X] in
lemma transport {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hc : Chart D U) {v : X → Y} (hv : AEStronglyMeasurable v D.vol) {g : Space d → Y}
    (he : ∀ x ∈ U, v (D.cover x) = g x) (hz : ∀ x ∉ U, g x = 0) :
    ∫ x, v x ∂D.vol = ∫ x, g x := by
  have hv' : AEStronglyMeasurable v (Measure.map D.cover (volume.restrict U)) := by
    rwa [hc.2.map_eq]
  rw [← hc.2.map_eq,integral_map hc.2.measurable.aemeasurable hv',
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact integral_congr_ae ((ae_restrict_mem hc.1.measurableSet).mono he)

lemma smooth_scalar (h : Atlas D R) (hc : HasCompactSupport u)
    (hs : ContDiff ℝ ∞ (u ∘ D.cover))
    (he : ∀ k x, du k (D.cover x) = fderiv ℝ (u ∘ D.cover) x (axis (d := d) k)) :
    RealSobolev D u du := by
  refine ⟨(h.down_cont hs.continuous).memLp_of_hasCompactSupport hc, fun a => ⟨?_,?_⟩⟩
  · have hd : Continuous (du a) := by
      apply h.down_cont
      simp only [Function.comp_def,he]
      exact (hs.continuous_fderiv (by simp)).clm_apply continuous_const
    apply hd.memLp_of_hasCompactSupport
    refine HasCompactSupport.intro hc.isCompact (fun x hx => ?_)
    obtain ⟨y,rfl⟩ := h.onto x
    have hy : y ∉ tsupport (u ∘ D.cover) :=
      fun hy => hx ((tsupport_comp_subset_preimage u h.cont) hy)
    rw [he,fderiv_of_notMem_tsupport ℝ hy]
    rfl
  · intro ψ hψ hψc
    simp_rw [he]
    let v := axis (d := d) a
    have hd := (hψ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
    have hd' := (hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hd.mul hs.continuous).integrable_of_hasCompactSupport (hψc.fderiv_apply ℝ v).mul_right)
      ((hψ.continuous.mul hd').integrable_of_hasCompactSupport hψc.mul_right)
      ((hψ.continuous.mul hs.continuous).integrable_of_hasCompactSupport hψc.mul_right)
      (fun x _ => hψ.differentiable (by simp) x)
      (fun x _ => hs.differentiable (by simp) x)

lemma descend_test (h : Atlas D R) (hd : Density.Domain D U) (hr : r ≤ R)
    (hs : Metric.ball 0 r ⊆ U) (hφ : InteriorTest (Metric.ball 0 r) φ) :
    ∃ (ψ : X → ℝ) (dψ : Fin d.toNat → X → ℝ), RealSobolev D ψ dψ ∧
      HasCompactSupport ψ ∧ (∃ K, LipschitzWith K (ψ ∘ D.cover)) ∧
      (∀ x ∈ U, ψ (D.cover x) = φ x ∧
        ∀ k, dψ k (D.cover x) = fderiv ℝ φ x (axis (d := d) k)) ∧
      ((∀ x, 0 ≤ φ x) → ∀ x, 0 ≤ ψ x) := by
  obtain ⟨σ,hσ,hm,hc,he⟩ := h.descend hr hφ.1 hφ.2.1 hφ.2.2
  let ψ := φ ∘ σ
  let dψ := fun k y => fderiv ℝ φ (σ y) (axis (d := d) k)
  have hcomp : HasCompactSupport ψ := by
    apply HasCompactSupport.intro (hφ.2.1.isCompact.image h.cont)
    exact fun x hx => image_eq_zero_of_notMem_tsupport (f := φ) (x := σ x)
      (fun hz => hx ⟨_,hz,hσ _⟩)
  have hder (k x) : dψ k (D.cover x) = fderiv ℝ (ψ ∘ D.cover) x (axis (d := d) k) :=
    congrArg (fun A : Space d →L[ℝ] ℝ => A (axis (d := d) k)) (he x).symm
  refine ⟨ψ,dψ,smooth_scalar h hcomp hc hder,hcomp,?_,?_,fun hn y => hn _⟩
  · obtain ⟨K,hK⟩ := hφ.1.lipschitzWith_of_hasCompactSupport hφ.2.1 (by simp)
    refine ⟨K,lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable (by simp)) (fun x => ?_)⟩
    change ‖fderiv ℝ (φ ∘ σ ∘ D.cover) x‖ ≤ (K : ℝ)
    rw [he]
    exact norm_fderiv_le_of_lipschitz ℝ hK
  · intro x hx
    by_cases hmem : D.cover x ∈ localBall D 0 r
    · have hi := hd.inj (hs (hm _ hmem)) hx (hσ _)
      simp [ψ,dψ,hi]
    have h₁ : x ∉ tsupport φ := fun hz => hmem ⟨x,hφ.2.2 hz,rfl⟩
    have h₂ : σ (D.cover x) ∉ tsupport φ := fun hz => hmem ⟨_,hφ.2.2 hz,hσ _⟩
    simp [ψ,dψ,image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂,
      fderiv_of_notMem_tsupport ℝ h₁,fderiv_of_notMem_tsupport ℝ h₂]

end Contact

end HubbardRegion
