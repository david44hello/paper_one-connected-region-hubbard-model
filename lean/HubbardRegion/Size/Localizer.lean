-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Copy
public import HubbardRegion.Size.Seed

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth
variable {d : Dim} {j N : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [T2Space X] {D : Geometry d X} {G : Field d X j}
  {A : Set X} {R r s t : ℝ} {p : Space d}

open Variation Ortho Contact Radial HubbardSurface.Sec1
variable {Λ K V C c : ℝ} {u : X → ℝ}

open Closure
variable {U : Set (Space d)} {χ : X → ℝ} {dχ : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

structure Localizer (D : Geometry d X) (p : Space d) (r s K : ℝ)
    (χ : X → ℝ) (dχ : Fin d.toNat → X → ℝ) : Prop where
  smooth : Multiplier D χ dχ
  range : ∀ x, χ x ∈ Set.Icc 0 1
  inner : ∀ x ∈ localBall D p s, χ x = 1
  outer : ∀ x ∉ localBall D p r, χ x = 0 ∧ ∀ k, dχ k x = 0
  deriv : ∀ k x, ‖dχ k x‖ ≤ K
  copy : ∀ {j : ℕ} (F : Field d X j), Admissible D F →
    ∃ H : Field d (Space d) j, SobolevTuple (whole d) H ∧ RankOne (whole d) H ∧
      gram (whole d) H = gram D (weighted F χ dχ) ∧
      kinetic (whole d) H = kinetic D (weighted F χ dχ) ∧
      volume (phase H) = D.vol (phase (weighted F χ dχ))

lemma localizer_of_bump (h : Atlas D R) (hr : r ≤ R) (hs : s ≤ r)
    (hφ : InteriorTest (Metric.ball p r) φ) (h₀ : ∀ x, φ x ∈ Set.Icc 0 1)
    (h₁ : ∀ x ∈ Metric.ball p s, φ x = 1)
    (hK : ∀ x k, ‖fderiv ℝ φ x (axis (d := d) k)‖ ≤ K) :
    ∃ χ dχ, Localizer D p r s K χ dχ := by
  obtain ⟨U,hd,hh⟩ := h.around p
  have hu := (Metric.ball_subset_ball hr).trans hh
  obtain ⟨ψ,dψ,hm,hsec,he⟩ := lower_cut h hd hr hu hφ
  refine ⟨ψ,dψ,hm,?_,?_,?_,?_,fun _ hf => copy_weight h hd hu hφ hm he hf⟩
  · intro x
    obtain ⟨y,_,hy,_⟩ := hsec x
    rw [hy]
    exact h₀ _
  · rintro _ ⟨y,hy,rfl⟩
    exact (he _ (hu (Metric.ball_subset_ball hs hy))).1.trans (h₁ y hy)
  · intro x hx
    obtain ⟨y,hy,hv,hg⟩ := hsec x
    have hn : y ∉ tsupport φ := fun hz => hx ⟨y,hφ.2.2 hz,hy⟩
    exact ⟨hv.trans (image_eq_zero_of_notMem_tsupport hn),
      fun i => (hg i).trans (by simp [partialχ,fderiv_of_notMem_tsupport ℝ hn])⟩
  intro k x
  obtain ⟨y,_,_,hy⟩ := hsec x
  rw [hy]
  exact hK _ _

namespace Localizer

lemma shrinks (h : Localizer D p r s K χ dχ) (hA : Atlas D R) (G : Field d X j) :
    Shrinks D G (weighted G χ dχ) :=
  ⟨χ,(hA.down_cont h.smooth.smooth.continuous).aemeasurable,
    Eventually.of_forall fun x => ⟨h.range x,fun _ => rfl⟩⟩

lemma inside (h : Localizer D p r s K χ dχ) (G : Field d X j) :
    phase (weighted G χ dχ) ⊆ localBall D p r := by
  intro x hx
  by_contra hn
  simp [phase,density,weighted,(h.outer x hn).1] at hx

lemma mass (h : Localizer D p r s K χ dχ) (hA : Atlas D R) (hg : SobolevTuple D G) :
    (∫ x in localBall D p s, density G x ∂D.vol) ≤
      ∫ x, density (weighted G χ dχ) x ∂D.vol := by
  refine le_trans ?_ (setIntegral_le_integral (density_integrable (h.smooth.mul hA hg))
    (s := localBall D p s) (Eventually.of_forall (density_nonneg _)))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (ball_meas hA p s)] with x hx
  simp [density,weighted,h.inner x hx]

lemma error (h : Localizer D p r s K χ dχ) (hA : Atlas D R) (hg : SobolevTuple D G) :
    (∫ x, gradientSq (d := d) dχ x * density G x ∂D.vol) ≤
      (d.toNat:ℝ)*K^2 * ∫ x in localBall D p r, density G x ∂D.vol := by
  rw [← integral_const_mul,← integral_indicator (ball_meas hA p r)]
  refine integral_mono (h.smooth.int hA hg)
    (((density_integrable hg).const_mul _).indicator (ball_meas hA p r)) fun x => ?_
  by_cases hx : x ∈ localBall D p r
  · rw [Set.indicator_of_mem hx]
    refine mul_le_mul_of_nonneg_right ?_ (density_nonneg G x)
    calc
      _ ≤ ∑ _ : Fin d.toNat, K^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h.deriv i x) 2
      _ = _ := by simp
  simp [Set.indicator_of_notMem hx,gradientSq,(h.outer x hx).2]

end Localizer

end Size

end HubbardRegion
