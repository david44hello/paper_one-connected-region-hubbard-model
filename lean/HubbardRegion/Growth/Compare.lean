-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Growth.Point

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Growth
open Ortho Variation Closure
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {x : X}

/-- A multiplier that vanishes on S and equals one off T. -/
structure Trims (D : Geometry d X) (F G : Field d X j) (S T : Set X) (L : ℝ) : Prop where
  sobolev : SobolevTuple D G
  contracts : Shrinks D F G
  inside : phase G ⊆ phase F \ S
  outside : ∀ x ∉ T, (∀ i, G.value i x = F.value i x) ∧
    (∀ i k, G.grad i k x = F.grad i k x)
  bound : ∀ x ∈ T, ∃ (a b : ℝ) (e : Fin d.toNat → ℝ),
    a ∈ Set.Icc 0 1 ∧ b = 1-a^2 ∧ (∀ k, |e k| ≤ a*L) ∧
    (∀ i, G.value i x = b • F.value i x) ∧
    (∀ i k, G.grad i k x = b • F.grad i k x + e k • F.value i x)

variable {S T : Set X} {L Λ : ℝ}

lemma Trims.loss (h : Trims D F G S T L) (hf : SobolevTuple D F) (ht : MeasurableSet T) :
    (∫ x, density F x - density G x ∂D.vol) ≤ ∫ x in T, density F x ∂D.vol := by
  rw [← integral_indicator ht]
  refine integral_mono ((density_integrable hf).sub (density_integrable h.sobolev))
    ((density_integrable hf).indicator ht) fun x => ?_
  change density F x - density G x ≤ T.indicator _ x
  by_cases hx : x ∈ T
  · rw [Set.indicator_of_mem hx]
    exact sub_le_self _ (density_nonneg G x)
  · simp [Set.indicator_of_notMem hx,density,(h.outside x hx).1]

lemma Trims.kinetic (h : Trims D F G S T L) (hf : Admissible D F) (ht : MeasurableSet T) :
    HubbardRegion.kinetic D G ≤ HubbardRegion.kinetic D F +
      (d.toNat:ℝ) * L^2 * ∫ x in T, density F x ∂D.vol := by
  let c := (d.toNat:ℝ) * L^2
  let e := T.indicator (fun x => c * density F x)
  have hi : Integrable e D.vol := ((density_integrable hf.1).const_mul c).indicator ht
  have hk := integrable_cost hf.1
  have hn : 0 ≤ᵐ[D.vol] e := Eventually.of_forall (Set.indicator_nonneg fun x _ =>
    mul_nonneg (by unfold c; positivity) (density_nonneg F x))
  have hle : kineticDensity G ≤ᵐ[D.vol.restrict (phase G)] fun x => kineticDensity F x + e x := by
    filter_upwards [ae_restrict_mem₀ (phase_nullMeasurable h.sobolev),
      ae_restrict_of_ae hf.2.2] with x hx hr
    by_cases hm : x ∈ T
    · obtain ⟨a,b,v,ha,hb,hv,h1,h2⟩ := h.bound x hm
      rw [show e x = c * density F x from Set.indicator_of_mem hm _]
      exact weighted_cost hx (h.inside hx).1 hr ha hb hv h1 h2
    · obtain ⟨h1,h2⟩ := h.outside x hm
      simp only [e,Set.indicator_of_notMem hm,add_zero,kineticDensity,project,density,h1,h2,le_refl]
  refine (integral_mono_ae (integrable_cost h.sobolev).integrableOn (hk.add hi).integrableOn
    hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hk.integrableOn hi.integrableOn]
  apply add_le_add (setIntegral_mono_set hk.integrableOn
    (Eventually.of_forall (kineticDensity_nonneg F)) (Eventually.of_forall fun _ hx =>
      (h.inside hx).1))
  exact (setIntegral_le_integral hi hn).trans_eq (by
    unfold e
    rw [integral_indicator ht,integral_const_mul])

theorem phase_cost [NeZero j] (hf : MinimalInside D F Λ)
    (h : Trims D F G S T L) (hs : MeasurableSet S) (ht : MeasurableSet T)
    (htm : (∫ x in T, density F x ∂D.vol) ≤ 1/2) :
    exchangeDensity d.toNat * D.vol.real (S ∩ phase F) ≤
      2 * ((d.toNat:ℝ) * L^2 + Λ) * ∫ x in T, density F x ∂D.vol := by
  have hcmp := (sharp_variation hf h.sobolev h.contracts (h.loss hf.1.1.1 ht) htm).2
  have hp := (Phys.exchange_density_tendsto d.toNat (by cases d <;> decide)).2
  have he := measureReal_sdiff_add_inter hs hf.1.2.1
  rw [Set.inter_comm] at he
  have hv := measureReal_mono h.inside (ne_top_of_le_ne_top hf.1.2.1
    (measure_mono Set.sdiff_subset))
  have hk : kinetic D F ≤ Λ :=
    (le_add_of_nonneg_right (mul_nonneg hp.le ENNReal.toReal_nonneg)).trans hf.2.1
  have hn : 0 ≤ ∫ x in T, density F x ∂D.vol := integral_nonneg (density_nonneg F)
  have hx := mul_le_mul_of_nonneg_left ((h.kinetic hf.1.1 ht).trans
    (add_le_add_left hk _)) hn
  have hy := mul_le_mul_of_nonneg_right htm
    (mul_nonneg (show 0 ≤ (d.toNat:ℝ) * L^2 by positivity) hn)
  unfold energy at hcmp
  simp only [measureReal_def] at hv he ⊢
  linarith only [hcmp,hx,hy,h.kinetic hf.1.1 ht,
    mul_le_mul_of_nonneg_left (show (D.vol (phase G)).toReal +
      (D.vol (S ∩ phase F)).toReal ≤ (D.vol (phase F)).toReal by linarith only [hv,he]) hp.le]

end Growth

end HubbardRegion
