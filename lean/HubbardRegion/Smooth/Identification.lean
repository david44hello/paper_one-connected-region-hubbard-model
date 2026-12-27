-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Density

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Smooth
open Closure
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {S : ℕ → X → Spinor} {f : X → Spinor}

/-- Pointwise convergence under a common square-integrable bound. -/
structure Dominated (μ : Measure X) (S : ℕ → X → Spinor) (f : X → Spinor) : Prop where
  lp : ∀ n, MemLp (S n) 2 μ
  limit : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (f x))
  bound : ∃ b : X → ℝ, MemLp b 2 μ ∧ ∀ᵐ x ∂μ, ∀ n, ‖S n x‖ ≤ b x

lemma Dominated.mem (h : Dominated μ S f) : MemLp f 2 μ := by
  obtain ⟨b,hb,hb'⟩ := h.bound
  apply hb.mono (aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (h.lp n).aemeasurable) h.limit).aestronglyMeasurable
  filter_upwards [h.limit,hb'] with x hx hh
  exact (le_of_tendsto hx.norm (Eventually.of_forall hh)).trans (le_abs_self _)

lemma Dominated.lift {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {g : Y → X}
    (h : Dominated μ S f) (hg : MeasurePreserving g ν μ) :
    Dominated ν (fun n => S n ∘ g) (f ∘ g) := by
  obtain ⟨b,hb,hb'⟩ := h.bound
  exact ⟨fun n => (h.lp n).comp_measurePreserving hg, hg.quasiMeasurePreserving.ae h.limit,
    b ∘ g,hb.comp_measurePreserving hg,hg.quasiMeasurePreserving.ae hb'⟩

lemma Dominated.test (h : Dominated μ S f) {φ : X → ℝ} (hφ : MemLp φ 2 μ) :
    Tendsto (fun n => ∫ x, φ x • S n x ∂μ) atTop (𝓝 (∫ x, φ x • f x ∂μ)) := by
  obtain ⟨b,hb,hb'⟩ := h.bound
  refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖ * b x)
    (fun n => hφ.aestronglyMeasurable.smul (h.lp n).aestronglyMeasurable)
    (hφ.norm.integrable_mul hb) ?_ ?_
  · intro n
    filter_upwards [hb'] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _)
  · exact h.limit.mono fun _ hx => tendsto_const_nhds.smul hx

variable {d : Dim} {j : ℕ} {D : Geometry d X} {U : Set (Space d)}
  {F : Field d X j} {G : ℕ → Field d X j}

lemma identify_gradient (hc : Chart D U) (hf : SobolevTuple D F)
    (hg : ∀ n, SobolevTuple D (G n)) (i : Fin j) (a : Fin d.toNat)
    (hv : Dominated D.vol (fun n => (G n).value i) (F.value i))
    (hd : Dominated D.vol (fun n => (G n).grad i a) f) :
    f =ᵐ[D.vol] F.grad i a := by
  have hz : ∀ᵐ x ∂volume, x ∈ U → f (D.cover x) - F.grad i a (D.cover x) = 0 := by
    have h₁ := (hd.lift hc.2).mem
    have h₂ := ((lift_interior hc hf i).2 a).1
    apply hc.1.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · apply locallyIntegrableOn_of_locallyIntegrable_restrict
      exact (h₁.sub h₂).locallyIntegrable (by norm_num)
    intro φ hφ ht hU
    have htest : OAI.Bernoulli.Test U φ := ⟨hφ,ht,hU⟩
    have hlim := (hd.lift hc.2).test htest.memLp
    have hlim' := ((hv.lift hc.2).test (htest.memLp_directional (axis (d := d) a))).neg
    have he := tendsto_nhds_unique hlim (hlim'.congr (fun n =>
      (((lift_interior hc (hg n) i).2 a).2 φ htest).symm))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (fun x hx => by rw [htest.eq_zero_outside hx,zero_smul])]
    simp only [smul_sub]
    have hi₁ := memLp_one_iff_integrable.mp (htest.memLp.smul h₁)
    have hi₂ := memLp_one_iff_integrable.mp (htest.memLp.smul h₂)
    exact (integral_sub hi₁ hi₂).trans (sub_eq_zero.mpr
      (he.trans (((lift_interior hc hf i).2 a).2 φ htest).symm))
  have h := chart_zero hc (show MemLp (0 : X → Spinor) 2 D.vol from MemLp.zero) (hd.mem.sub ((hf i).2 a).1)
    (by
      filter_upwards [ae_restrict_mem hc.1.measurableSet,ae_restrict_of_ae hz] with x hx hx' _
      exact hx' hx)
  filter_upwards [h] with x hx
  exact sub_eq_zero.mp (hx rfl)

end Smooth

end HubbardRegion
