-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.Loss
public import HubbardRegion.Existence.Attainment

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

/-- A box minimizer can be compared to every orthonormal competitor
whose phase is contained in its original phase, up to a null set. -/
def MinimalInside (D : Geometry d X) (F : Field d X j) (Λ : ℝ) : Prop :=
  Competitor D F ∧ energy D F ≤ Λ ∧ ∀ H : Field d X j, Competitor D H →
    (∀ᵐ x ∂D.vol, x ∈ phase H → x ∈ phase F) → energy D F ≤ energy D H

lemma inside_of_min {Λ : ℝ} (hf : Minimizes D F) (he : cost D j ≤ Λ) :
    MinimalInside D F Λ :=
  ⟨hf.1, hf.2.trans_le he, fun _ h _ => (minimizes_iff.mp hf).2 _ h⟩

lemma inside_whole {F : Field d (Space d) j} (hf : wholeOrBox d j F) :
    MinimalInside (whole d) F (boxCost d j 1) := by
  obtain ⟨W, hw, hw'⟩ := Direct.box_minimizer d j 1 le_rfl (Pieces.cube_rellich d 1 le_rfl)
  rcases hf with h|⟨M,hM,h,hE⟩
  · exact inside_of_min h ((cost_le hw.1).trans_eq hw')
  refine ⟨h.1,hE.trans_le ((Slab.box_cost_le (Slab.box_mono hM hw)).trans_eq hw'),
    fun H hh hsub => hE.trans_le (Slab.box_cost_le ⟨hh,?_⟩)⟩
  filter_upwards [h.2,hsub] with x hx hx' hm
  exact hx (hx' hm)

lemma Shrinks.phase_le (h : Shrinks D F G) : ∀ᵐ x ∂D.vol, x ∈ phase G → x ∈ phase F := by
  obtain ⟨a,_,ha⟩ := h
  filter_upwards [ha] with x hx hg
  by_contra hf
  simp [phase,density,hx.2,zero_off_phase F hf] at hg

lemma Shrinks.rank (h : Shrinks D F G) (hr : RankOne D F) : RankOne D G := by
  obtain ⟨a,_,ha⟩ := h
  filter_upwards [ha,hr] with x hx hw
  obtain ⟨w,hw⟩ := hw
  refine ⟨w, fun i => ?_⟩
  obtain ⟨z,hz⟩ := hw i
  refine ⟨↑(a x) * z, ?_⟩
  rw [hx.2, hz, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  rfl

theorem sharp_variation [NeZero j] {Λ τ : ℝ} (hf : MinimalInside D F Λ)
    (hg : SobolevTuple D G) (h : Shrinks D F G)
    (hl : (∫ x, density F x - density G x ∂D.vol) ≤ τ) (ht : τ ≤ 1/2) :
    kinetic D F - kinetic D G ≤ Λ * τ ∧
    energy D F ≤ energy D G + 2 * τ * kinetic D G := by
  have tn := (loss_norm hf.1.1 hg h).trans hl
  have tz := (norm_nonneg _).trans tn
  have hv := measure_mono_ae h.phase_le
  have hv' := ne_top_of_le_ne_top hf.1.2.1 hv
  have hr := h.rank hf.1.1.2.2
  obtain ⟨A,hA,hn⟩ := sharp_correction (gram_pos hg) (tn.trans ht)
  have hsub := measure_mono (μ := D.vol) (corrected_phase A G)
  have ha : Competitor D (corrected A G) :=
    competitor_iff.mpr ⟨⟨corrected_h1 hg A,(corrected_gram hg A).trans hA,corrected_rank hr A⟩,
      ne_top_of_le_ne_top hv' hsub⟩
  have he := hf.2.2 _ ha (h.phase_le.mono fun x hx hm => hx (corrected_phase A G hm))
  have hd := (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat (by cases d <;> decide)).2
  have hK := kinetic_mix A hg hr
  have hfg := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf.1.2.1 hv) hd.le
  have hga := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hv' hsub) hd.le
  have hkb : 0 ≤ kinetic D G := integral_nonneg (kineticDensity_nonneg _)
  have hkc : 0 ≤ kinetic D (corrected A G) := integral_nonneg (kineticDensity_nonneg _)
  have heq : (1 - τ) * kinetic D (corrected A G) ≤ kinetic D G := by
    refine (mul_le_mul (show 1-τ ≤ 1-‖gram D G - 1‖ by linarith) hK hkc
      (by linarith)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hkb hn
  have h1 := hf.2.1
  unfold energy at he h1 ⊢
  have h2 : kinetic D F ≤ kinetic D (corrected A G) := by linarith only [he,hga,hfg]
  have h3 : kinetic D F ≤ Λ :=
    (le_add_of_nonneg_right (mul_nonneg hd.le ENNReal.toReal_nonneg)).trans h1
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - τ by linarith),
      heq,mul_le_mul_of_nonneg_right h3 tz]
  · have h4 : kinetic D (corrected A G) ≤ 2 * kinetic D G := by
      nlinarith only [heq,mul_le_mul_of_nonneg_right ht hkc]
    linarith only [he, hga, heq, mul_le_mul_of_nonneg_left h4 tz]

end Variation

end HubbardRegion
