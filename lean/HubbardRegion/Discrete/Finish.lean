-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Field

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {d : Dim} {j : ℕ} {X : Type} [AddCommGroup X] [MeasurableSpace X]
  {D : Geometry d X} {B : Set X} {p v q b : ℝ}
variable {w : ℕ → Datum X} {u : X → Spinor}

lemma exchange_pos (d : Dim) : 0 < exchangeDensity d.toNat :=
  (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat (by cases d <;> decide)).2

omit [AddCommGroup X] in
lemma sharp {F : Field d X j} (hp : 0 < p)
    (h : kinetic D F ≤ alpha d * (q/p)) : p / alpha d * kinetic D F ≤ q := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (alpha_pos d)]
  rw [← mul_div_assoc,le_div_iff₀ hp] at h
  linarith only [h]

theorem finish {k : ℕ → ℕ} (hk : StrictMono k) (hw : Sequence D B j (w ∘ k) p v q)
    (h : DensityLimit D j (w ∘ k) p q u)
    {F : Field d X j} (hf : Competitor D F) (hsub : phase F ⊆ positive u)
    (hkin : kinetic D F ≤ alpha d * (q/p)) (hb : b = q + exchangeDensity d.toNat * v) :
    CompactConclusion D j p b (fun n => (w n).ρ) (fun n => (w n).cells) := by
  let A := positive u
  have hv : D.vol A ≤ ENNReal.ofReal v := volume_lower hw h
  have ht : D.vol A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  have hA : (D.vol A).toReal ≤ v := by
    simpa only [ENNReal.toReal_ofReal hw.volume_nonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  have hF : (D.vol (phase F)).toReal ≤ (D.vol A).toReal :=
    ENNReal.toReal_mono ht (measure_mono hsub)
  have hm := Ortho.phase_nullMeasurable hf.1.1
  have he : (D.vol (phase F)).toReal + (D.vol (A \ phase F)).toReal = (D.vol A).toReal := by
    have hs := measure_inter_add_sdiff₀ A hm
    rw [Set.inter_eq_self_of_subset_right hsub] at hs
    rw [← ENNReal.toReal_add hf.2.1 (ne_top_of_le_ne_top ht (measure_mono Set.sdiff_subset)),hs]
  have hc := sharp hw.pos.1 hkin
  have ha := exchange_pos d
  have hp : p / alpha d ≤ 1 := (div_le_one (alpha_pos d)).mpr hw.pos.2
  have hl : p / alpha d * energy D F + exchangeDensity d.toNat * (D.vol (A \ phase F)).toReal ≤ b := by
    rw [energy,hb,mul_add]
    have he' := mul_le_mul_of_nonneg_left (he.trans_le hA) ha.le
    linarith only [hc,he',mul_le_mul_of_nonneg_right hp
      (mul_nonneg ha.le (ENNReal.toReal_nonneg (a := D.vol (phase F))))]
  obtain ⟨du,hdu,hc'⟩ := h.cost
  have hqb : q ≤ b := by rw [hb]; exact le_add_of_nonneg_right (mul_nonneg ha.le hw.volume_nonneg)
  refine ⟨k,square u,F,hk,h.mem.integrable_norm_pow (p := 2) (by decide),fun _ => sq_nonneg _,
    h.limit,h.mass,⟨du,hdu,hc'.trans (div_le_div_of_nonneg_right hqb hw.pos.1.le)⟩,
    hf,hsub,ht,hl,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (cost_le hf) (div_nonneg hw.pos.1.le (alpha_pos d).le)).trans
      ((le_add_of_nonneg_right (mul_nonneg ha.le ENNReal.toReal_nonneg)).trans hl)
  intro hα hcost
  rw [hα,div_self (alpha_pos d).ne',one_mul] at hc hl
  have heq : energy D F = cost D j := le_antisymm
    ((le_add_of_nonneg_right (mul_nonneg ha.le ENNReal.toReal_nonneg)).trans (hl.trans_eq hcost)) (cost_le hf)
  have hv' : v ≤ (D.vol (phase F)).toReal := by
    rw [energy] at heq
    apply le_of_mul_le_mul_left _ ha
    linarith only [heq,hcost,hb,hc]
  have hvol : D.vol (phase F) = ENNReal.ofReal v := by
    rw [← le_antisymm (hF.trans hA) hv',ENNReal.ofReal_toReal hf.2.1]
  refine ⟨⟨hf,heq⟩,(ae_eq_of_subset_of_measure_ge hsub (hv.trans_eq hvol.symm) hm ht).symm,?_⟩
  refine Pieces.phase_symmDiff (fun n => (hw.est n).cells.nullMeasurableSet) hm hf.2.1
    (by rw [hvol]; exact volume_limit hw) ?_
  exact (eventually_occupied hw h).mono fun x hx hy => hx (hsub hy)

end Discrete

end HubbardRegion
