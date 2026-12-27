-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Charge
public import HubbardRegion.Size.Surface

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

open Ortho
open scoped ComplexOrder
variable {c C : ℝ}
lemma fraction_scale (hf : SobolevTuple (whole d) F) (hr : 0 < r) :
    energy (whole d) (inflate F r) =
      r^2 * kinetic (whole d) F + (exchangeDensity d.toNat * (volume (phase F)).toReal) /
        r^d.toNat := by
  rw [energy,Direct.kinetic_eq Closure.chart_whole (zoom_tuple hf hr),
    Direct.kinetic_eq Closure.chart_whole hf,phase_scale F hr]
  simp only [whole,dilation_volume hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (r^d.toNat)⁻¹)]
  simp_rw [kinetic_scale F hr]
  rw [integral_const_mul,Contact.scale_integral hr (kineticDensity F),smul_eq_mul]
  field_simp

lemma inflate_rank (hf : RankOne (whole d) F) (hr : 0 < r) :
    RankOne (whole d) (inflate F r) := by
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) hr.ne'
  filter_upwards [hm.ae hf] with x hx
  obtain ⟨w,hw⟩ := hx
  refine ⟨Real.sqrt (r^d.toNat) • w,fun i => ?_⟩
  obtain ⟨z,hz⟩ := hw i
  refine ⟨z,?_⟩
  change Real.sqrt (r^d.toNat) • F.value i (r • x) = _
  rw [hz,smul_comm]

lemma charge_bulk [NeZero j] (h : Bounds d c C)
    (hs : SobolevTuple (whole d) F) (hr : RankOne (whole d) F)
    (hfin : volume (phase F) ≠ ⊤) (hh : (1-gram (whole d) F).PosSemidef) :
    kappaConst d * (gram (whole d) F).trace.re ≤ energy (whole d) F := by
  obtain ⟨n,_,he⟩ := charge hs hr hfin hh (kappaConst d)
  have hx := mul_nonneg h.pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) (exponent d))
  linarith only [he,h.all n,hx]

lemma pressure [NeZero j] (h : Bounds d c C)
    (hs : SobolevTuple (whole d) F) (hr : RankOne (whole d) F)
    (hfin : volume (phase F) ≠ ⊤) (hh : (1-gram (whole d) F).PosSemidef) (hm : 0 < μ) :
    μ * (gram (whole d) F).trace.re ≤ kinetic (whole d) F +
      fermiL1 d * μ ^ (1+d.toReal/2) * (volume (phase F)).toReal := by
  let r := Real.sqrt (kappaConst d / μ)
  have hk := kappaConst_pos d
  have hp : 0 < r := by unfold r; positivity
  have he : r^2 = kappaConst d / μ := Real.sq_sqrt (by positivity)
  have hf : volume (phase (inflate F r)) ≠ ⊤ := by
    rw [phase_scale F hp,dilation_volume hp]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hx := charge_bulk h (zoom_tuple hs hp) (inflate_rank hr hp) hf
    (by rw [dilation_gram hp]; exact hh)
  rw [dilation_gram hp,fraction_scale hs hp] at hx
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [mul_add,← mul_assoc, (eq_div_iff hm.ne').mp he,← mul_assoc _ (fermiL1 d * _),
    chemical_scale hp μ hm he]
  rw [div_eq_mul_inv] at hx
  linarith only [hx]

theorem localized_surface [NeZero j] (h : Bounds d c C)
    (hs : SobolevTuple (whole d) F) (hr : RankOne (whole d) F)
    (hfin : volume (phase F) ≠ ⊤) (hh : (1-gram (whole d) F).PosSemidef) :
    let v := (volume (phase F)).toReal
    kappaConst d * (gram (whole d) F).trace.re + surfaceFactor d c * min v (v^exponent d) ≤
      energy (whole d) F := by
  obtain ⟨G,p,hG,hR,hsub,hk,hp,hν,htr⟩ := diagonalize hs hr hh
  have hn (i) : 0 ≤ level (whole d) G i := integral_nonneg (part_nonneg G i)
  obtain ⟨S,b,hb,hl⟩ := choose_level p _ hν hn (kappaConst d)
  have hv := measure_mono (μ := volume) hsub
  have hcost := subfamily_cost hG hR (ne_top_of_le_ne_top hfin hv) hp S b hb
  rw [htr,← level_sum hG] at hl
  have hq : 0 ≤ ∑ i ∈ S, b i^2 * level (whole d) G i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hn _)
  have hu := (h.all _).trans (hcost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hfin hv) (exchangeDensity_pos d).le)))
  have ht := surface_trade h.pos ENNReal.toReal_nonneg (Nat.cast_nonneg _) hq hu
  dsimp only [energy,whole] at *
  linarith only [ht,hl,hk]

end Size

end HubbardRegion
