-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Dilation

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

lemma norm_scale (F : Field d (Space d) j) (hr : 0 < r) (x : Space d) :
    density (inflate F r) x = r^d.toNat * density F (r • x) := by
  simp [inflate,density,Finset.mul_sum,norm_smul,mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ r^d.toNat)]

lemma phase_scale (F : Field d (Space d) j) (hr : 0 < r) :
    phase (inflate F r) = (r • ·) ⁻¹' phase F := by
  ext x
  exact (show 0 < density (inflate F r) x ↔ 0 < density F (r • x) by
    rw [norm_scale F hr, mul_pos_iff_of_pos_left (pow_pos hr _)])

lemma zoom_tuple (h : SobolevTuple (whole d) F) (hr : 0 < r) :
    SobolevTuple (whole d) (inflate F r) := by
  let a := Real.sqrt (r^d.toNat)*r
  have ha := Contact.zoom_h1 h hr
  have he (i : Fin j) :
      (inflate F r).value i = fun x => a • (Contact.zoom F r).value i x := by
    funext x
    simp only [a,Contact.zoom,inflate,blowUp,whole,id_eq,zero_add,smul_smul,
      mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]
  intro i
  rw [he]
  refine ⟨(ha i).1.const_smul a,fun b => ?_⟩
  have hg : (inflate F r).grad i b = fun x => a • (Contact.zoom F r).grad i b x := by
    simp only [Contact.zoom,inflate,blowUp,whole,id_eq,zero_add,a]
  rw [hg]
  refine ⟨((ha i).2 b).1.const_smul a,?_⟩
  simpa only [Function.comp_def,RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.ofReal_eq_complex_ofReal] using weak_smul ((ha i).2 b).2 (a:ℂ)

lemma dilated_competitor (hf : Competitor (whole d) F) (hr : 0 < r) :
    Competitor (whole d) (inflate F r) := by
  refine competitor_iff.mpr ⟨⟨zoom_tuple hf.1.1 hr,(dilation_gram hr F).trans hf.1.2.1,?_⟩,?_⟩
  · have hm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) hr.ne'
    filter_upwards [hm.ae hf.1.2.2] with x hx
    obtain ⟨w,hw⟩ := hx
    refine ⟨Real.sqrt (r^d.toNat) • w,fun i => ?_⟩
    obtain ⟨z,hz⟩ := hw i
    refine ⟨z,?_⟩
    change Real.sqrt (r^d.toNat) • F.value i (r • x) = _
    rw [hz,smul_comm]
  change volume (phase (inflate F r)) ≠ ⊤
  rw [phase_scale _ hr,dilation_volume hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.1

lemma projection_scale (F : Field d (Space d) j) (hr : 0 < r) (x : Space d) (v : Spinor) :
    project (inflate F r) x v = project F (r • x) v := by
  let a := Real.sqrt (r^d.toNat)
  have ha : a^2 = r^d.toNat := Real.sq_sqrt (by positivity)
  have he (w : Spinor) :
      ⟪a • w,v⟫_ℂ • (a • w) = ((r^d.toNat:ℝ):ℂ) • (⟪w,v⟫_ℂ • w) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a w,inner_smul_left,smul_smul,smul_smul,
      RCLike.ofReal_eq_complex_ofReal,Complex.conj_ofReal,← ha,Complex.ofReal_pow]
    congr 1
    ring
  rw [project,norm_scale F hr,project,Complex.ofReal_mul,mul_inv_rev]
  simp only [inflate,show Real.sqrt (r^d.toNat) = a from rfl,he,← Finset.smul_sum]
  rw [mul_smul,inv_smul_smul₀ (by exact Complex.ofReal_ne_zero.mpr (by positivity : r^d.toNat ≠ 0))]

lemma project_real (F : Field d (Space d) j) (x : Space d) (a : ℝ) (v : Spinor) :
    project F x (a • v) = a • project F x v := by
  simp only [project,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,
    mul_smul,← Finset.smul_sum]
  rw [smul_comm]

lemma kinetic_scale (F : Field d (Space d) j) (hr : 0 < r) (x : Space d) :
    kineticDensity (inflate F r) x = (r^d.toNat * r^2) * kineticDensity F (r • x) := by
  simp only [kineticDensity,Finset.mul_sum,projection_scale F hr]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [inflate,project_real,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity : 0 ≤ r^d.toNat)]
  ring

end Size

end HubbardRegion
