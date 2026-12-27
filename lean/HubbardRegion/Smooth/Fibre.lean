-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Spin

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

abbrev Fibre (j : ℕ) := Fin j → Spinor
abbrev Cone (j : ℕ) := ℝ × Fibre j

def moment (v : Fibre j) : Direction := ∑ i, bloch (v i)
def mass (v : Fibre j) := ∑ i, ‖v i‖ ^ 2
def polar (v : Fibre j) : Direction := ‖moment v‖⁻¹ • moment v

def radiusSq (p : Cone j) := p.1^2 + mass p.2
def score (p : Cone j) := ‖moment p.2‖^2 / (radiusSq p)^2
def weight (p : Cone j) := Real.smoothTransition (4 * score p - 2)
def retract (p : Cone j) : Fibre j := fun i =>
  weight p • pauliProject (polar p.2) (p.2 i)

lemma mass_nonneg (v : Fibre j) : 0 ≤ mass v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma mass_eq_zero (v : Fibre j) : mass v = 0 ↔ v = 0 := by
  rw [mass, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [funext_iff]

lemma radius_pos {p : Cone j} (hp : p ≠ 0) : 0 < radiusSq p := by
  rcases (sq_nonneg p.1).eq_or_lt with h|h
  · have hz : p.1 = 0 := sq_eq_zero_iff.mp h.symm
    have he : mass p.2 ≠ 0 := fun he => hp (Prod.ext hz ((mass_eq_zero p.2).mp he))
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) ((mass_nonneg p.2).lt_of_ne he.symm)
  exact add_pos_of_pos_of_nonneg h (mass_nonneg _)

lemma moment_line {v : Fibre j} {w : Spinor} (hw : ‖w‖ = 1)
    (hv : ∀ i, ∃ z : ℂ, v i = z • w) :
    moment v = mass v • bloch w := by
  unfold moment mass
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨z,hz⟩ := hv i
  rw [hz,bloch_scale,norm_smul,hw,mul_one]

lemma norm_bloch (w : Spinor) : ‖bloch w‖ = ‖w‖^2 := by
  by_cases h : w = 0
  · have hb : bloch 0 = 0 := by simpa using bloch_scale 0 0
    simp [h,hb]
  let z : ℂ := ↑(‖w‖⁻¹)
  have hz : ‖z‖ = ‖w‖⁻¹ := by simp [z]
  have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hb := bloch_norm (z • w) (by rw [norm_smul,hz,inv_mul_cancel₀ hw])
  rw [bloch_scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hz,inv_pow] at hb
  field_simp at hb
  exact hb

lemma moment_le (v : Fibre j) : ‖moment v‖ ≤ mass v := by
  unfold moment mass
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_bloch _)


lemma moment_scale (v : Fibre j) (t : ℝ) : moment (t • v) = t^2 • moment v := by
  unfold moment
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
    bloch_scale, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma radius_scale (p : Cone j) (t : ℝ) : radiusSq (t • p) = t^2 * radiusSq p := by
  simp [radiusSq,Prod.smul_fst,Prod.smul_snd,mass,norm_smul,mul_pow,mul_add,Finset.mul_sum]

lemma score_scale (p : Cone j) {t : ℝ} (ht : t ≠ 0) : score (t • p) = score p := by
  rw [score,score,Prod.smul_snd,moment_scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    radius_scale,mul_pow,mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ ht))

lemma polar_scale (v : Fibre j) {t : ℝ} (ht : t ≠ 0) : polar (t • v) = polar v := by
  rw [polar,polar,moment_scale,norm_smul, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    mul_inv_rev, mul_smul, inv_smul_smul₀ (pow_ne_zero _ ht)]

lemma retract_scale (p : Cone j) {t : ℝ} (ht : t ≠ 0) :
    retract (t • p) = t • retract p := by
  funext i
  rw [Pi.smul_apply,retract,retract,weight,weight,score_scale p ht,Prod.smul_snd,
    Pi.smul_apply,polar_scale _ ht,proj_real,smul_comm]

lemma good_mass {p : Cone j} (hg : 1/4 < score p) :
    p.1^2 < mass p.2 := by
  have hp : p ≠ 0 := by
    rintro rfl
    norm_num [score,radiusSq,mass] at hg
  have hh := (lt_div_iff₀ (pow_pos (radius_pos hp) 2)).mp hg
  have hn := pow_le_pow_left₀ (norm_nonneg _) (moment_le p.2) 2
  unfold radiusSq at hh
  by_contra! h
  nlinarith only [hn,hh,pow_le_pow_left₀ (show 0 ≤ 2*mass p.2 from by
    have := mass_nonneg p.2; positivity) (show 2*mass p.2 ≤ p.1^2 + mass p.2 by linarith) 2]

lemma moment_ne {p : Cone j} (hg : 1/4 < score p) : moment p.2 ≠ 0 := by
  intro hz
  norm_num [score,hz] at hg

lemma polar_unit {v : Fibre j} (h : moment v ≠ 0) : ‖polar v‖ = 1 := by
  rw [polar,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

end Smooth

end HubbardRegion
