-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Dipole.Integrals
public import HubbardRegion.Dipole.Origin
public import HubbardRegion.Energy
public import HubbardPlane.Flip.Gamma

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Resistor

open Classical MeasureTheory
open scoped ComplexConjugate

def first (d : Dim) : Fin d.toNat := ⟨0, by cases d <;> decide⟩

lemma integral_dip (d : Dim) :
    (∫ t : T d.toNat, ‖dip (first d) t‖ ^ 2 / latSymbol t) = 2 * gamma d := by
  cases d with
  | d2 =>
    refine (HubbardPlane.dipole_energy 0).2.trans ?_
    rw [gamma]
    ring
  | d3 =>
    rw [gamma_three, HubbardTexture.gam, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [dip_norm_sq]
    change 4 * (UnitAddTorus.mFourier (ez (first .d3)) t : ℂ).im ^ 2 / latSymbol t =
      2 * (2 * (UnitAddTorus.mFourier (ez (first .d3)) t : ℂ).im ^ 2 / latSymbol t)
    ring

lemma voltage_tendsto (d : Dim) :
    Tendsto (fun k => voltage (first d) (iterate (first d) k)) atTop (𝓝 (2 * gamma d)) := by
  rw [← integral_dip]
  exact voltage_limit (by cases d <;> decide) _

def scale (d : Dim) : ℝ := (1 + gamma d)⁻¹

def objective (d : Dim) (v : ℝ) : ℝ :=
  (1 - scale d * v) ^ 2 + (scale d ^ 2 * v - (scale d * v)^2 / 2)

lemma sharp_value (d : Dim) : objective d (2 * gamma d) = alpha d := by
  have h : 0 < 1 + gamma d := add_pos_of_pos_of_nonneg one_pos (gamma_nonneg d)
  unfold objective scale alpha
  field_simp
  ring

def competitor (d : Dim) (k : ℕ) := realPart (iterate (first d) k) (scale d)

lemma competitor_finite (d : Dim) (k : ℕ) :
    (Function.support (competitor d k)).Finite := by
  refine (iterate_rep (first d) k).1.subset ?_
  intro x hx
  change iterate (first d) k x ≠ 0
  intro he
  apply hx
  simp [competitor, realPart, he]

lemma competitor_parity (d : Dim) (k : ℕ) (z : Z d.toNat) (a : Fin d.toNat) :
    competitor d k (flip a z) =
      if a = first d then -competitor d k z else competitor d k z := by
  unfold competitor realPart
  rw [iterate_flip]
  by_cases h : a = first d <;> simp [parity, h]

lemma competitor_zero (d : Dim) (k : ℕ) : competitor d k 0 = 0 := by
  have h := competitor_parity d k 0 (first d)
  have hz : flip (first d) 0 = 0 := by ext a; simp [flip, Function.update_apply]
  rw [hz, ite_eq_left rfl] at h
  linarith

lemma competitor_bound (d : Dim) (k : ℕ) :
    (1 - (competitor d k (-ez (first d)) - competitor d k (ez (first d))))^2 +
      dipoleEnergy d (competitor d k) ≤
      objective d (voltage (first d) (iterate (first d) k)) := by
  let u := iterate (first d) k
  let v := voltage (first d) u
  have he : competitor d k (-ez (first d)) - competitor d k (ez (first d)) = scale d * v := by
    simp only [competitor, realPart, v, voltage, u, Complex.sub_re, mul_sub]
  have h := punctured_energy d u (iterate_rep (first d) k).1 (scale d) (first d)
  change dipoleEnergy d (competitor d k) +
    (competitor d k (-ez (first d)) - competitor d k (ez (first d)))^2 / 2 ≤ _ at h
  rw [he] at h ⊢
  have h' : scale d ^ 2 * fullEnergy u ≤ scale d ^ 2 * v :=
    mul_le_mul_of_nonneg_left (energy_le_voltage (by cases d <;> decide) _ _) (sq_nonneg _)
  change _ ≤ objective d v
  unfold objective
  linarith

/-- Lemma 4.1. The finite iterates approximate the exact dipole energy
without a pointwise decay estimate for the Green function. -/
theorem lemma_4_1 (d : Dim) : Dipole d := by
  intro ξ hξ
  have hcont : Continuous (objective d) := by unfold objective; fun_prop
  have ht := (hcont.tendsto _).comp (voltage_tendsto d)
  rw [sharp_value] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right (alpha d) hξ))).exists
  exact ⟨competitor d k, competitor_finite d k, competitor_zero d k, competitor_parity d k,
    (competitor_bound d k).trans (le_of_lt hk)⟩

end Resistor

end HubbardRegion
