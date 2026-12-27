-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Dipole.Iterates

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Resistor

open Classical MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ}

def voltage (i : Fin n) (u : Z n → ℂ) : ℝ := (u (-ez i) - u (ez i)).re

lemma dip_norm_sq (i : Fin n) (t : T n) :
    ‖dip i t‖ ^ 2 = 4 * (UnitAddTorus.mFourier (ez i) t : ℂ).im ^ 2 := by
  rw [dip, UnitAddTorus.mFourier_neg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

lemma dip_le (i : Fin n) (t : T n) : ‖dip i t‖ ^ 2 ≤ 4 * latSymbol t := by
  have h := Finset.single_le_sum
    (f := fun a : Fin n => ‖(UnitAddTorus.mFourier (ez a) t : ℂ) - 1‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4))
  rw [dip_norm_sq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [pow_two, mul_self_nonneg]

lemma continuous_dip (i : Fin n) : Continuous (dip i) := by unfold dip; fun_prop
lemma continuous_symbol : Continuous (latSymbol (n := n)) := by unfold latSymbol; fun_prop

def integrand (i : Fin n) (k : ℕ) (t : T n) := ‖dip i t‖ ^ 2 * weight k (latSymbol t)

lemma integrand_cont (i : Fin n) (k : ℕ) : Continuous (integrand i k) :=
  ((continuous_dip i).norm.pow 2).mul ((weight_continuous k).comp continuous_symbol)

lemma voltage_integral (i : Fin n) (k : ℕ) :
    voltage i (iterate i k) = ∫ t, integrand i k t := by
  let u := iterate i k
  have hu : u.support.Finite := (iterate_rep i k).1
  have ht := dipole_hat_continuous u hu
  have h (x : Z n) : Integrable (fun t : T n => UnitAddTorus.mFourier x t * latHat u t) :=
    dipole_continuous_integrable _ (by fun_prop)
  change (u (-ez i) - u (ez i)).re = _
  rw [← dipole_fourier_inversion u hu (-ez i), ← dipole_fourier_inversion u hu (ez i),
    ← integral_sub (h _) (h _)]
  refine (integral_re ((h (-ez i)).sub (h (ez i)))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with t
  change (UnitAddTorus.mFourier (-ez i) t * latHat u t -
    UnitAddTorus.mFourier (ez i) t * latHat u t).re = _
  have he : UnitAddTorus.mFourier (-ez i) t - UnitAddTorus.mFourier (ez i) t =
      conj (dip i t) := by simp [dip, UnitAddTorus.mFourier_neg]
  have hh : latHat u t = dip i t * weight k (latSymbol t) := (iterate_rep i k).2 t
  rw [← sub_mul, he, hh, ← mul_assoc, mul_comm (conj _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

lemma energy_le_voltage (hn : n ≤ 3) (i : Fin n) (k : ℕ) :
    fullEnergy (iterate i k) ≤ voltage i (iterate i k) := by
  have h := iterate_rep i k
  have hc := dipole_hat_continuous _ h.1
  rw [← full_parseval _ h.1, voltage_integral]
  apply integral_mono
    (dipole_continuous_integrable _ ((hc.norm.pow 2).mul continuous_symbol))
    (dipole_continuous_integrable _ (integrand_cont i k))
  intro t
  have hs := (symbol_bounds hn t).2
  have hw := weight_nonneg k hs
  change ‖latHat (iterate i k) t‖ ^ 2 * latSymbol t ≤ integrand i k t
  simp only [h.2 t, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, integrand]
  have haux := mul_le_mul_of_nonneg_left (weight_mul_le k hs)
    (mul_nonneg (sq_nonneg ‖dip i t‖) hw)
  linarith

lemma voltage_limit (hn : n ≤ 3) (i : Fin n) :
    Tendsto (fun k => voltage i (iterate i k)) atTop
      (𝓝 (∫ t : T n, ‖dip i t‖ ^ 2 / latSymbol t)) := by
  simp_rw [voltage_integral]
  refine tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
    (fun k => (integrand_cont i k).aestronglyMeasurable)
    (dipole_continuous_integrable _ continuous_const) ?_ ?_
  · intro k
    filter_upwards [] with t
    have hs := (symbol_bounds hn t).2
    unfold integrand
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (weight_nonneg k hs))]
    exact weight_times_sq_le k hs (dip_le i t)
  · filter_upwards [] with t
    have hs := symbol_bounds hn t
    exact weighted_limit hs.1 hs.2 (sq_nonneg _) (dip_le i t)

end Resistor

end HubbardRegion
