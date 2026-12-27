-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Dipole.Fourier
public import HubbardRegion.Trials

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Resistor

open Classical MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ}

def cutBond (q : Z n → ℝ) (a : Fin n) (x : Z n) :=
  if x = 0 ∨ x + ez a = 0 then (0 : ℝ) else (q x - q (x + ez a)) ^ 2

lemma ez_nonzero (i : Fin n) : ez i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [ez] at this

lemma cutBond_add (q : Z n → ℝ) (a : Fin n) (x : Z n) :
    cutBond q a x + (if x = 0 then (q 0 - q (ez a)) ^ 2 else 0) +
      (if x = -ez a then (q (-ez a) - q 0) ^ 2 else 0) = (q x - q (x + ez a)) ^ 2 := by
  by_cases hx : x = 0
  · subst x
    simp [cutBond, ez_nonzero a]
  by_cases hy : x = -ez a
  · subst x
    simp [cutBond, ez_nonzero a]
  have hz : x + ez a ≠ 0 := fun h => hy (eq_neg_of_add_eq_zero_left h)
  simp [cutBond, hx, hy, hz]

lemma cutBond_le (q : Z n → ℝ) (a : Fin n)
    (h : Summable (fun x => (q x - q (x + ez a)) ^ 2)) :
    (∑' x, cutBond q a x) + (q (-ez a) - q (ez a)) ^ 2 / 2 ≤
      ∑' x, (q x - q (x + ez a)) ^ 2 := by
  have h₁ : Summable (fun x : Z n => if x = 0 then (q 0 - q (ez a)) ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun x hx => by simp only [Finset.mem_singleton] at hx; simp [hx]
  have h₂ : Summable (fun x : Z n => if x = -ez a then (q (-ez a) - q 0) ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {-ez a}) fun x hx => by simp only [Finset.mem_singleton] at hx; simp [hx]
  have hs : Summable (cutBond q a) := by
    refine Summable.of_nonneg_of_le ?_ ?_ h
    · intro x
      unfold cutBond
      split <;> positivity
    · intro x
      unfold cutBond
      split
      · exact sq_nonneg _
      · exact le_rfl
  have he := (hs.add h₁).tsum_add h₂
  simp only [cutBond_add, hs.tsum_add h₁, tsum_ite_eq] at he
  linarith [sq_nonneg (q (-ez a) + q (ez a) - 2 * q 0)]

def realPart (u : Z n → ℂ) (c : ℝ) (x : Z n) := c * (u x).re

lemma component_le (u : Z n → ℂ) (hu : u.support.Finite) (c : ℝ) (a : Fin n) :
    (∑' x, cutBond (realPart u c) a x) +
        (realPart u c (-ez a) - realPart u c (ez a)) ^ 2 / 2 ≤
      c ^ 2 * ∑' x, ‖u (x + ez a) - u x‖ ^ 2 := by
  have hs := (dipole_norm_summable _ (dipole_difference_support u hu a)).mul_left (c^2)
  have h (x : Z n) :
      (realPart u c x - realPart u c (x + ez a)) ^ 2 ≤ c ^ 2 * ‖u (x+ez a) - u x‖ ^ 2 := by
    rw [realPart, realPart, ← mul_sub, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← sq_abs, abs_sub_comm, ← Complex.sub_re]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hq := Summable.of_nonneg_of_le (fun x => sq_nonneg _) h hs
  rw [← tsum_mul_left]
  exact (cutBond_le _ _ hq).trans (hq.tsum_le_tsum h hs)

theorem punctured_energy (d : Dim) (u : Z d.toNat → ℂ) (hu : u.support.Finite)
    (c : ℝ) (i : Fin d.toNat) :
    dipoleEnergy d (realPart u c) +
        (realPart u c (-ez i) - realPart u c (ez i)) ^ 2 / 2 ≤ c ^ 2 * fullEnergy u := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => component_le u hu c a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  refine le_trans (add_le_add le_rfl ?_) h
  exact Finset.single_le_sum (f := fun a => (realPart u c (-ez a) - realPart u c (ez a)) ^ 2 / 2)
    (fun _ _ => by positivity) (Finset.mem_univ i)

end Resistor

end HubbardRegion
