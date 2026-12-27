-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Dipole.Symbol
public import HubbardRegion.Dipole.Weights
public import HubbardFerro.Model

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Resistor

open Classical MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ}

def iterate (i : Fin n) : ℕ → Z n → ℂ
  | 0, _ => 0
  | k+1, x => iterate i k x + (source i x - lap (iterate i k) x) / 12

lemma iterate_rep (i : Fin n) (k : ℕ) :
    Represents (iterate i k) (fun t => dip i t * (weight k (latSymbol t) : ℂ)) := by
  induction k with
  | zero =>
    simpa only [show iterate i 0 = fun _ => 0 from rfl, weight, Complex.ofReal_zero,
      mul_zero] using (Represents.zero (n := n))
  | succ k ih =>
    have h := ih.add (((source_rep i).add (ih.laplace.scale (-1))).scale (1/12))
    have he : iterate i (k+1) = (fun x => iterate i k x +
        1/12 * (source i x + -1 * lap (iterate i k) x)) := by
      funext x
      rw [iterate]
      ring
    rw [he]
    refine ⟨h.1, fun t => ?_⟩
    rw [h.2 t]
    simp only [weight]
    push_cast
    ring

def flip (a : Fin n) (x : Z n) : Z n := Function.update x a (-x a)

lemma flip_twice (a : Fin n) (x : Z n) : flip a (flip a x) = x := by
  simp [flip]

lemma flip_add (a : Fin n) (x y : Z n) : flip a (x+y) = flip a x + flip a y := by
  ext b
  by_cases h : b = a <;> simp [flip, h, Function.update_of_ne, add_comm]

lemma flip_neg (a : Fin n) (x : Z n) : flip a (-x) = -flip a x := by
  ext b
  by_cases h : b = a <;> simp [flip, h, Function.update_of_ne]

lemma flip_ez (a i : Fin n) : flip a (ez i) = if a = i then -ez i else ez i := by
  by_cases h : a = i
  · subst a
    ext b
    by_cases h : b = i <;> simp [flip, ez, h, Function.update_of_ne, Pi.single_eq_of_ne]
  · simp [flip, ez, h, Pi.single_eq_of_ne]

def parity (i a : Fin n) : ℂ := if a = i then -1 else 1

lemma source_flip (i a : Fin n) (x : Z n) :
    source i (flip a x) = parity i a * source i x := by
  have h (z : Z n) : flip a x = z ↔ x = flip a z := by
    constructor
    · rintro rfl
      rw [flip_twice]
    · rintro rfl
      rw [flip_twice]
  simp only [source, h, flip_neg, flip_ez, parity]
  by_cases ha : a = i
  · simp [ha]
  · simp [ha]

lemma lap_flip {u : Z n → ℂ} (a : Fin n) (c : ℂ) (h : ∀ x, u (flip a x) = c * u x)
    (x : Z n) : lap u (flip a x) = c * lap u x := by
  unfold lap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := h (x + ez i)
  have hm := h (x + -ez i)
  rw [flip_add, flip_ez] at hp
  rw [flip_add, flip_neg, flip_ez] at hm
  rw [h x]
  by_cases ha : a = i
  · rw [ite_eq_left ha] at hp
    rw [ite_eq_left ha, neg_neg] at hm
    rw [hp, hm]; ring
  · rw [ite_eq_right ha] at hp hm
    rw [hp, hm]; ring

lemma iterate_flip (i a : Fin n) (k : ℕ) (x : Z n) :
    iterate i k (flip a x) = parity i a * iterate i k x := by
  induction k generalizing x with
  | zero => simp [iterate]
  | succ k ih =>
    rw [iterate, iterate, ih, source_flip, lap_flip a _ ih]
    ring

end Resistor

end HubbardRegion
