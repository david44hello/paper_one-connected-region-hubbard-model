-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Dipole.Fourier

@[expose] public section
noncomputable section
namespace HubbardRegion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Resistor

open Classical MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ}

def Represents (u : Z n → ℂ) (f : T n → ℂ) : Prop :=
  u.support.Finite ∧ ∀ t, latHat u t = f t

variable {u v : Z n → ℂ} {f g : T n → ℂ}

lemma Represents.add (hu : Represents u f) (hv : Represents v g) :
    Represents (fun x => u x + v x) (fun t => f t + g t) := by
  constructor
  · refine (hu.1.union hv.1).subset ?_
    intro x hx
    simp only [Set.mem_union, Function.mem_support] at *
    by_contra! h
    exact hx (by simp [h.1, h.2])
  · intro t
    dsimp only
    rw [← hu.2 t, ← hv.2 t]
    unfold latHat
    simp_rw [mul_add]
    exact (dipole_weighted_summable _ hu.1 _).tsum_add (dipole_weighted_summable _ hv.1 _)

lemma Represents.scale (hu : Represents u f) (c : ℂ) :
    Represents (fun x => c * u x) (fun t => c * f t) := by
  constructor
  · refine hu.1.subset ?_
    intro x hx
    exact fun h => hx (by simp [show u x = 0 from h])
  · intro t
    dsimp only
    rw [← hu.2 t]
    unfold latHat
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by ring

lemma Represents.shift (hu : Represents u f) (z : Z n) :
    Represents (fun x => u (x + z)) (fun t => UnitAddTorus.mFourier z t * f t) :=
  ⟨dipole_translate_support u hu.1 z, fun t => by rw [dipole_hat_translate u hu.1, hu.2]⟩

lemma Represents.zero : Represents (fun _ : Z n => (0 : ℂ)) (fun _ => 0) := by
  simp [Represents, latHat]

lemma Represents.single (y : Z n) :
    Represents (fun x => if x = y then (1 : ℂ) else 0) (fun t => UnitAddTorus.mFourier (-y) t) := by
  constructor
  · refine (Set.finite_singleton y).subset ?_
    intro x hx
    simpa [Function.mem_support] using hx
  · intro t
    simp [latHat, mul_ite]

lemma Represents.sum (a : Finset (Fin n)) (U : Fin n → Z n → ℂ) (F : Fin n → T n → ℂ)
    (h : ∀ i, Represents (U i) (F i)) :
    Represents (fun x => ∑ i ∈ a, U i x) (fun t => ∑ i ∈ a, F i t) := by
  induction a using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Represents.zero (n := n))
  | @insert i a hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

def dip (i : Fin n) (t : T n) :=
  (UnitAddTorus.mFourier (ez i) t : ℂ) - UnitAddTorus.mFourier (-ez i) t

def source (i : Fin n) (x : Z n) : ℂ :=
  (if x = -ez i then 1 else 0) - (if x = ez i then 1 else 0)

lemma source_rep (i : Fin n) : Represents (source i) (dip i) := by
  unfold source dip
  simpa only [neg_neg, neg_one_mul, sub_eq_add_neg] using
    (Represents.single (-ez i)).add ((Represents.single (ez i)).scale (-1))

def lap (u : Z n → ℂ) (x : Z n) : ℂ :=
  ∑ a, (2 * u x - (u (x + ez a) + u (x + -ez a)))

lemma symbol_eq (z : Z n) (t : T n) :
    (‖(UnitAddTorus.mFourier z t : ℂ) - 1‖ ^ 2 : ℝ) =
      2 - 2 * (UnitAddTorus.mFourier z t : ℂ).re := by
  rw [norm_sub_sq (𝕜 := ℂ), mFourier_norm, norm_one]
  simp [RCLike.inner_apply]
  ring

lemma Represents.laplace (hu : Represents u f) :
    Represents (lap u) (fun t => (latSymbol t : ℂ) * f t) := by
  have hp (a : Fin n) := (hu.scale 2).add (((hu.shift (ez a)).add
    (hu.shift (-ez a))).scale (-1))
  have h := Represents.sum Finset.univ _ _ hp
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  refine ⟨h.1, fun t => ?_⟩
  refine (h.2 t).trans ?_
  dsimp only
  unfold latSymbol
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [symbol_eq, UnitAddTorus.mFourier_neg]
  apply Complex.ext <;> simp <;> ring

lemma symbol_bounds (hn : n ≤ 3) (t : T n) : 0 ≤ latSymbol t ∧ latSymbol t ≤ 12 := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    latSymbol t ≤ ∑ _i : Fin n, (2 : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := norm_sub_le (UnitAddTorus.mFourier (ez i) t : ℂ) 1
      rw [mFourier_norm, norm_one] at h
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    _ ≤ 12 := by
      simp
      have : (n : ℝ) ≤ 3 := by exact_mod_cast hn
      linarith

end Resistor

end HubbardRegion
