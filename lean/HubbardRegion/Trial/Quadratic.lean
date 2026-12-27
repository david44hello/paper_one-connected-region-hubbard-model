-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Finite
public import HubbardRegion.Gram.Rows

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} {J : ℝ}

open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
open Ortho

def mixer (A : Matrix (Fin j) (Fin j) ℂ) (φ : Fin j → V → ℂ) (k : Fin j) (x : V) :=
  ∑ i, A i k * φ i x

def QuadraticCost (q : (V → ℂ) → ℝ) :=
  (∀ f, 0 ≤ q f) ∧ ∀ (j : ℕ) (A : Matrix (Fin j) (Fin j) ℂ) (φ : Fin j → V → ℂ),
    (∑ i, q (mixer A φ i)) ≤ ‖A‖^2 * ∑ i, q (φ i)

namespace QuadraticCost
variable {q p : (V → ℂ) → ℝ}

lemma plus (hq : QuadraticCost q) (hp : QuadraticCost p) :
    QuadraticCost (fun f => q f + p f) := by
  refine ⟨fun f => add_nonneg (hq.1 f) (hp.1 f),fun j A φ => ?_⟩
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,mul_add]
  exact add_le_add (hq.2 _ _ _) (hp.2 _ _ _)

lemma mul (hq : QuadraticCost q) {a : ℝ} (ha : 0 ≤ a) :
    QuadraticCost (fun f => q f * a) := by
  refine ⟨fun f => mul_nonneg (hq.1 f) ha,fun j A φ => ?_⟩
  rw [← Finset.sum_mul,← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hq.2 _ _ _) ha

lemma scale (hq : QuadraticCost q) {a : ℝ} (ha : 0 ≤ a) :
    QuadraticCost (fun f => a * q f) := by simpa only [mul_comm a] using hq.mul ha

lemma total {I : Type} [Fintype I] (g : I → (V → ℂ) → ℝ)
    (h : ∀ i, QuadraticCost (g i)) : QuadraticCost (fun f => ∑ i, g i f) := by
  refine ⟨fun f => Finset.sum_nonneg fun i _ => (h i).1 f,fun j A φ => ?_⟩
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (h i).2 _ _ _

lemma at_site (x : V) : QuadraticCost (fun f => ‖f x‖^2) :=
  ⟨fun _ => sq_nonneg _,fun _ A φ => row_bound A (fun i => φ i x)⟩

lemma difference (x y : V) (u v : Spinor) :
    QuadraticCost (fun f => ‖f y • v - f x • u‖^2) := by
  refine ⟨fun _ => sq_nonneg _,fun _ A φ => ?_⟩
  simpa only [mix,smul_sub,smul_smul,Finset.sum_sub_distrib,← Finset.sum_smul,mixer]
    using mix_bound A (fun i => φ i y • v - φ i x • u)

end QuadraticCost

lemma quadratic_leak (U : Rotation V) (j : ℕ) (r : ℝ) (x : V) :
    QuadraticCost (fun f => U.singleLeak j r f x) := by
  unfold Rotation.singleLeak
  apply QuadraticCost.plus ((QuadraticCost.at_site x).mul (by positivity))
  apply QuadraticCost.scale _ (Nat.cast_nonneg _)
  apply QuadraticCost.total
  intro z
  exact (QuadraticCost.difference x z (U.base x) (U.base z)).mul (sq_nonneg _)

lemma quadratic_cost (U : Rotation V) (j m : ℕ) {δ : ℝ} (hd : 0 < δ) (r : ℝ) (x y : V) :
    QuadraticCost (fun f => U.singleCost j m δ r f x y) := by
  have ht : 0 ≤ U.tail x y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ Rotation.remainder m δ r := by unfold Rotation.remainder; positivity
  exact (((QuadraticCost.difference x y (U.first y x) (U.first x y)).scale
    (sq_nonneg (1+δ))).plus (((quadratic_leak U j r x).plus (quadratic_leak U j r y)).scale
    (by positivity : 0 ≤ 4*(1+δ)*(1+δ⁻¹)))).plus
    ((QuadraticCost.at_site x).mul (add_nonneg ht hr))

lemma quadratic_estimate (d : Dim) (s : Sample) (U : Rotation (Sites d s))
    (j m : ℕ) {δ : ℝ} (hd : 0 < δ) (r : ℝ) : QuadraticCost (estimate d s U j m δ r) := by
  unfold estimate
  apply QuadraticCost.scale _ (sq_nonneg _)
  apply QuadraticCost.total
  intro a
  apply QuadraticCost.total
  intro x
  exact quadratic_cost U j m hd r x (x+Pi.single a 1)

end Trial

end HubbardRegion
