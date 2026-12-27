-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Form

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open scoped Matrix ComplexConjugate ComplexOrder
variable {V : Type} {K : Kernel V} {d : Dim} {m j : ℕ} {p : Fin m → ℝ}
  {u : Fin m → V → Spinor} {a : ℝ}

/-- A finite orthonormal family whose spinors lie on the prescribed line.
We do not require the orbitals to diagonalize an operator. -/
structure Family (K : Kernel V) (f : Fin j → V → Spinor) : Prop where
  off : ∀ i x, x ∉ K.sites → f i x = 0
  ortho : ∀ i k, (∑ x ∈ K.sites, ⟪f i x,f k x⟫_ℂ) = if i = k then 1 else 0
  aligned : ∀ i x, (K.P x).mulVec (f i x).ofLp = (f i x).ofLp

def penalty (K : Kernel V) (w : V → ℝ) (f : V → Spinor) :=
  ∑ x ∈ K.sites, w x * ‖f x‖^2

def totalPenalty (K : Kernel V) (w : V → ℝ) :=
  ∑ x ∈ K.sites, w x * (K.Γ x x).trace.re

lemma Resolution.penalty_eq (h : Resolution K p u) (w : V → ℝ) :
    totalPenalty K w = ∑ i, p i * penalty K w (u i) := by
  simp only [totalPenalty,penalty,h.diagonal,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma Resolution.reindex (h : Resolution K p u) (k : Fin j ↪ Fin m) :
    Family K (u ∘ k) := by
  refine ⟨fun i => h.off (k i),?_,fun i => h.aligned (k i)⟩
  intro i s
  simpa only [Function.comp_apply,k.injective.eq_iff] using h.ortho (k i) (k s)

variable [AddCommGroup V] {N S : ℕ} {e : Fin d.toNat → V} {R δ : ℝ} {w : V → ℝ}

def orbitSum (K : Kernel V) (a : ℝ) (f : Fin j → V → Spinor) (R : ℝ)
    (N S : ℕ) (e : Fin d.toNat → V) :=
  R^2 * ∑ i, costOrbital (d := d) K a (f i) N S e

def penaltySum (K : Kernel V) (w : V → ℝ) (f : Fin j → V → Spinor) :=
  ∑ i, penalty K w (f i)

lemma Resolution.budget (h : Resolution K p u) (hk : AdmissibleKernel K) (w : V → ℝ)
    (R a : ℝ) (N S : ℕ) (e : Fin d.toNat → V) :
    R^2 * differenceForm d K a N S e + totalPenalty K w =
      ∑ i, p i * (R^2 * costOrbital (d := d) K a (u i) N S e + penalty K w (u i)) := by
  rw [h.form hk,h.penalty_eq,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [AddCommGroup V] in
lemma penalty_nonneg (K : Kernel V) (hw : ∀ x, 0 ≤ w x) (f : V → Spinor) :
    0 ≤ penalty K w f := Finset.sum_nonneg fun _ _ => mul_nonneg (hw _) (sq_nonneg _)

lemma orbitSum_nonneg (ha : a ∈ Set.Icc (0:ℝ) 1) (f : Fin j → V → Spinor) :
    0 ≤ orbitSum (d := d) K a f R N S e :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => costOrbital_nonneg K ha _ _ _ _)

lemma Resolution.lower (h : Resolution K p u) (hk : AdmissibleKernel K)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (N S : ℕ) (e : Fin d.toNat → V) :
    0 ≤ differenceForm d K a N S e := by
  rw [h.form hk]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h.weights i).1.le
    (costOrbital_nonneg K ha _ _ _ _)

end Discrete

end HubbardRegion
