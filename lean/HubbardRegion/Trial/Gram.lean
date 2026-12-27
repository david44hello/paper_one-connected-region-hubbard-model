-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Quadratic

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

def columns (φ : Fin j → V → ℂ) : Matrix V (Fin j) ℂ :=
  Matrix.of fun x i => φ i x

def massMatrix (φ : Fin j → V → ℂ) := (columns φ)ᴴ * columns φ

lemma entry_mass (φ : Fin j → V → ℂ) (i k : Fin j) :
    massMatrix φ i k = ∑ x, conj (φ i x) * φ k x := by
  simp [massMatrix,columns,Matrix.mul_apply]

lemma mass_mixed (φ : Fin j → V → ℂ) (A : Matrix (Fin j) (Fin j) ℂ) :
    massMatrix (mixer A φ) = Aᴴ * massMatrix φ * A := by
  have h : columns (mixer A φ) = columns φ * A := by
    ext x i
    simp [columns,mixer,Matrix.mul_apply,mul_comm]
  rw [massMatrix,h,Matrix.conjTranspose_mul,massMatrix]
  simp [Matrix.mul_assoc]

lemma corrected {Ω : Finset V} (hj : 1 ≤ j)
    (φ : Fin j → V → ℂ) (hoff : ∀ x ∉ Ω, ∀ i, φ i x = 0)
    (hm : ‖massMatrix φ - 1‖ ≤ 1/2) {E : (V → ℂ) → ℝ} (hE : QuadraticCost E) :
    ∃ ψ : Fin j → V → ℂ, (∀ x ∉ Ω, ∀ i, ψ i x = 0) ∧
      (∀ i k, (∑ x, conj (ψ i x) * ψ k x) = if i = k then 1 else 0) ∧
      (∑ i, E (ψ i)) ≤ (1+2*‖massMatrix φ - 1‖) * ∑ i, E (φ i) := by
  haveI : NeZero j := ⟨by omega⟩
  obtain ⟨A,hA,_,ha⟩ := correction (G := massMatrix φ)
    (Matrix.posSemidef_conjTranspose_mul_self _) hm
  refine ⟨mixer A φ,fun x hx i => by simp [mixer,hoff x hx],fun i k => ?_,
    (hE.2 j A φ).trans (mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg fun _ _ => hE.1 _))⟩
  rw [← entry_mass,mass_mixed,hA,Matrix.one_apply]

theorem upper_raw {d : Dim} {s : Sample} {m : ℕ} {δ r : ℝ} {Ω : Finset (Sites d s)}
    (hj : 1 ≤ j) (U : Rotation (Sites d s)) (hsmall : U.small j m r) (hd : 0 < δ)
    (φ : Fin j → Sites d s → ℂ) (hoff : ∀ x ∉ Ω, ∀ i, φ i x = 0)
    (hm : ‖massMatrix φ - 1‖ ≤ 1/2) :
    s.scaledY d j ≤ (1+2*‖massMatrix φ - 1‖) *
      (∑ i, estimate d s U j m δ r (φ i)) + exterior d s Ω := by
  obtain ⟨ψ,ho,hu,he⟩ := corrected hj φ hoff hm (quadratic_estimate d s U j m hd r)
  exact (upper_slater U hsmall hd ψ ho hu).trans (add_le_add he le_rfl)

end Trial

end HubbardRegion
