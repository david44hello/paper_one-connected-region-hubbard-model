-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Line
public import HubbardDoping.Body.Pauli

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Orbital
open Discrete HubbardDoping.Body
open scoped ComplexConjugate Matrix ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ}
  {sg : V → V → ℝ} {f : Finset V → ℂ} {χ : V → Spinor} {Ω : Finset V}

structure Normal (sg : V → V → ℝ) (j : ℕ) (f : Finset V → ℂ) : Prop where
  sign : ∀ z x, sg z x * sg z x = 1
  anti : ∀ z x, z ≠ x → sg x z = -sg z x
  holes : ∀ X : Finset V, X.card ≠ j → f X = 0
  unit : (∑ X, ‖f X‖^2) = 1

def table (sg : V → V → ℝ) (f : Finset V → ℂ) : Matrix V (Finset V) ℂ :=
  Matrix.of fun x Y => amp sg f Y x

def corr (sg : V → V → ℝ) (f : Finset V → ℂ) : Matrix V V ℂ :=
  table sg f * (table sg f)ᴴ

omit [Fintype V] [DecidableEq V] in
lemma dot_norm {I : Type} [Fintype I] (w : I → ℂ) :
    star w ⬝ᵥ w = ((∑ i, ‖w i‖^2 : ℝ) : ℂ) := by
  rw [dotProduct,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [← Complex.normSq_eq_norm_sq,Complex.mul_conj,mul_comm]

theorem Normal.pauli (h : Normal sg j f) : (1 - corr sg f).PosSemidef := by
  have hp : (corr sg f).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub hp.1) ?_
  intro v
  let A := table sg f
  have he : star (Aᴴ *ᵥ v) = star v ᵥ* A := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have bound : (∑ Y, ‖(Aᴴ *ᵥ v) Y‖^2) ≤ ∑ x, ‖v x‖^2 := by
    have hb := pauli_bound sg h.sign h.anti f (star v)
    rw [h.unit,mul_one] at hb
    have hw : ∀ Y, ‖(Aᴴ *ᵥ v) Y‖ = ‖∑ x, star v x * amp sg f Y x‖ := by
      intro Y
      have hh := congrFun he Y
      rw [← norm_star ((Aᴴ *ᵥ v) Y)]
      exact congrArg norm hh
    simp_rw [hw]
    simpa using hb
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,corr,
    ← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← he,dot_norm,dot_norm,sub_nonneg]
  exact Complex.real_le_real.mpr bound

lemma corr_entry (sg : V → V → ℝ) (f : Finset V → ℂ) (x y : V) :
    corr sg f x y = ∑ Y, amp sg f Y x * conj (amp sg f Y y) := by
  simp [corr,table,Matrix.mul_apply]

lemma corr_diag (sg : V → V → ℝ) (f : Finset V → ℂ) (x : V) :
    corr sg f x x = ((∑ Y, ‖amp sg f Y x‖^2 : ℝ) : ℂ) := by
  rw [corr_entry,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun Y _ => by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma Normal.density (h : Normal sg j f) (g : V → ℝ) :
    (∑ x, g x * (corr sg f x x).re) =
      ∑ X, (∑ x ∈ X, g x) * ‖f X‖^2 := by
  rw [← sum_amp_sq sg h.sign f g, Finset.sum_comm]
  simp only [corr_diag,Complex.ofReal_re,Finset.mul_sum]

lemma Normal.trace (h : Normal sg j f) : (∑ x, (corr sg f x x).re) = j := by
  have he := h.density fun _ => 1
  simp only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] at he
  rw [he]
  calc
    _ = ∑ X, (j:ℝ) * ‖f X‖^2 := Finset.sum_congr rfl fun X _ => by
      by_cases hx : X.card = j
      · rw [hx]
      simp [h.holes _ hx]
    _ = _ := by rw [← Finset.mul_sum,h.unit,mul_one]

end Orbital

end HubbardRegion
