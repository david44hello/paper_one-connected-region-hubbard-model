-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.Contract

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variation
open Ortho
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Matrix
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

open Closure
variable {du dφ : Fin d.toNat → X → ℝ} {φ : X → ℝ} {x : X}

omit [MeasurableSpace X] in
lemma paired_linear (v w : Spinor) (hw : project F x w = w) (b e : ℝ) :
    pairingQ F x v (b • v + e • w) = b * Q F x v + e * ⟪w,v⟫_ℝ := by
  have he : pairingQ F x v w = ⟪w,v⟫_ℝ := by
    rw [pairingQ,hw,adjoint,hw,sub_self,inner_zero_right,mul_zero,add_zero,real_inner_comm]
  rw [pairingQ_eq] at he
  rw [pairingQ_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, test_eq, he]

def gradPair (d : Dim) (dφ du : Fin d.toNat → X → ℝ) (x : X) :=
  ∑ a, dφ a x * du a x

omit [MeasurableSpace X] in
lemma mixed_weighted (hx : x ∈ phase F) (hr : ∃ w, LineAt F x w)
    (hd : Chain F du x) (b : X → ℝ) (db : Fin d.toNat → X → ℝ) :
    mixedK F (weighted F b db) x =
      b x * kineticDensity F x + magnitude F x * gradPair d db du x := by
  unfold mixedK
  simp only [weighted, paired_linear _ _ (fixes hx hr _), Finset.sum_add_distrib,
    ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  unfold gradPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, ← hd a]
  ring

def regTest (F : Field d X j) (du : Fin d.toNat → X → ℝ)
    (φ : X → ℝ) (dφ : Fin d.toNat → X → ℝ) (ε : ℝ) :=
  weighted F (fun x => φ x / (magnitude F x + ε))
    (fun a x => dφ a x / (magnitude F x + ε) -
      φ x * du a x / (magnitude F x + ε)^2)

omit [MeasurableSpace X] in
lemma mixed_test (hx : x ∈ phase F) (hr : ∃ w, LineAt F x w)
    (hd : Chain F du x) (φ : X → ℝ) (dφ : Fin d.toNat → X → ℝ) (ε : ℝ) :
    mixedK F (regTest F du φ dφ ε) x =
      φ x / (magnitude F x + ε) * kineticDensity F x +
      magnitude F x * (gradPair d dφ du x / (magnitude F x + ε) -
        φ x * gradientSq (d := d) du x / (magnitude F x + ε)^2) := by
  rw [regTest,mixed_weighted hx hr hd]
  congr 2
  unfold gradPair gradientSq
  rw [Finset.sum_div,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [MeasurableSpace X] in
lemma mixed_lower (hx : x ∈ phase F) (hr : ∃ w, LineAt F x w)
    (hd : Chain F du x) (hφ : 0 ≤ φ x) (dφ : Fin d.toNat → X → ℝ) {ε : ℝ} (hε : 0 < ε) :
    -|gradPair d dφ du x| ≤ mixedK F (regTest F du φ dφ ε) x := by
  have hu : 0 < magnitude F x := Real.sqrt_pos.mpr hx
  have hp := add_pos hu hε
  have hn : 0 ≤ gradientSq (d := d) du x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha := angular_nonneg hx hr hd
  have hv := neg_abs_le (gradPair d dφ du x)
  rw [mixed_test hx hr hd]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hv (mul_pos hu hp).le,
    mul_nonneg (abs_nonneg (gradPair d dφ du x)) (mul_pos hε hp).le,
    mul_nonneg (mul_nonneg hφ hu.le) (sub_nonneg.mpr ha),
    mul_nonneg (mul_nonneg hφ hε.le) (hn.trans ha)]

end Variation

end HubbardRegion
