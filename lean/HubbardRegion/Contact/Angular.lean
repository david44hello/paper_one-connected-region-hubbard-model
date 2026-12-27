-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.RadialTest

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Variation
variable {x : X} {du : Fin d.toNat → X → ℝ}

omit [MeasurableSpace X] in
lemma Q_nonneg (F : Field d X j) (x : X) (v : Spinor) : 0 ≤ Q F x v :=
  add_nonneg (sq_nonneg _) (mul_nonneg (alpha_pos _).le (sq_nonneg _))

omit [MeasurableSpace X] in
lemma Q_vanish {v : Spinor} (h : Q F x v = 0) : v = 0 := by
  have h₁ : alpha d / 2 * ‖v‖^2 ≤ Q F x v := by
    simpa [Q] using two_squares _ (alpha_pos d) (alpha_le_one d) 0 v (project F x v) 0
  by_contra hv
  exact (mul_pos (half_pos (alpha_pos d)) (pow_pos (norm_pos_iff.mpr hv) 2)).not_ge
    (h₁.trans_eq h)

omit [MeasurableSpace X] in
lemma remainder (hr : ∃ w, LineAt F x w) (hx : x ∈ phase F)
    (hc : Chain F du x) (a : Fin d.toNat) :
    (∑ i, Q F x (F.grad i a x - (du a x / magnitude F x) • F.value i x)) =
      (∑ i, Q F x (F.grad i a x)) - du a x ^ 2 := by
  have h₁ (i) : pairingQ F x (F.grad i a x) (F.value i x) =
      ⟪F.value i x,F.grad i a x⟫_ℝ := by
    rw [pairingQ, fixes hx hr, adjoint, fixes hx hr, sub_self,
      inner_zero_right,mul_zero,add_zero,real_inner_comm]
  have h₂ (i) : Q F x (F.value i x) = ‖F.value i x‖^2 := by
    simp [Q,fixes hx hr]
  simp_rw [expandQ,h₁,h₂,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [← hc a,show (∑ i, ‖F.value i x‖ ^ 2) = magnitude F x^2 from (sq_magnitude F x).symm]
  have hu : 0 < magnitude F x := Real.sqrt_pos.mpr hx
  field_simp
  ring

omit [MeasurableSpace X] in
theorem angular_equality (hr : ∃ w, LineAt F x w) (hx : x ∈ phase F)
    (hc : Chain F du x) (he : kineticDensity F x = gradientSq (d := d) du x) :
    ∀ i a, F.grad i a x = (du a x / magnitude F x) • F.value i x := by
  let v := fun a i => F.grad i a x - (du a x / magnitude F x) • F.value i x
  have h₁ : (∑ a, ∑ i, Q F x (v a i)) = 0 := by
    unfold v
    simp_rw [remainder hr hx hc]
    rw [Finset.sum_sub_distrib,Finset.sum_comm,sub_eq_zero]
    exact he
  have hn (a i) := Q_nonneg F x (v a i)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg fun i _ => hn a i)).mp h₁
  intro i a
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn a i)).mp
    (h₂ a (Finset.mem_univ a))
  exact sub_eq_zero.mp (Q_vanish (h₃ i (Finset.mem_univ i)))

end Contact

end HubbardRegion
