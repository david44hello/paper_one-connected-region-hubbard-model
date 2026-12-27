-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.Contract

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Growth
open Ortho Variation Closure
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {x : X}

/-- The multiplier is 1 - a². Its derivative has a factor a,
which lets us pay for the cross term with the lost kinetic energy. -/
lemma multiplier {a b e L : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b = 1-a^2) (he : |e| ≤ a*L) (u v : Spinor) :
    ‖b • u + e • v‖ ^ 2 ≤ ‖u‖^2 + L^2 * ‖v‖^2 := by
  have hb' : 0 ≤ b := by nlinarith [ha.1,ha.2]
  have h : b^2 + a^2 ≤ 1 := by nlinarith [mul_nonneg hb' (sq_nonneg a)]
  have hle : ‖b • u + e • v‖ ≤ b * ‖u‖ + a*L * ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb',Real.norm_eq_abs]
    gcongr
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
  nlinarith only [sq_nonneg (a * ‖u‖ - b*L * ‖v‖),
    mul_le_mul_of_nonneg_right h (show 0 ≤ ‖u‖^2 + L^2*‖v‖^2 by positivity)]

omit [MeasurableSpace X] in
lemma cost_multiplier {a b e L : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b = 1-a^2) (he : |e| ≤ a*L) (u v : Spinor)
    (hv : project F x v = v) :
    Q F x (b • u + e • v) ≤ Q F x u + L^2 * ‖v‖^2 := by
  have hb' : 0 ≤ b := by nlinarith [ha.1,ha.2]
  have hb'' : b^2 ≤ 1 := by nlinarith [mul_nonneg hb' (sq_nonneg a)]
  unfold Q
  rw [projected_mul_add,hv,add_sub_add_right_eq_sub,← smul_sub,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs]
  linarith only [multiplier ha hb he (project F x u) v,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb'' (sq_nonneg ‖u - project F x u‖))
      (alpha_pos d).le]

omit [MeasurableSpace X] in
lemma weighted_cost (hx : x ∈ phase G) (hF : x ∈ phase F)
    (hr : ∃ w, LineAt F x w) {a b L : ℝ} {e : Fin d.toNat → ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b = 1-a^2) (he : ∀ k, |e k| ≤ a*L)
    (hv : ∀ i, G.value i x = b • F.value i x)
    (hg : ∀ i k, G.grad i k x = b • F.grad i k x + e k • F.value i x) :
    kineticDensity G x ≤ kineticDensity F x + (d.toNat:ℝ) * L^2 * density F x := by
  have hne : b ≠ 0 := by
    rintro rfl
    simp [phase,density,hv] at hx
  change (∑ i, ∑ k, Q G x (G.grad i k x)) ≤
    (∑ i, ∑ k, Q F x (F.grad i k x)) + _
  have hQ (v : Spinor) : Q G x v = Q F x v := by
    unfold Q
    rw [scaled_project _ hne G hv]
  simp_rw [hQ,hg]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    cost_multiplier ha hb (he k) (F.grad i k x) (F.value i x) (fixes hF hr i)).trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,density,mul_assoc]

end Growth

end HubbardRegion
