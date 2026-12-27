-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Flat
public import HubbardRegion.Touch.Bump

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

variable {μ : Measure X} {i : Fin j}

lemma test_square (d : Dim) (i : Fin j) (y : Spinor) :
    Square (ballVol d) (testField d i y) := by
  have hb := bump_test d
  have h₁ : MemLp (bump (d := d)) 2 (ballVol d) :=
    hb.1.continuous.memLp_of_hasCompactSupport hb.2.1
  have h₂ (a : Fin d.toNat) : MemLp (partialχ (d := d) bump a) 2 (ballVol d) :=
    ((hb.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hb.2.1.fderiv_apply ℝ _)
  constructor
  · intro k
    by_cases h : k = i
    · simpa [testField,spike,h] using! h₁.smul (memLp_const (p := ∞) y)
    simp [testField,spike,h]
  intro k a
  by_cases h : k = i
  · simpa [testField,spike,h] using! (h₂ a).smul (memLp_const (p := ∞) y)
  simp [testField,spike,h]

lemma pairing_integrable (hf : Square μ F) (hg : Square μ G) : Integrable (pairingGrad F G) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
    intReal (hf.grad i a) (hg.grad i a)

lemma ray_nonpos {y : Spinor} (h : 0 ≤ ⟪u i,y⟫_ℝ) (ν : Space d) (x : Space d) :
    pairingGrad (ray ν u) (testField d i y) x ≤ 0 := by
  rw [ray_pair]
  split
  · rename_i hx
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (weight_nonneg x) hx.le) h
  · exact le_rfl

lemma pairing_ridge (ν : Space d) (u w : Fin j → Spinor) (i : Fin j) (x : Space d) :
    pairingGrad (ridge ν u w) (testField d i (u i)) x =
      pairingGrad (ray ν u) (testField d i (u i)) x +
      pairingGrad (ray (-ν) w) (testField d i (u i)) x := by
  simp only [pairingGrad,ridge,plus,inner_add_left,Finset.sum_add_distrib]

lemma Aligned.negative (h : Aligned χ u w i) (hν : ‖ν‖ = 1) :
    (∫ x, pairingGrad (ridge ν u w) (testField d i (u i)) x ∂ballVol d) < 0 := by
  let W := testField d i (u i)
  let f := pairingGrad (ridge ν u w) W
  have hp : 0 < ⟪u i,u i⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr h.active) _
  have hn (x : Space d) : f x ≤ 0 := by
    unfold f W
    rw [pairing_ridge]
    exact add_nonpos (ray_nonpos hp.le ν x) (ray_nonpos h.acute (-ν) x)
  let S := half ν ∩ Metric.ball (0 : Space d) (1/4)
  have hs : 0 < volume S := by
    refine ((half_open ν).inter Metric.isOpen_ball).measure_pos volume ?_
    refine ⟨(-1/8:ℝ) • ν,⟨?_,?_⟩,?_⟩
    · rw [Metric.mem_ball,dist_zero_right,norm_smul,hν,Real.norm_eq_abs]; norm_num
    · change ⟪(-1/8:ℝ) • ν,ν⟫_ℝ < 0
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hν]
      norm_num
    · rw [Metric.mem_ball,dist_zero_right,norm_smul,hν,Real.norm_eq_abs]; norm_num
  have hi : Integrable f (ballVol d) := pairing_integrable (ridge_square _ _ _) (test_square _ _ _)
  have hpos : 0 < ∫ x, -f x ∂ballVol d := by
    rw [integral_pos_iff_support_of_nonneg (fun x => neg_nonneg.mpr (hn x)) hi.neg]
    rw [ballVol,unitBall,Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
    refine hs.trans_le (measure_mono fun x hx => ⟨?_,hx.1.1⟩)
    have hx' : ‖x‖ < 1/4 := by simpa using hx.2
    have hlt : ⟪x,ν⟫_ℝ < 0 := hx.1.2
    apply neg_ne_zero.mpr
    apply ne_of_lt
    unfold f W
    rw [pairing_ridge]
    refine add_neg_of_neg_of_nonpos ?_ (ray_nonpos h.acute (-ν) x)
    rw [ray_pair,ite_eq_left hlt]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (weight_pos hx') hlt) hp
  rw [integral_neg,neg_pos] at hpos
  exact hpos

end Touch

end HubbardRegion
