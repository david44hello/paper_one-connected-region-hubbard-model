-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Minimizing
public import HubbardRegion.Existence.Tools

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Direct

variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : ℕ → Field d X j} {G : Field d X j} {e : ℝ}

lemma unit_mass (ha : Admissible D G) (i : Fin j) :
    (∫ x, ‖G.value i x‖ ^ 2 ∂D.vol) = 1 := by
  have he : (∫ x, ⟪G.value i x, G.value i x⟫_ℂ ∂D.vol) = 1 := by
    change gram D G i i = 1
    rw [ha.2.1, Matrix.one_apply_eq]
  have h := integral_re (Ortho.pairing (ha.1 i).1 (ha.1 i).1)
  rw [he] at h
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re, Complex.one_re] at h
  exact h

omit [MeasurableSpace X] in
lemma coercive (G : Field d X j) (x : X) (i : Fin j) (a : Fin d.toNat) :
    alpha d / 2 * ‖G.grad i a x‖ ^ 2 ≤ kineticDensity G x := by
  have hh : alpha d / 2 * ‖G.grad i a x‖ ^ 2 ≤ Closure.Q G x (G.grad i a x) := by
    simpa [Closure.Q] using Closure.two_squares _ (alpha_pos d) (alpha_le_one d)
      0 (G.grad i a x) (project G x (G.grad i a x)) 0
  have hp (k : Fin j) (b : Fin d.toNat) : 0 ≤ Closure.Q G x (G.grad k b x) := by
    unfold Closure.Q
    have := alpha_pos d
    positivity
  exact hh.trans ((Finset.single_le_sum (fun b _ => hp i b) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun b _ => hp k b) (Finset.mem_univ i)))

lemma kinetic_eq {U : Set (Space d)} (hc : Closure.Chart D U) (ha : SobolevTuple D G) :
    kinetic D G = ∫ x, kineticDensity G x ∂D.vol := by
  have hv : Closure.Vanish D.vol G := Closure.vanish_of_components (D := D)
    (fun i a => Closure.chart_zero hc (ha i).1 ((ha i).2 a).1
      (Closure.interior_zero hc.1 (Closure.lift_interior hc ha) i a))
  have he := Closure.kinetic_on ⟨fun i => (ha i).1,fun i a => ((ha i).2 a).1⟩ hv
    Set.univ MeasurableSet.univ
  simpa only [localKinetic, Set.univ_inter, setIntegral_univ, kinetic] using he

lemma derivative_bound {U : Set (Space d)} (hc : Closure.Chart D U)
    (ha : SobolevTuple D G) (i : Fin j) (a : Fin d.toNat) :
    (∫ x, ‖G.grad i a x‖ ^ 2 ∂D.vol) ≤ energy D G / (alpha d / 2) := by
  rw [le_div_iff₀ (half_pos (alpha_pos d)), mul_comm, ← integral_const_mul]
  have he := integral_mono ((((ha i).2 a).1.integrable_norm_pow (p := 2) (by decide)).const_mul
    (alpha d / 2)) (Ortho.integrable_cost ha) (fun x => coercive G x i a)
  rw [← kinetic_eq hc ha] at he
  have h := (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat (by cases d <;> decide)).2
  exact he.trans (le_add_of_nonneg_right (mul_nonneg h.le ENNReal.toReal_nonneg))

end Direct

end HubbardRegion
