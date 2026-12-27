-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Tools
public import HubbardRegion.Witness

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Direct

theorem small_balls (d : Dim) (j : ℕ) :
    ∃ (p : Fin j → Space d) (r : ℝ), 0 < r ∧
      (∀ i, Metric.ball (p i) r ⊆ euclidCube d 1) ∧
      Pairwise (fun i k => Disjoint (Metric.ball (p i) r) (Metric.ball (p k) r)) := by
  let h := (j : ℝ) + 1
  have hh : 0 < h := by unfold h; positivity
  let p : Fin j → Space d := fun i => WithLp.toLp 2 (fun _ => ((i.val : ℝ) + 1) / h)
  let r := 1 / (4 * h)
  have close (i : Fin j) (x : Space d) (hx : x ∈ Metric.ball (p i) r) (a : Fin d.toNat) :
      |x a * h - ((i.val : ℝ) + 1)| < 1/4 := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have ha := (PiLp.norm_apply_le (x - p i) a).trans_lt hx
    change ‖x a - ((i.val : ℝ) + 1) / h‖ < 1 / (4 * h) at ha
    rw [Real.norm_eq_abs, show 1 / (4 * h) = 1 / 4 / h by field_simp, lt_div_iff₀ hh] at ha
    rw [show x a * h - ((i.val : ℝ) + 1) = (x a - ((i.val : ℝ) + 1) / h) * h by
      rw [sub_mul, div_mul_cancel₀ _ hh.ne'], abs_mul, abs_of_pos hh]
    exact ha
  refine ⟨p,r,by unfold r; positivity, ?_, ?_⟩
  · intro i x hx a
    have ha := abs_lt.mp (close i x hx a)
    have hi : (i.val : ℝ) + 1 ≤ j := by exact_mod_cast i.isLt
    have h0 : (0 : ℝ) ≤ i.val := by positivity
    constructor
    · exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ x a * h) hh
    · apply (mul_le_mul_iff_left₀ hh).mp
      unfold h at *
      linarith
  · intro i k hik
    apply Set.disjoint_left.mpr
    intro x hx hy
    let a : Fin d.toNat := ⟨0, by cases d <;> decide⟩
    have ha := abs_lt.mp (close i x hx a)
    have hb := abs_lt.mp (close k x hy a)
    rcases lt_or_gt_of_ne (show i.val ≠ k.val from fun h => hik (Fin.ext h)) with hi|hi
    · have : (i.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hi
      linarith
    · have : (k.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hi
      linarith

end Direct

end HubbardRegion
