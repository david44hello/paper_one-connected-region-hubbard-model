-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Errors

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

open Variation
variable {i : Fin j} {y : Spinor} {τ b : X → ℝ} {dτ db : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

open scoped Matrix.Norms.L2Operator

/-- The possible volume loss is bounded by the volume of the holes.
After division by the ball scaling the Gram penalty has a further factor r². -/
lemma no_drop [TopologicalSpace X] [OpensMeasurableSpace X]
    (hd : Atlas D R) (hr : 0 < r) (hr' : r ≤ R) (hf : Minimizes D F)
    (h : Change D r F G) {c : ℝ}
    (hc : c ≤ ∫ x, kineticDensity (blown D F r) x ∂ballVol d)
    (hl : dirichlet (ballVol d) (blown D G r) < c)
    (ht : r^d.toNat * (r^2 * gap (blown D F r) (blown D G r)) ≤ 1/2) :
    0 ≤ dirichlet (ballVol d) (blown D G r) - c +
        2 * (r^2 * gap (blown D F r) (blown D G r)) * kinetic D F +
        exchangeDensity d.toNat * vacant (blown D F r) := by
  have hm : ‖gram D G - 1‖ = r^d.toNat * (r^2 * gap (blown D F r) (blown D G r)) := by
    rw [h.gram_diff hd hr hr' hf.1.1,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (pow_pos hr _),abs_of_pos (pow_pos hr _)]
    rfl
  have hcmp := lemma_2_1 D j G h.sobolev h.rank (h.finite hd hf.1) (hm.trans_le ht)
  have hdir := integrated_le_flat (square_scaled hd hr hr' h.sobolev) (line_scaled hd hr hr' h.rank)
  have hkin := (h.kinetic_diff hd hr hr' hf.1.1.1).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub hdir hc) (pow_pos hr _).le)
  have hle : kinetic D G ≤ kinetic D F := sub_nonpos.mp (hkin.trans
    (mul_nonpos_of_nonneg_of_nonpos (pow_pos hr _).le (sub_nonpos.mpr hl.le)))
  have hpen := mul_le_mul_of_nonneg_left hle
    (show (0:ℝ) ≤ 2*‖gram D G - 1‖ by positivity)
  have hp := (Phys.exchange_density_tendsto d.toNat (by cases d <;> decide)).2
  have hv : D.vol.real (phase G) - D.vol.real (phase F) ≤ r^d.toNat * vacant (blown D F r) := by
    rw [h.volume_diff hd hr hr' hf.1,vacant]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)) le_rfl) (pow_pos hr _).le
  rw [← hf.2,energy] at hcmp
  rw [hm] at hcmp hpen
  have hvol := mul_le_mul_of_nonneg_left hv hp.le
  simp only [measureReal_def] at hvol
  apply nonneg_of_mul_nonneg_right _ (pow_pos hr d.toNat)
  linarith only [hkin,hpen,hcmp,hvol]

end Touch

end HubbardRegion
