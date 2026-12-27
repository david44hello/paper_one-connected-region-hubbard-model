-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Anchor
public import HubbardSurface.Sec5Localize

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Resistor Discrete
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

variable {X : Type} [MeasurableSpace X] {D : Geometry d X} {O K : Set X}

open HubbardSurface Sec5

def unwrap (s : Sample) (z : Sites d s) : Lattice d := fun i => windowCoord (z i)

lemma rewrap (z : Sites d s) : wrap d s.L (unwrap s z) = z := by
  funext i
  exact intCast_windowCoord _

lemma wint (u : Lattice d) (hu : 2 * ‖(s.R d)⁻¹ • vec u‖ < s.ratio d) :
    unwrap s (wrap d s.L u) = u := by
  have hr := s.R_pos d
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,Sample.ratio] at hu
  have hb : 2 * ‖vec u‖ < (s.L:ℝ) := by field_simp at hu; exact hu
  funext i
  have hi : |(u i:ℝ)| ≤ ‖vec u‖ := by
    simpa only [vec,PiLp.toLp_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (vec u) i
  apply windowCoord_intCast
  · exact_mod_cast (show -(s.L:ℝ) ≤ 2*(u i:ℝ) by linarith [(abs_le.mp hi).1])
  exact_mod_cast (show 2*(u i:ℝ) < (s.L:ℝ) by linarith [(abs_le.mp hi).2])

def wloc (d : Dim) (s : Sample) (x : Space d) := wrap d s.L (locate d (s.R d) x)
def wpoint (s : Sample) (z : Sites d s) := (s.R d)⁻¹ • vec (unwrap s z)

lemma wloc_meas (s : Sample) (z : Sites d s) : MeasurableSet {x | wloc d s x = z} := by
  have hm : Measurable (locate d (s.R d)) := by unfold locate; fun_prop
  exact hm (Set.Countable.measurableSet (Set.to_countable {y | wrap d s.L y = z}))

variable {U S : Set (Space d)}

lemma window_valid (hU : Bornology.IsBounded U) (ht : Scaling d t atTop)
    (w : Lattice d) :
    ∀ᶠ m in atTop, ∀ x ∈ U,
      unwrap (t m) (step (t m) w (wloc d (t m) x)) = locate d ((t m).R d) x + w := by
  obtain ⟨M,hM⟩ := hU.subset_closedBall 0
  filter_upwards [shifted_small (fun m => (t m).R_pos d) ht.1 w one_pos,
    ht.2.eventually (eventually_gt_atTop (2*(M+1)))] with m hm hr
  intro x hx
  rw [step,wloc,← map_add]
  apply wint
  rw [vec_add,smul_add]
  have hv := dist_triangle (0:Space d) x (anchor ((t m).R d) x + ((t m).R d)⁻¹ • vec w)
  rw [dist_zero_left,dist_zero_left] at hv
  have hh := Metric.mem_closedBall.mp (hM hx)
  rw [dist_zero_right] at hh
  exact lt_trans (by change 2 * ‖anchor _ x + _‖ < _; linarith only [hm x,hv,hh]) hr

end Trial

end HubbardRegion
