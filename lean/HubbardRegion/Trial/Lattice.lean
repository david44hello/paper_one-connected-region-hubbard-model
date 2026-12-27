-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Cost

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Pieces.Turn Resistor Discrete
variable {d : Dim} {s : Sample} {V : Type} [AddCommGroup V] [DecidableEq V]

open scoped Matrix.Norms.L2Operator Matrix ComplexOrder

lemma wrap_step (d : Dim) (L : ℕ) (c : Fin d.toNat) :
    wrap d L (ez c) = Pi.single c 1 := by
  ext i
  simp [wrap,ez,Pi.single_apply]

theorem pattern_upper {j : ℕ} (hj : 1 ≤ j) (p : Profile d)
    (u : Directions d (Sites d s)) (φ : Fin j → Sites d s → ℂ) {Ω : Finset (Sites d s)}
    (hoff : ∀ x ∉ Ω, ∀ i, φ i x = 0)
    (hm : ‖massMatrix φ - 1‖ ≤ 1/2)
    {h M δ : ℝ} (hh : 0 ≤ h) (hd : 0 < δ)
    (hu : ∀ a z, ‖u.slope a z‖ ≤ M) (hM : 0 ≤ M)
    (hs : p.vari M h j ≤ 1) (hc : p.Clean (wrap d s.L)) :
    s.scaledY d j ≤ (1+2*‖massMatrix φ - 1‖) *
      (∑ i, (s.R d)^2 * p.boundCost (wrap d s.L) u M δ h j (φ i)) + exterior d s Ω := by
  let e := wrap d s.L
  have hsmall := p.counted e h u hh hu hM hs
  refine (upper_raw hj _ hsmall hd φ hoff hm).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)) le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simpa only [wrap_step,Profile.vari,e] using! p.total_estimate (wrap d s.L) u hh j (φ i) hc hd hu

end Trial

end HubbardRegion
