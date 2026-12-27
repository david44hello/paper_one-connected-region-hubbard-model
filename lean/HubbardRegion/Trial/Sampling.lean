-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Variation
public import HubbardRegion.Trial.Bond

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

variable [PseudoMetricSpace X] {n : X → Direction} {G : Field d X j}

variable (b : Frame n G) (g : Grid D O (pack G) t k)

variable [OpensMeasurableSpace X]

variable [T2Space X] (h : Texture D O n G)
include h

lemma Frame.move_limit (p : Profile d) (i : Fin j) :
    Tendsto ((b.sample g).move p i) atTop
      (𝓝 (along D O n G i + (1-p.v)^2 * across D O n G i)) := by
  let f := fun a x => ‖G.grad i a x - p.v • normalPart n G i a x‖^2
  have ht (a : Fin d.toNat) := g.quadrature (w := ez a)
    (F := fun r x y => ‖p.gradient n G i a r x y‖^2) (f := f a)
    h.smooth.1.measurableSet h.smooth.2.1 (p.consistency i h a) (p.zero_gradient i h a)
  have he : (∑ a, ∫ x in O, f a x ∂D.vol) = along D O n G i +
      (1-p.v)^2 * across D O n G i := by
    rw [← integral_finsetSum _ (fun a _ => (ht a).1),← h.split_integral g]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem h.smooth.1.measurableSet] with x hx
    exact Finset.sum_congr rfl fun a _ =>
      perpendicular_square (n x) (h.smooth.2.2.2.1 _ hx) (G.grad i a x) p.v
  rw [← he]
  refine (tendsto_finsetSum _ (fun a _ => (ht a).2)).congr' ?_
  filter_upwards [g.side.eventually (eventually_gt_atTop p.spanSize)] with m hm
  exact (b.move_sum g p m i (p.clean hm)).symm

theorem Frame.converges :
    (b.sample g).Converges (along D O n G) (across D O n G)
      (exchangeDensity d.toNat * (D.vol O).toReal) :=
  ⟨g.large,g.side,g.ratio,b.gram_limit g h,b.mass_limit g h,b.normal_limit g h,b.osc_limit g h,
    b.move_limit g h,g.exterior_limit h.smooth.2.1⟩

include g in
theorem Texture.upper (hj : 1 ≤ j) (c : ℝ) (hc : trialCost D O n G < c) :
    ∀ᶠ m in atTop, (t m).scaledY d j < c := by
  obtain ⟨u⟩ := frame_exists h g
  apply (u.converges g h).upper hj
  simpa only [trialCost,h.orbitals g] using hc

end Trial

end HubbardRegion
