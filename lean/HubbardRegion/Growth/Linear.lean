-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Growth.Scale
public import HubbardRegion.Growth.Iterate

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Growth
open Ortho Variation Closure
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {x : X}

variable [TopologicalSpace X] [OpensMeasurableSpace X] {U : Set (Space d)}

/-- A proof by smooth cutoff and iteration, avoiding a trace on the moving sphere. -/
theorem linear_growth [NeZero j] {Λ R : ℝ} {family : Field d X j → Prop}
    (hd : Density.Domain D U) (hr : 0 < R)
    (hf : ∀ F, family F → MinimalInside D F Λ)
    (hcut : Cutoffs D j R) (hmean : SubharmonicEstimate D j family Λ R) :
    LinearGrowth D j family := by
  obtain ⟨V,K,hV,_,hcut⟩ := hcut
  obtain ⟨C,hC,hmean⟩ := hmean
  have hA := (Phys.exchange_density_tendsto d.toNat (by cases d <;> decide)).2
  obtain ⟨c,hc,hsmall,hcontrol⟩ := choose_c d (V := V) (K := K) hA hC Λ
  let R₀ := min (1/2:ℝ) R
  have hR₀ : R₀ ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_min (by norm_num) hr,lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  refine ⟨c/2,R₀,⟨half_pos hc.1,by linarith [hc.2]⟩,hR₀,fun F hF => ?_⟩
  obtain ⟨u,he,hu,havg⟩ := (hmean _ hF).2
  have hi := hf F hF
  refine iterate hd he (fun x => (hu x).1) ?_
  intro p r hr' hr₀ hm
  have hr1 := hr₀.trans hR₀.2.le
  have hrR := hr₀.trans (min_le_right _ _)
  obtain ⟨hv,htrim⟩ := hcut p r hr' hrR
  obtain ⟨G,hg⟩ := htrim F hi.1.1.1
  have hmass := mass_small hi.1.1.1 (hd.locallyFinite _ _) hv hm
  have hle : (∫ x in localBall D p r, density F x ∂D.vol) ≤ 1/2 := by
    refine hmass.trans (le_trans ?_ hsmall)
    calc
      _ = c^2*V * (r^2 * r^d.toNat) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((mul_le_of_le_one_right (sq_nonneg r) (pow_le_one₀ hr'.le hr1)).trans
          (pow_le_one₀ hr'.le hr1))
  have hphase := phase_cost hi hg (hd.measurable _ _) (hd.measurable _ _) hle
  exact reduce_radius hd hi.1.1.1 he hC hc.1 hr' hm
    (scale_compare d.toNat hr' hr1 hV hC hA hcontrol hmass
      (integral_nonneg (density_nonneg F)) hphase)
    (fun y => havg y (r/4) (by positivity) (by linarith))

end Growth

end HubbardRegion
