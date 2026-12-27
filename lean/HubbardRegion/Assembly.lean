-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Sections
public import HubbardRegion.Strict

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]

/-- With essential support, the inclusion of the positive set in the support
modulo null sets is automatic. Lemma 2.5 provides the converse. -/
lemma support_agrees [TopologicalSpace X] [OpensMeasurableSpace X]
    [HereditarilyLindelofSpace X] (D : Geometry d X) (F : Field d X j)
    (h : D.vol (support D F \ phase F) = 0) :
    support D F =ᵐ[D.vol] phase F := by
  have hm : MeasurableSet (support D F) := Measure.isClosed_support.measurableSet
  have hp : ∀ᵐ x ∂D.vol.restrict (phase F), x ∈ support D F := Measure.support_mem_ae
  have hq : ∀ᵐ x ∂D.vol, x ∈ phase F → x ∈ support D F := (ae_restrict_iff hm).mp hp
  have hn : ∀ᵐ x ∂D.vol, x ∉ support D F \ phase F := by
    rw [ae_iff]
    simpa using! h
  filter_upwards [hq, hn] with x hx hy
  exact propext ⟨fun hs => Classical.byContradiction fun hf => hy ⟨hs, hf⟩, hx⟩

lemma connected_of_existence [TopologicalSpace X] [OpensMeasurableSpace X]
    [HereditarilyLindelofSpace X] {D : Geometry d X} (he : Existence D j)
    (hc : ∀ F : Field d X j, Minimizes D F → IsConnected (support D F)) :
    ConnectedMinimizers D j := by
  intro F hf
  obtain ⟨hk, hnull⟩ := he.2 F hf
  exact ⟨hk, hc F hf, support_agrees D F hnull⟩

theorem connected_from_support
    (he : ∀ j : ℕ, 1 ≤ j → Existence (whole d) j ∧ ∀ l, Existence (periodic d l) j)
    (hc : ∀ j : ℕ, 1 ≤ j →
      (∀ F : Field d (Space d) j, Minimizes (whole d) F → IsConnected (support (whole d) F)) ∧
      ∀ (l : Period) (F : Field d (Torus d l) j), Minimizes (periodic d l) F →
        IsConnected (support (periodic d l) F)) : ConnectedTheorem d := by
  have hwhole (j : ℕ) (hj : 1 ≤ j) := connected_of_existence (he j hj).1 (hc j hj).1
  exact ⟨fun j hj => ⟨hwhole j hj, fun l =>
    connected_of_existence ((he j hj).2 l) ((hc j hj).2 l)⟩,
    strict_binding_of_connected (fun j hj => (he j hj).1.1) hwhole⟩

/-- Lower tests express the projected lower bound without any implicit
finiteness or boundedness assumption on a liminf. -/
def ProjectedLower (D : Geometry d X) (j : ℕ) (target : Filter ℝ) : Prop :=
  ∀ t : ℕ → Sample, Scaling d t target → ∀ c < cost D j, ∀ᶠ i in atTop, c < (t i).scaledY d j

theorem limit_from_bounds [PseudoMetricSpace X] {D : Geometry d X} {target : Filter ℝ}
    {b : ℝ} (hb : 0 < b) (hl : ∀ᶠ x in target, b ≤ x) (hj : 1 ≤ j)
    (hs : SmoothApprox D j) (hu : TrialUpper D j target) (hlo : ProjectedLower D j target) :
    EnergyLimit d j target (cost D j) := by
  apply energyLimit_of_projected hj hb hl
  intro t h
  exact tendsto_order.mpr ⟨hlo t h, upper_from_smooth_trials hs hu h⟩

theorem limit_from_variational_steps
    (he : ∀ j : ℕ, 1 ≤ j → Attained (whole d) j ∧ ∀ l, Attained (periodic d l) j)
    (hs : ∀ j : ℕ, 1 ≤ j → SmoothApprox (whole d) j ∧ ∀ l, SmoothApprox (periodic d l) j)
    (hu : ∀ j : ℕ, 1 ≤ j → TrialUpper (whole d) j atTop ∧
      ∀ l : Period, TrialUpper (periodic d l) j (𝓝 l.val))
    (hlo : ∀ j : ℕ, 1 ≤ j → ProjectedLower (whole d) j atTop ∧
      ∀ l : Period, ProjectedLower (periodic d l) j (𝓝 l.val)) : LimitTheorem d := by
  intro j hj
  refine ⟨⟨(he j hj).1, limit_from_bounds one_pos (eventually_ge_atTop 1) hj
    (hs j hj).1 (hu j hj).1 (hlo j hj).1⟩, ?_⟩
  intro l
  have hpos := l.property
  have hb : ∀ᶠ x in 𝓝 l.val, l.val/2 ≤ x :=
    (eventually_gt_nhds (show l.val/2 < l.val by linarith)).mono fun _ h => h.le
  exact ⟨(he j hj).2 l, limit_from_bounds (half_pos hpos) hb hj
    ((hs j hj).2 l) ((hu j hj).2 l) ((hlo j hj).2 l)⟩

end HubbardRegion
