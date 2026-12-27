-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Growth.Atlas

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Growth
open Ortho Closure
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {x : X}

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]
  {R r : ℝ} {p : Space d}

omit [OpensMeasurableSpace X] [T2Space X] in
lemma Atlas.down_cont (h : Atlas D R) {b : X → ℝ} (hb : Continuous (b ∘ D.cover)) :
    Continuous b := by
  obtain ⟨_,hd,_⟩ := h.around 0
  rw [continuous_def]
  intro s ho
  have he : D.cover '' (D.cover ⁻¹' (b ⁻¹' s)) = b ⁻¹' s := by
    ext x
    obtain ⟨y,rfl⟩ := h.onto x
    exact ⟨by rintro ⟨z,hz,he⟩; rw [← he]; exact hz, fun h => ⟨y,h,rfl⟩⟩
  rw [← he]
  exact hd.openMap _ (ho.preimage hb)

omit [OpensMeasurableSpace X] in
lemma Atlas.descend (h : Atlas D R) (hr : r ≤ R)
    {f : Space d → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ht : tsupport f ⊆ Metric.ball p r) :
    ∃ σ : X → Space d, (∀ y, D.cover (σ y) = y) ∧
      (∀ y ∈ localBall D p r, σ y ∈ Metric.ball p r) ∧
      ContDiff ℝ ∞ (f ∘ σ ∘ D.cover) ∧ ∀ x,
        fderiv ℝ (f ∘ σ ∘ D.cover) x = fderiv ℝ f (σ (D.cover x)) := by
  have hex (y : X) : ∃ x, D.cover x = y ∧ (y ∈ localBall D p r → x ∈ Metric.ball p r) := by
    by_cases hy : y ∈ localBall D p r
    · obtain ⟨x,hx,rfl⟩ := hy
      exact ⟨x,rfl,fun _ => hx⟩
    · obtain ⟨x,hx⟩ := h.onto y
      exact ⟨x,hx,fun hm => (hy hm).elim⟩
  choose σ hσ hmem using hex
  obtain ⟨U,hU,hb⟩ := h.around p
  have hi := hU.inj.mono ((Metric.ball_subset_ball hr).trans hb)
  have he (x) : ContDiffAt ℝ ∞ (f ∘ σ ∘ D.cover) x ∧
      fderiv ℝ (f ∘ σ ∘ D.cover) x = fderiv ℝ f (σ (D.cover x)) := by
    by_cases hx : D.cover x ∈ localBall D p r
    · let v := σ (D.cover x) - x
      have hv : x + v = σ (D.cover x) := by unfold v; abel
      have ha : (f ∘ σ ∘ D.cover) =ᶠ[𝓝 x] fun y => f (y+v) := by
        have ht' : Continuous (fun y => y+v) := continuous_id.add continuous_const
        filter_upwards [ht'.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (show x+v ∈ Metric.ball p r by rw [hv]; exact hmem _ hx))]
          with y hy
        have hy' : D.cover (y+v) = D.cover y := h.shift x _ (hσ _).symm y
        have hz : D.cover y ∈ localBall D p r := ⟨y+v,hy,hy'⟩
        exact congrArg f (hi (hmem _ hz) hy ((hσ _).trans hy'.symm))
      refine ⟨(hs.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq ha,?_⟩
      rw [ha.fderiv_eq, fderiv_comp_add_right,hv]
    · have hn : D.cover x ∉ D.cover '' tsupport f :=
        fun hm => hx (Set.image_mono ht hm)
      have ho : IsOpen (D.cover '' tsupport f)ᶜ :=
        ((show IsCompact (tsupport f) from hc).image h.cont).isClosed.isOpen_compl
      have ha : (f ∘ σ ∘ D.cover) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [h.cont.continuousAt.preimage_mem_nhds (ho.mem_nhds hn)] with y hy
        exact image_eq_zero_of_notMem_tsupport (f := f) (x := σ (D.cover y)) (fun hz => hy ⟨_,hz,hσ _⟩)
      refine ⟨contDiffAt_const.congr_of_eventuallyEq ha,?_⟩
      rw [ha.fderiv_eq,fderiv_const_apply, fderiv_of_notMem_tsupport ℝ
        (show σ (D.cover x) ∉ tsupport f from fun hz => hn ⟨_,hz,hσ _⟩)]
  exact ⟨σ,hσ,hmem,contDiff_iff_contDiffAt.mpr fun x => (he x).1,fun x => (he x).2⟩

end Growth

end HubbardRegion
