-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Shrink

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Slab

variable {d : Dim} {j : ℕ} {i : Fin d.toNat} {b : ℝ}
variable {F : Field d (Space d) j}


lemma whole_ball (p : Space d) (r : ℝ) :
    localBall (whole d) p r = Metric.ball p r := by simp [whole,localBall]

lemma supported_phase (F : Field d (Space d) j) :
    ∀ᵐ x ∂volume, x ∈ phase F → x ∈ support (whole d) F :=
  (ae_restrict_iff (show MeasurableSet (support (whole d) F) from
    Measure.isClosed_support.measurableSet)).mp Measure.support_mem_ae

lemma phase_positive (F : Field d (Space d) j) {x : Space d} (hx : x ∈ phase F) :
    0 < magnitude F x := Real.sqrt_pos.mpr hx

lemma high_point {p : Space d} (hp : p ∈ support (whole d) F)
    {u : Space d → ℝ} (he : u =ᵐ[volume] magnitude F) {r c : ℝ} (hr : 0 < r)
    (hg : (∀ᵐ x ∂volume.restrict (Metric.ball p r), magnitude F x ≤ c*r) →
      ∀ᵐ x ∂volume.restrict (Metric.ball p (r/2)), magnitude F x = 0) :
    ∃ y ∈ Metric.ball p r, c*r < u y := by
  by_contra! h
  have hz := hg (by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae he] with x hx hh
    rw [← hh]
    exact h x hx)
  have hk := (Measure.mem_support_iff_forall p).mp hp _ (Metric.ball_mem_nhds p (half_pos hr))
  change 0 < (volume.restrict (phase F)) (Metric.ball p (r / 2)) at hk
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet] at hk
  have hh : ∀ᵐ x ∂volume, x ∉ Metric.ball p (r / 2) ∩ phase F := by
    filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hz] with x hx hx'
    exact (phase_positive F hx'.2).ne' (hx hx'.1)
  exact hk.ne' (by simpa using! ae_iff.mp hh)

lemma integral_phase_bound {u : Space d → ℝ} {C : ℝ} (hs : SobolevTuple (whole d) F)
    (he : u =ᵐ[volume] magnitude F) {B : Set (Space d)}
    (hf : volume B < ⊤) (hu : ∀ᵐ x ∂volume.restrict B, u x ≤ C) :
    (∫ x in B, u x) ≤ (volume (B ∩ phase F)).toReal * C := by
  have hm : NullMeasurableSet (phase F) volume := Ortho.phase_nullMeasurable hs
  have hu' : AEStronglyMeasurable u volume := by
    have hm' : AEMeasurable (density F) volume := Ortho.measurable_density hs
    exact (Real.continuous_sqrt.comp_aestronglyMeasurable
      hm'.aestronglyMeasurable).congr he.symm
  have hint : IntegrableOn u B volume := by
    refine IntegrableOn.of_bound hf hu'.restrict C ?_
    filter_upwards [hu, ae_restrict_of_ae he] with x hx hx'
    have hn : 0 ≤ u x := hx'.symm ▸ Real.sqrt_nonneg _
    rwa [Real.norm_eq_abs, abs_of_nonneg hn]
  have hi : Integrable ((phase F).indicator (fun _ => C)) (volume.restrict B) :=
    (integrableOn_const hf.ne).indicator₀ (hm.mono_ac Measure.restrict_le_self.absolutelyContinuous)
  have hle : u ≤ᵐ[volume.restrict B] (phase F).indicator (fun _ => C) := by
    filter_upwards [hu, ae_restrict_of_ae he] with x hx hx'
    by_cases h : x ∈ phase F
    · rwa [Set.indicator_of_mem h]
    · have hz : magnitude F x = 0 := by simp [magnitude, density, zero_off_phase F h]
      rw [Set.indicator_of_notMem h, hx', hz]
  refine (integral_mono_ae hint hi hle).trans_eq ?_
  rw [integral_indicator₀ (hm.mono_ac Measure.restrict_le_self.absolutelyContinuous),
    Measure.restrict_restrict₀ (hm.mono_ac Measure.restrict_le_self.absolutelyContinuous), Set.inter_comm, setIntegral_const, smul_eq_mul]
  rfl

def Thick (F : Field d (Space d) j) (δ : ℝ) : Prop :=
  ∀ p ∈ support (whole d) F,
    δ ≤ ((volume.restrict (phase F)) (Metric.ball p 2)).toReal

theorem thick_of_regularity
    (hr : SubharmonicEstimate (whole d) j (wholeOrBox d j) (boxCost d j 1) 1)
    (hg : LinearGrowth (whole d) j (wholeOrBox d j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F, wholeOrBox d j F → Thick F δ := by
  obtain ⟨C,hC,hm⟩ := hr
  obtain ⟨c,r,hc,hr,hg⟩ := hg
  refine ⟨c*r / (C*C), div_pos (mul_pos hc.1 hr.1) (mul_pos hC hC), ?_⟩
  intro F hF p hp
  obtain ⟨u,he,hu,ha⟩ := (hm F hF).2
  have hs : Competitor (whole d) F := by
    rcases hF with h|⟨_,_,h,_⟩ <;> exact h.1
  have hh := hg F hF p r hr.1 le_rfl
  simp only [whole_ball] at hh
  obtain ⟨y,hy,hy'⟩ := high_point hp he hr.1 hh
  have hb := ha y 1 one_pos le_rfl
  rw [whole_ball, one_pow, div_one] at hb
  have hupper := integral_phase_bound (F := F) hs.1.1 he
    (B := Metric.ball y 1) (C := C) measure_ball_lt_top
    (Eventually.of_forall fun x => (hu x).2)
  have hsub : Metric.ball y 1 ⊆ Metric.ball p 2 := by
    intro x hx
    rw [Metric.mem_ball] at hx hy ⊢
    linarith [dist_triangle x y p,hr.2]
  have hvol := ENNReal.toReal_mono (show volume (Metric.ball p 2 ∩ phase F) ≠ ⊤ from
    ne_top_of_le_ne_top hs.2.1 (measure_mono Set.inter_subset_right))
    (measure_mono (Set.inter_subset_inter hsub Set.Subset.rfl) :
      volume (Metric.ball y 1 ∩ phase F) ≤ volume (Metric.ball p 2 ∩ phase F))
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hupper hC.le
  have h2 := mul_le_mul_of_nonneg_right hvol (mul_self_nonneg C)
  change u y ≤ C * ∫ x in Metric.ball y 1, u x ∂volume at hb
  linarith only [hy',hb,h1,h2]

end Slab

end HubbardRegion
