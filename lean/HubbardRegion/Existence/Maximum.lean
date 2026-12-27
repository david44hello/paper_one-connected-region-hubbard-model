-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.LocalChart

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Density
open Closure
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] {D : Geometry d X} {F : Field d X j} {U : Set (Space d)}

def supBall (D : Geometry d X) (u : X → ℝ) (p : Space d) (r : ℝ) :=
  sSup (u '' localBall D p r)

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
lemma le_supBall {u : X → ℝ} {C : ℝ} (hu : ∀ x, u x ≤ C)
    {p : Space d} {r : ℝ} {x : X} (hx : x ∈ localBall D p r) : u x ≤ supBall D u p r :=
  le_csSup ⟨C, by rintro _ ⟨y,_,rfl⟩; exact hu y⟩ ⟨x,hx,rfl⟩

lemma sup_lower (hd : Domain D U) {p : Space d} (hp : D.cover p ∈ support D F)
    {u : X → ℝ} {r c C : ℝ} (hu : ∀ x, u x ≤ C) (he : u =ᵐ[D.vol] magnitude F) (hr : 0 < r)
    (hg : (∀ᵐ x ∂D.vol.restrict (localBall D p r), magnitude F x ≤ c*r) →
      ∀ᵐ x ∂D.vol.restrict (localBall D p (r/2)), magnitude F x = 0) :
    c*r ≤ supBall D u p r := by
  by_contra! h
  have hz := hg (by
    filter_upwards [ae_restrict_mem (hd.measurable p r), ae_restrict_of_ae he] with x hx hh
    rw [← hh]
    exact (le_supBall hu hx).trans h.le)
  have hB : localBall D p (r/2) ∈ 𝓝 (D.cover p) :=
    (hd.openMap _ Metric.isOpen_ball).mem_nhds
      (Set.mem_image_of_mem _ (Metric.mem_ball_self (half_pos hr)))
  have hk := (Measure.mem_support_iff_forall _).mp hp _ hB
  rw [Measure.restrict_apply (hd.measurable _ _)] at hk
  have hh : ∀ᵐ x ∂D.vol, x ∉ localBall D p (r / 2) ∩ phase F := by
    filter_upwards [(ae_restrict_iff' (hd.measurable _ _)).mp hz] with x hx hx'
    exact (Real.sqrt_pos.mpr (show 0 < density F x from hx'.2)).ne' (hx hx'.1)
  exact hk.ne' (by simpa using! ae_iff.mp hh)

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
lemma integral_upper {u : X → ℝ} {C : ℝ} (hs : SobolevTuple D F)
    (he : u =ᵐ[D.vol] magnitude F) {B : Set X} (hf : D.vol B < ⊤)
    (hu : ∀ᵐ x ∂D.vol.restrict B, u x ≤ C) :
    (∫ x in B, u x ∂D.vol) ≤ (D.vol (B ∩ phase F)).toReal * C := by
  have hm := Ortho.phase_nullMeasurable hs
  have hu' : AEStronglyMeasurable u D.vol := (Real.continuous_sqrt.comp_aestronglyMeasurable
      (Ortho.measurable_density hs).aestronglyMeasurable).congr he.symm
  have hint : IntegrableOn u B D.vol := by
    refine IntegrableOn.of_bound hf hu'.restrict C ?_
    filter_upwards [hu, ae_restrict_of_ae he] with x hx hx'
    have hn : 0 ≤ u x := hx'.symm ▸ Real.sqrt_nonneg _
    rwa [Real.norm_eq_abs, abs_of_nonneg hn]
  have hmr : NullMeasurableSet (phase F) (D.vol.restrict B) := hm.mono Measure.restrict_le_self
  have hi : Integrable ((phase F).indicator (fun _ => C)) (D.vol.restrict B) :=
    (integrableOn_const hf.ne).indicator₀ hmr
  have hle : u ≤ᵐ[D.vol.restrict B] (phase F).indicator (fun _ => C) := by
    filter_upwards [hu, ae_restrict_of_ae he] with x hx hx'
    by_cases h : x ∈ phase F
    · rwa [Set.indicator_of_mem h]
    · have hz : magnitude F x = 0 := by simp [magnitude, density, zero_off_phase F h]
      rw [Set.indicator_of_notMem h, hx', hz]
  refine (integral_mono_ae hint hi hle).trans_eq ?_
  rw [integral_indicator₀ hmr, Measure.restrict_restrict₀ hmr, Set.inter_comm, setIntegral_const,
    smul_eq_mul]
  rfl

lemma sup_upper (hd : Domain D U) (hs : SobolevTuple D F)
    {p : Space d} {u : X → ℝ} (he : u =ᵐ[D.vol] magnitude F)
    {C r : ℝ} (hc : 0 < C) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ C) (hr : 0 < r)
    (hm : ∀ y, u (D.cover y) ≤ C / r ^ d.toNat *
      ∫ x in localBall D y r, u x ∂D.vol) :
    supBall D u p r ≤ C * ((D.vol (localBall D p (2*r) ∩ phase F)).toReal / r ^ d.toNat) *
      supBall D u p (2*r) := by
  have hmem : D.cover p ∈ localBall D p r :=
    Set.mem_image_of_mem _ (Metric.mem_ball_self hr)
  refine csSup_le ⟨_,Set.mem_image_of_mem _ hmem⟩ ?_
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  have hsub : localBall D y r ⊆ localBall D p (2*r) := by
    apply Set.image_mono
    intro x hx
    rw [Metric.mem_ball] at hx hy ⊢
    linarith [dist_triangle x y p]
  have hle := integral_upper hs he (hd.locallyFinite y r)
    ((ae_restrict_mem (hd.measurable y r)).mono
      fun _ h => le_supBall (fun z => (hu z).2) (hsub h))
  have hvol := ENNReal.toReal_mono ((measure_mono Set.inter_subset_left).trans_lt
    (hd.locallyFinite p (2*r))).ne (measure_mono
      (Set.inter_subset_inter hsub (Set.Subset.rfl : phase F ⊆ phase F)))
  have hm0 := (hu (D.cover y)).1.trans (le_supBall (fun z => (hu z).2)
    (hsub (Set.mem_image_of_mem _ (Metric.mem_ball_self hr))))
  refine (hm y).trans ((mul_le_mul_of_nonneg_left (hle.trans
    (mul_le_mul_of_nonneg_right hvol hm0)) (by positivity)).trans_eq ?_)
  ring

end Density

end HubbardRegion
