-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Scale
public import HubbardRegion.Contact.LocalCost

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Growth Variation
variable {R r : ℝ} {U : Set (Space d)} {u : X → ℝ}
  {du : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

abbrev focus (D : Geometry d X) (F : Field d X j) (φ : Space d → ℝ) (r : ℝ) :=
  zoom (trim D F (rescale φ r)) r

def height (D : Geometry d X) (F : Field d X j) (r : ℝ) (x : Space d) :=
  magnitude F (D.cover (r • x)) / r

lemma zoom_value (D : Geometry d X) (F : Field d X j) {χ : Space d → ℝ}
    (hr : 0 < r) (i : Fin j) (x : Space d) :
    (focus D F χ r).value i x = χ x • (r⁻¹ • F.value i (D.cover (r • x))) := by
  simp only [focus,zoom,blowUp,whole,id_eq,zero_add,trim,Cutoff.trim,lift,
    Function.comp_apply,rescale,inv_smul_smul₀ hr.ne']
  rw [smul_comm]

lemma focus_density (hr : 0 < r) (φ : Space d → ℝ) (x : Space d) :
    density (focus D F φ r) x = φ x ^ 2 * height D F r x ^ 2 := by
  unfold height
  rw [div_pow,sq_magnitude]
  simp [density,zoom_value D F hr,norm_smul,mul_pow,← Finset.mul_sum,inv_pow,div_eq_mul_inv,
    mul_comm]

lemma focus_magnitude (hr : 0 < r) (hn : ∀ x, 0 ≤ φ x) (x : Space d) :
    magnitude (focus D F φ r) x = φ x * height D F r x := by
  have hm : 0 ≤ height D F r x := div_nonneg (Real.sqrt_nonneg _) hr.le
  rw [← sq_eq_sq₀ (show 0 ≤ magnitude _ _ from Real.sqrt_nonneg _) (mul_nonneg (hn x) hm),
    sq_magnitude,focus_density hr,mul_pow]

lemma zoom_kinetic {G : Field d (Space d) j} (hg : SobolevTuple (whole d) G)
    (hr : 0 < r) :
    kinetic (whole d) (zoom G r) = (r^d.toNat)⁻¹ * kinetic (whole d) G := by
  have he (x : Space d) : kineticDensity (zoom G r) x = kineticDensity G (r • x) := by
    let H := (⟨fun i _ => G.value i (r • x),fun i a _ => G.grad i a (r • x)⟩ :
      Field d (Space d) j)
    have hv (i) : (zoom G r).value i x = r⁻¹ • H.value i x := by simp [zoom,blowUp,whole,H]
    have hp := scaled_project (F := H) _ (inv_ne_zero hr.ne') (zoom G r) hv
    have hgrad (i a) : (zoom G r).grad i a x = G.grad i a (r • x) := by simp [zoom,blowUp,whole]
    simp only [kineticDensity,hp,hgrad]
    rfl
  rw [Direct.kinetic_eq chart_whole (zoom_h1 hg hr),Direct.kinetic_eq chart_whole hg]
  simp_rw [he]
  exact scale_integral hr (kineticDensity G)

lemma focus_cost [NeZero j] [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]
    {Λ : ℝ} (h : Atlas D R) (hφ : InteriorTest (Metric.ball 0 2) φ)
    (hf : MinimalInside D F Λ) (hr : 0 < r) (hr' : 2*r ≤ R) :
    SobolevTuple (whole d) (focus D F φ r) ∧ RankOne (whole d) (focus D F φ r) ∧
    kinetic (whole d) (focus D F φ r) ≤
      Λ * r^2 * (∫ x, φ x ^ 2 * height D F r x ^ 2) +
      ∫ x, weightSq φ x * height D F r x ^ 2 := by
  obtain ⟨U,hd,hs⟩ := h.around 0
  have hsub := (Metric.ball_subset_ball hr').trans hs
  have ht := scaled_test hφ hr
  have hh : InteriorTest U (rescale φ r) := ⟨ht.1,ht.2.1,ht.2.2.trans hsub⟩
  have hg := cut_H1 hd.chart hf.1.1.1 hh
  refine ⟨zoom_h1 hg hr,zoom_rank (cut_rank hd.chart hf.1.1.2.2 hh.2.2) hr,?_⟩
  have hcmp := chart_cost h hd hr' hsub ht hf
  let J := (r^d.toNat)⁻¹
  let T := trim D F (rescale φ r)
  have he (x) : density T (r • x) = r^2 * (φ x ^ 2 * height D F r x ^ 2) := by
    rw [height,div_pow,sq_magnitude]
    have h₁ (i) : T.value i (r • x) = φ x • F.value i (D.cover (r • x)) := by
      simp [T,Cutoff.trim,lift,rescale,inv_smul_smul₀ hr.ne']
    have h₂ : density T (r • x) = φ x ^ 2 * density F (D.cover (r • x)) := by
      simp [density,h₁,norm_smul,mul_pow,Finset.mul_sum]
    rw [h₂]
    field_simp
  have hw (x) : weightSq (rescale φ r) (r • x) * density F (D.cover (r • x)) =
      weightSq φ x * height D F r x ^ 2 := by
    rw [height,div_pow,sq_magnitude]
    simp only [weightSq,gradientSq,partialχ,rescale_at hφ.1,inv_smul_smul₀ hr.ne',
      mul_pow,← Finset.mul_sum,inv_pow]
    ring
  have h₁ := scale_integral hr (density T)
  have h₂ := scale_integral hr (fun x => weightSq (rescale φ r) x * density F (D.cover x))
  simp_rw [he,integral_const_mul,smul_eq_mul] at h₁
  simp_rw [hw,smul_eq_mul] at h₂
  rw [focus,zoom_kinetic hg hr,h₂]
  rw [mul_assoc Λ, h₁]
  refine (mul_le_mul_of_nonneg_left hcmp (show 0 ≤ J by unfold J; positivity)).trans_eq ?_
  unfold J T
  ring

end Contact

end HubbardRegion
