-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Trial
public import HubbardRegion.Contact.Scale

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

open Trial

def inflate (F : Field d (Space d) j) (r : ℝ) : Field d (Space d) j where
  value i x := Real.sqrt (r^d.toNat) • F.value i (r • x)
  grad i a x := (Real.sqrt (r^d.toNat) * r) • F.grad i a (r • x)

lemma dilation_volume (hr : 0 < r) (O : Set (Space d)) :
    volume ((r • ·) ⁻¹' O) = ENNReal.ofReal ((r^d.toNat)⁻¹) * volume O := by
  rw [Measure.addHaar_preimage_smul volume hr.ne',finrank_euclideanSpace_fin,
    abs_of_pos (by positivity)]

lemma dilation_gram (hr : 0 < r) (F : Field d (Space d) j) :
    gram (whole d) (inflate F r) = gram (whole d) F := by
  ext i k
  have he (x : Space d) :
      ⟪(inflate F r).value i x,(inflate F r).value k x⟫_ℂ =
        r^d.toNat • ⟪F.value i (r • x),F.value k (r • x)⟫_ℂ := by
    simp only [inflate]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) _ (F.value i _),
      RCLike.real_smul_eq_coe_smul (K := ℂ) _ (F.value k _),inner_smul_real_left,
      inner_smul_real_right,smul_smul,← sq,Real.sq_sqrt (by positivity)]
  simp only [gram,Matrix.of_apply,he,whole]
  rw [integral_smul,Contact.scale_integral hr (fun x => ⟪F.value i x,F.value k x⟫_ℂ),
    smul_inv_smul₀ (by positivity : r^d.toNat ≠ 0)]

lemma inflate_smooth (hs : SmoothTexture (whole d) O n F) (hr : 0 < r) :
    SmoothTexture (whole d) ((r • ·) ⁻¹' O) (n ∘ (r • ·)) (inflate F r) := by
  have hlin : ContDiff ℝ ∞ (fun x : Space d => r • x) := by fun_prop
  refine ⟨hs.1.preimage hlin.continuous,?_,?_,fun x hx => hs.2.2.2.1 _ hx,?_,?_⟩
  · change volume _ ≠ ⊤
    rw [dilation_volume hr]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.2.1
  · have hn : ContDiffOn ℝ ∞ n O := hs.2.2.1
    exact hn.comp hlin.contDiffOn (Set.mapsTo_preimage _ _)
  · rw [dilation_gram hr,hs.2.2.2.2.1]
  intro i
  obtain ⟨hf,hc,ho,hg,hp⟩ := hs.2.2.2.2.2 i
  change ContDiff ℝ ∞ (F.value i) at hf
  let e : Space d ≃ₜ Space d := Homeomorph.smulOfNeZero r hr.ne'
  have hsub : tsupport ((inflate F r).value i) ⊆ tsupport (F.value i ∘ e) :=
    tsupport_smul_subset_right (fun _ => Real.sqrt (r^d.toNat)) _
  refine ⟨(contDiff_const (c := Real.sqrt (r^d.toNat))).smul (hf.comp hlin),
    (hc.comp_homeomorph e).isCompact.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans ((tsupport_comp_subset_preimage (F.value i) e.continuous).trans
      (Set.preimage_mono ho)),?_,?_⟩
  · intro a x
    have hd := (((hf.differentiable (by simp) (r • x)).hasFDerivAt).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)).const_smul (Real.sqrt (r^d.toNat))
    change HasFDerivAt ((inflate F r).value i ∘ (whole d).cover) _ x at hd
    rw [hd.fderiv]
    change ∀ a x, F.grad i a x = fderiv ℝ (F.value i) x (axis (d := d) a) at hg
    simp only [inflate,hg,whole,id_eq,ContinuousLinearMap.comp_apply,
      smul_apply,ContinuousLinearMap.id_apply,map_smul,mul_smul]
  intro x hx
  exact (Smooth.proj_real _ _ _).trans (congrArg (Real.sqrt (r^d.toNat) • ·) (hp _ hx))

lemma inflate_term (hr : 0 < r) (n : Space d → Direction) (F : Field d (Space d) j)
    (i : Fin j) (x : Space d) :
    term (n ∘ (r • ·)) (inflate F r) i x = (r^d.toNat * r^2) * term n F i (r • x) := by
  rw [term,term,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [normalPart,parallel,inflate,Function.comp_apply,Smooth.proj_real,← smul_sub,
    norm_smul,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ r^d.toNat)]
  ring

lemma dilation_energy (hs : SmoothTexture (whole d) O n F) (hr : 0 < r) (i : Fin j) :
    orbitalEnergy (whole d) ((r • ·) ⁻¹' O) (n ∘ (r • ·)) (inflate F r) i =
      r^2 * orbitalEnergy (whole d) O n F i := by
  rw [orbital_full (inflate_smooth hs hr),orbital_full hs]
  simp_rw [inflate_term hr]
  rw [integral_const_mul,Contact.scale_integral hr (term n F i),smul_eq_mul]
  field_simp

lemma scaled_trial (hs : SmoothTexture (whole d) O n F) (hr : 0 < r) (S : Finset (Fin j)) :
    cost (whole d) S.card ≤ r^2 * (∑ i ∈ S, orbitalEnergy (whole d) O n F i) +
      exchangeDensity d.toNat * ((r^d.toNat)⁻¹ * (volume O).toReal) := by
  simpa only [dilation_energy hs hr,← Finset.mul_sum,dilation_volume hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (r^d.toNat)⁻¹)] using
    partial_trial (inflate_smooth hs hr) S

end Size

end HubbardRegion
