-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Box

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Cutoff
open scoped Matrix.Norms.L2Operator
variable {d : Dim} {j : ℕ} {F : Field d (Space d) j}

def trim (a : Space d → ℝ) (F : Field d (Space d) j) : Field d (Space d) j where
  value i x := a x • F.value i x
  grad i k x := a x • F.grad i k x + fderiv ℝ a x (axis (d := d) k) • F.value i x

lemma smooth_product {v : Space d} {f g : Space d → Spinor}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hw : WeakPartial v f g)
    {a : Space d → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    MemLp (fun x => a x • f x) 2 volume ∧
    MemLp (fun x => a x • g x + (fderiv ℝ a x v) • f x) 2 volume ∧
    WeakPartial v (fun x => a x • f x) (fun x => a x • g x + (fderiv ℝ a x v) • f x) := by
  have hd := (ha.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have m : MemLp a ∞ volume := ha.continuous.memLp_of_hasCompactSupport hc
  have md : MemLp (fun x => fderiv ℝ a x v) ∞ volume :=
    hd.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have h1 : MemLp (fun x => a x • f x) 2 volume := m.smul hf
  have h2 : MemLp (fun x => a x • g x) 2 volume := m.smul hg
  have h3 : MemLp (fun x => fderiv ℝ a x v • f x) 2 volume := md.smul hf
  refine ⟨h1,h2.add h3,h1.locallyIntegrable (by norm_num),
    (h2.add h3).locallyIntegrable (by norm_num), ?_⟩
  intro φ hs ht
  have h := hw.2.2 (fun x => φ x * a x) (hs.mul ha) ht.mul_right
  have ht' := (hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have ha1 := (h2.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    hs.continuous ht
  have ha2 := (h3.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    hs.continuous ht
  have ha3 := (h1.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    ht' (ht.fderiv_apply ℝ v)
  have hdv (x : Space d) : fderiv ℝ (fun y => φ y * a y) x v • f x =
      φ x • (fderiv ℝ a x v • f x) + fderiv ℝ φ x v • (a x • f x) := by
    rw [fderiv_fun_mul (hs.differentiable (by simp) x) (ha.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, add_smul, mul_smul]
    rw [smul_comm (a x)]
  simp_rw [hdv, mul_smul] at h
  rw [integral_add ha2 ha3] at h
  simp_rw [smul_add]
  rw [integral_add ha1 ha2, h]
  abel

lemma trim_h1 {a : Space d → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hf : SobolevTuple (whole d) F) : SobolevTuple (whole d) (trim a F) := by
  intro i
  have h (k) := smooth_product (show MemLp (F.value i) 2 volume from (hf i).1)
    (show MemLp (F.grad i k) 2 volume from ((hf i).2 k).1)
    (show WeakPartial (axis (d := d) k) (F.value i) (F.grad i k) from ((hf i).2 k).2) ha hc
  exact ⟨(h ⟨0,by cases d <;> decide⟩).1,fun k => (h k).2⟩

lemma trim_rank (a : Space d → ℝ) (hf : RankOne (whole d) F) :
    RankOne (whole d) (trim a F) := by
  filter_upwards [hf] with x hx
  obtain ⟨w,hw⟩ := hx
  refine ⟨w,fun i => ?_⟩
  obtain ⟨z,hz⟩ := hw i
  refine ⟨↑(a x) * z, ?_⟩
  change a x • F.value i x = _
  rw [hz, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  rfl

lemma trim_phase (a : Space d → ℝ) : phase (trim a F) ⊆ phase F ∩ Function.support a := by
  intro x hx
  constructor
  · by_contra h
    simp [trim, phase, density, zero_off_phase F h] at hx
  · intro h
    simp [trim, phase, density, show a x = 0 from h] at hx

end Cutoff

end HubbardRegion
