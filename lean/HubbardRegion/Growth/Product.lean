-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Growth.Compare

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Growth
open Ortho Variation Closure
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {x : X}

lemma local_mul {f : Space d → Spinor} {a : Space d → ℝ}
    (hf : LocallyIntegrable f volume) (ha : Continuous a) :
    LocallyIntegrable (fun x => a x • f x) volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  exact (hf.integrableOn_isCompact hK).bdd_smul C ha.aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono hC)

lemma weak_product {v : Space d} {f g : Space d → Spinor}
    (hw : WeakPartial v f g) {a : Space d → ℝ} (ha : ContDiff ℝ ∞ a) :
    WeakPartial v (fun x => a x • f x) (fun x => a x • g x + (fderiv ℝ a x v) • f x) := by
  have hd := (ha.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have h1 := local_mul hw.1 ha.continuous
  have h2 := local_mul hw.2.1 ha.continuous
  have h3 := local_mul hw.1 hd
  refine ⟨h1,h2.add h3,?_⟩
  intro φ hs ht
  have h := hw.2.2 (fun x => φ x * a x) (hs.mul ha) ht.mul_right
  have ht' := (hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have ha1 := h2.integrable_smul_left_of_hasCompactSupport
    hs.continuous ht
  have ha2 := h3.integrable_smul_left_of_hasCompactSupport
    hs.continuous ht
  have ha3 := h1.integrable_smul_left_of_hasCompactSupport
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


lemma smooth_weight {b : X → ℝ} {db : Fin d.toNat → X → ℝ}
    (hf : SobolevTuple D F) (hb : MemLp b ∞ D.vol) (hd : ∀ k, MemLp (db k) ∞ D.vol)
    (hs : ContDiff ℝ ∞ (b ∘ D.cover))
    (he : ∀ k x, db k (D.cover x) = fderiv ℝ (b ∘ D.cover) x (axis (d := d) k)) :
    SobolevTuple D (weighted F b db) := by
  intro i
  refine ⟨hb.smul (hf i).1,fun k => ⟨(hb.smul ((hf i).2 k).1).add
    ((hd k).smul (hf i).1), ?_⟩⟩
  simpa only [Function.comp_def, weighted, he] using weak_product ((hf i).2 k).2 hs

end Growth

end HubbardRegion
