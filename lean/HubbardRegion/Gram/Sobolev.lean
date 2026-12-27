-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regularity

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Ortho
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate ComplexOrder
variable {d : Dim} {j : ℕ} {X : Type}

lemma weak_smul {v : Space d} {f g : Space d → Spinor} (h : WeakPartial v f g) (z : ℂ) :
    WeakPartial v (fun x => z • f x) (fun x => z • g x) := by
  refine ⟨h.1.smul z, h.2.1.smul z, ?_⟩
  intro φ hφ hc
  simp_rw [smul_comm _ z, integral_smul, h.2.2 φ hφ hc, smul_neg]

lemma weak_add {v : Space d} {f g u w : Space d → Spinor}
    (hf : WeakPartial v f g) (hu : WeakPartial v u w) :
    WeakPartial v (fun x => f x + u x) (fun x => g x + w x) := by
  refine ⟨hf.1.add hu.1, hf.2.1.add hu.2.1, ?_⟩
  intro φ hφ hc
  have hd := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  simp_rw [smul_add]
  rw [integral_add
      (hf.2.1.integrable_smul_left_of_hasCompactSupport hφ.continuous hc)
      (hu.2.1.integrable_smul_left_of_hasCompactSupport hφ.continuous hc),
    integral_add
      (hf.1.integrable_smul_left_of_hasCompactSupport hd (hc.fderiv_apply ℝ v))
      (hu.1.integrable_smul_left_of_hasCompactSupport hd (hc.fderiv_apply ℝ v)),
    hf.2.2 φ hφ hc, hu.2.2 φ hφ hc, neg_add]

lemma weak_combination {v : Space d} (s : Finset (Fin j)) (z : Fin j → ℂ)
    (f g : Fin j → Space d → Spinor) (h : ∀ i, WeakPartial v (f i) (g i)) :
    WeakPartial v (fun x => ∑ i ∈ s, z i • f i x) (fun x => ∑ i ∈ s, z i • g i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨continuous_const.locallyIntegrable, continuous_const.locallyIntegrable, ?_⟩
    intros
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact weak_add (weak_smul (h i) _) ih

variable [MeasurableSpace X] {D : Geometry d X} {F : Field d X j}

lemma h1_mix (h : SobolevTuple D F) (z : Fin j → ℂ) :
    H1 D (fun x => ∑ i, z i • F.value i x) (fun a x => ∑ i, z i • F.grad i a x) := by
  refine ⟨memLp_finsetSum _ (f := fun i x => z i • F.value i x)
    (fun i _ => (h i).1.const_smul (z i)), ?_⟩
  intro a
  refine ⟨memLp_finsetSum _ (f := fun i x => z i • F.grad i a x)
    (fun i _ => ((h i).2 a).1.const_smul (z i)), ?_⟩
  exact weak_combination (v := axis (d := d) a) Finset.univ z (fun i => F.value i ∘ D.cover)
    (fun i => F.grad i a ∘ D.cover) (fun i => ((h i).2 a).2)

lemma gram_pos (h : SobolevTuple D F) : (gram D F).PosSemidef := by
  let f := fun i => (h i).1.toLp (F.value i)
  have hgram : gram D F = Matrix.gram ℂ f := by
    ext i k
    rw [Matrix.gram_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(h i).1.coeFn_toLp, (h k).1.coeFn_toLp] with x hi hk
    simp [f, hi, hk]
  rw [hgram]
  exact Matrix.posSemidef_gram _ _

end Ortho

end HubbardRegion
