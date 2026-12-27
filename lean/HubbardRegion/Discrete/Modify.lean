-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Sequence

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {d : Dim} {j : ℕ} {X : Type} [AddCommGroup X] [MeasurableSpace X]
  {D : Geometry d X} {B : Set X} {p v q b : ℝ}

omit [AddCommGroup X] in
lemma h1_ae (hd : TestPass D) {f g : X → Spinor} {df : Fin d.toNat → X → Spinor}
    (hf : H1 D f df) (he : f =ᵐ[D.vol] g) : H1 D g df := by
  have hg := hf.1.ae_eq he
  have hw : WeakL2 D.vol (fun _ => f) g := by
    intro z hz
    have hi : (∫ x, ⟪z x,f x⟫_ℂ ∂D.vol) = ∫ x, ⟪z x,g x⟫_ℂ ∂D.vol :=
      integral_congr_ae (he.mono fun _ hx => by simp only [hx])
    rw [← hi]
    exact tendsto_const_nhds
  refine ⟨hg,fun a => ⟨(hf.2 a).1,hd.1 _ hg,(hf.2 a).2.2.1,?_⟩⟩
  intro φ hφ hc
  let q := fun x => fderiv ℝ φ x (axis (d := d) a)
  have hq : Continuous q := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have ht := hd.vector (const_tests hq (hc.fderiv_apply ℝ _)) (fun _ => hf.1) hg hw
    (C := lpNorm f 2 D.vol) (fun _ => le_rfl)
  have he' : (∫ x, q x • f (D.cover x)) = ∫ x, q x • g (D.cover x) :=
    tendsto_nhds_unique tendsto_const_nhds ht
  exact ((hf.2 a).2.2.2 φ hφ hc).trans (congrArg Neg.neg he')

variable {G : Field d X j} {S : ℕ → Field d X j}

omit [AddCommGroup X] in
lemma cut_values (hd : TestPass D) (hg : SobolevTuple D G) (hs : weakSequence D.vol S G)
    {A : Set X} (ha : NullMeasurableSet A D.vol)
    (hz : ∀ i, ∀ᵐ x ∂D.vol.restrict Aᶜ, G.value i x = 0) :
    ∃ F, SobolevTuple D F ∧ weakSequence D.vol S F ∧ phase F ⊆ A := by
  let F : Field d X j := ⟨fun i => A.indicator (G.value i),G.grad⟩
  have he (i) : G.value i =ᵐ[D.vol] F.value i := by
    filter_upwards [(ae_restrict_iff'₀ ha.compl).mp (hz i)] with x hx
    by_cases h : x ∈ A
    · exact (Set.indicator_of_mem h _).symm
    exact (hx h).trans (Set.indicator_of_notMem h _).symm
  refine ⟨F,fun i => h1_ae hd (hg i) (he i),fun i => ⟨?_,(hs i).2⟩,?_⟩
  · refine (hs i).1.congr fun n => ?_
    exact eLpNorm_congr_ae ((EventuallyEq.rfl (f := (S n).value i)).sub (he i))
  intro x hx
  by_contra h
  simp [F,phase,density,h] at hx

omit [AddCommGroup X] in
lemma zero_of_outside (hf : ∀ n, Square D.vol (S n)) (hg : SobolevTuple D G)
    (hs : weakSequence D.vol S G) {A : Set X}
    (ho : Tendsto (fun n => outside D A (S n).value) atTop (𝓝 0)) (i : Fin j) :
    ∀ᵐ x ∂D.vol.restrict A, G.value i x = 0 := by
  have ht : StrongL2 (D.vol.restrict A) (fun n => (S n).value i) (G.value i) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs i).1 (fun _ => zero_le)
      (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hh := Touch.strong_sq ht (fun n => ((hf n).val i).restrict A) ((hg i).1.restrict A)
  have he := le_of_tendsto_of_tendsto hh ho (Eventually.of_forall fun n =>
    Finset.single_le_sum (f := fun r => ∫ x in A, ‖(S n).value r x‖^2 ∂D.vol)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i))
  have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun _ => sq_nonneg _))
    (((hg i).1.restrict A).integrable_norm_pow (p := 2) (by decide))).mp
      (le_antisymm he (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [hz] with x hx
  simpa using hx


omit [AddCommGroup X] in
lemma gram_equal {G : Field d X j} {S : ℕ → Field d X j}
    (hf : ∀ n, Square D.vol (S n)) (hg : SobolevTuple D G)
    (hs : weakSequence D.vol S G) (he : ∀ n, gram D (S n) = 1) : gram D G = 1 := by
  have ht (i : Fin j) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n => (S n).value i) (fun n => (hf n).val i) _ (hg i).1).mpr (hs i).1
  ext i k
  have hl : Tendsto (fun n => gram D (S n) i k) atTop (𝓝 (gram D G i k)) := by
    simpa only [Direct.gram_pair,gram,Matrix.of_apply] using (ht i).inner (𝕜 := ℂ) (ht k)
  simp_rw [he] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

end Discrete
end HubbardRegion
