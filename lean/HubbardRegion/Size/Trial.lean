-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Result
public import HubbardRegion.ScaleExamples

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

open HubbardRegion.Trial

def term (n : Space d → Direction) (F : Field d (Space d) j) (i : Fin j) (x : Space d) :=
  ∑ a, (‖parallel n F i a x‖^2 + alpha d * ‖normalPart n F i a x‖^2)

lemma orbital_full (hs : SmoothTexture (whole d) O n F) (i : Fin j) :
    orbitalEnergy (whole d) O n F i = ∫ x, term n F i x := by
  have h : Texture (whole d) O n F := ⟨hs,continuous_id,Function.surjective_id⟩
  refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
  intro x hx
  have he : x ∉ pack F := fun h' => hx (h.subset h')
  simp [term,normalPart,parallel,h.outside he,zero_proj]

lemma restrict_trial (hs : SmoothTexture (whole d) O n F) (hj : 1 ≤ j) :
    cost (whole d) j ≤ trialCost (whole d) O n F := by
  have h : Texture (whole d) O n F := ⟨hs,continuous_id,Function.surjective_id⟩
  obtain ⟨R,hR⟩ := h.compact.isBounded.subset_ball (0 : Space d)
  let B := O ∩ Metric.ball 0 R
  have hu : B ⊆ O := Set.inter_subset_left
  have hv := measure_mono (μ := (whole d).vol) hu
  have hh : SmoothTexture (whole d) B n F := by
    refine ⟨hs.1.inter Metric.isOpen_ball,ne_top_of_le_ne_top hs.2.1 hv,
      hs.2.2.1.mono (Set.preimage_mono hu),fun x hx => hs.2.2.2.1 x (hu hx),
      hs.2.2.2.2.1,fun i => ?_⟩
    obtain ⟨hf,hc,ho,hg,hp⟩ := hs.2.2.2.2.2 i
    exact ⟨hf,hc,fun x hx => ⟨ho hx,hR (Set.mem_iUnion.mpr ⟨i,hx⟩)⟩,hg,fun _ hx => hp _ (hu hx)⟩
  obtain ⟨t,ht⟩ := expanding_family d
  have hl := ((theorem_1_1 d j hj).1.2 t ht).2
  have hb : Bornology.IsBounded B := Metric.isBounded_ball.subset Set.inter_subset_right
  have he := (proposition_4_2 d j hj).1 B n F hb hh t ht
  have ha : cost (whole d) j ≤ trialCost (whole d) B n F := by
    by_contra! hc
    obtain ⟨a,ha,hc'⟩ := exists_between hc
    obtain ⟨m,h1,h2⟩ := ((he a ha).and (hl.eventually_const_lt hc')).exists
    exact h1.not_ge h2.le
  refine ha.trans ?_
  simp only [trialCost,orbital_full hh,orbital_full hs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hs.2.1 hv)
    (exchangeDensity_pos d).le)

def take (F : Field d (Space d) j) {m : ℕ} (u : Fin m ↪ Fin j) :
    Field d (Space d) m where
  value i := F.value (u i)
  grad i := F.grad (u i)

lemma take_smooth (hs : SmoothTexture (whole d) O n F) {m : ℕ} (u : Fin m ↪ Fin j) :
    SmoothTexture (whole d) O n (take F u) := by
  refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,?_,fun i => hs.2.2.2.2.2 (u i)⟩
  ext i k
  change gram (whole d) F (u i) (u k) = _
  rw [hs.2.2.2.2.1,Matrix.one_apply,Matrix.one_apply]
  exact if_congr u.injective.eq_iff rfl rfl

lemma partial_trial (hs : SmoothTexture (whole d) O n F) (S : Finset (Fin j)) :
    cost (whole d) S.card ≤ (∑ i ∈ S, orbitalEnergy (whole d) O n F i) +
      exchangeDensity d.toNat * (volume O).toReal := by
  by_cases hS : S.Nonempty
  · let u := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype fun x => x ∈ S)
    refine (restrict_trial (take_smooth hs u) (Finset.card_pos.mpr hS)).trans_eq ?_
    unfold trialCost
    congr 1
    exact (Equiv.sum_comp S.equivFin.symm
      (fun i : S => orbitalEnergy (whole d) O n F i.val)).trans (Finset.sum_coe_sort _ _)
  rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty,cost_zero,Finset.sum_empty,zero_add]
  exact mul_nonneg (exchangeDensity_pos d).le ENNReal.toReal_nonneg

end Size

end HubbardRegion
