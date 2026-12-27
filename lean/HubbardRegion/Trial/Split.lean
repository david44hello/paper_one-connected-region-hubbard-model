-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardDoping.Main.Trial
public import HubbardCoexistence.Phys.BallTrial.Region

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} {J : ℝ}

lemma can_fill (hj : j ≤ Fintype.card V) :
    ∃ η : TJConf V, (holes η).card = j := by
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) hj
  refine ⟨fun x => if x ∈ t then none else some 0, ?_⟩
  rw [← ht]
  congr 1
  ext x
  simp [holes]

lemma exchange_favorable (G : SimpleGraph V) [DecidableRel G.Adj] (hJ : 0 ≤ J)
    (hj : j ≤ Fintype.card V) : eTJ G J j ≤ eTJ G 0 j := by
  unfold eTJ
  refine le_bot (can_fill hj) fun ψ hψ h1 => bot_le_of_trial hψ (by rw [h1]; exact one_pos) ?_
  have he : 0 ≤ qf (exchangeMat G) ψ := by
    rw [Crossover.qf_exchangeMat]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => ?_)
    split
    · exact Crossover.sngl_nonneg _ _ _
    exact le_rfl
  unfold tjMat
  rw [h1,mul_one,qf_sub_mat,qf_mul_mat,qf_sub_mat,qf_mul_mat,zero_mul,sub_zero]
  exact sub_le_self _ (mul_nonneg hJ he)

lemma only_inside (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → Prop) [DecidablePred p] (ψ : TJConf V → ℂ)
    (hψ : ∀ η, ψ η ≠ 0 → ∀ x ∈ holes η, p x) :
    qf (tjMat (stdSign V) (cutGraph G p) 0) ψ =
      qf (tjMat (stdSign V) G 0) ψ := by
  unfold qf
  refine Finset.sum_congr rfl fun η' _ => Finset.sum_congr rfl fun η _ => ?_
  by_cases hη : ψ η = 0
  · simp [hη]
  by_cases hη' : ψ η' = 0
  · simp [hη']
  simp only [tjMat,zero_mul,sub_zero,tjHopMat]
  congr 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  have hx := hψ η hη x (by simp [holes,h.2.1])
  have hy := hψ η' hη' y (by simp [h.2.2.2,holes,swapAt,h.2.1])
  exact iff_of_true hx hy

lemma insert_trial (G : SimpleGraph V) [DecidableRel G.Adj] (hJ : 0 ≤ J)
    (p : V → Prop) [DecidablePred p] (ψ : TJConf V → ℂ)
    (hψ : ∀ η, ψ η ≠ 0 → (holes η).card = j ∧ ∀ x ∈ holes η, p x)
    (hn : nsq ψ = 1) :
    eTJ G J j ≤ qf (tjMat (stdSign V) G 0) ψ + eTJ (subGraph G fun x => ¬p x) J 0 := by
  have hne : ∃ η, (holes η).card = j ∧ ∀ x ∈ holes η, p x := by
    by_contra h
    have hz : ∀ η, ψ η = 0 := fun η => Classical.byContradiction fun he => h ⟨η,hψ η he⟩
    simp [nsq,hz] at hn
  have hj : j ≤ Fintype.card {x // p x} := by
    obtain ⟨η,hη,hp⟩ := hne
    rw [← hη]
    exact Fintype.card_le_of_injective (fun x : ↥(holes η) => (⟨x.val,hp x.val x.property⟩ : {x // p x}))
      (fun _ _ he => Subtype.ext (congrArg (fun z : {x // p x} => z.val) he)) |>.trans' (Fintype.card_coe _).ge
  have htop := tj_split_upper G p J hJ j 0 hj (Nat.zero_le _)
  rw [Nat.add_zero] at htop
  refine htop.trans (add_le_add ((exchange_favorable _ hJ hj).trans ?_) le_rfl)
  have h0 := eTJ_zero_ge_exMax (subGraph G fun x => ¬p x) (le_refl (0:ℝ))
  rw [zero_mul,neg_zero] at h0
  have hlow := tj_split_lower G p 0 j p (fun _ h => h) hne
  refine (le_add_of_nonneg_right h0).trans (hlow.trans ?_)
  refine bot_le_of_trial (ψ := ψ) (fun η h => Classical.byContradiction fun hx => h (hψ η hx))
    (by rw [hn]; exact one_pos) ?_
  rw [hn,mul_one,only_inside _ _ _ (fun η h => (hψ η h).2)]

end Trial

end HubbardRegion
