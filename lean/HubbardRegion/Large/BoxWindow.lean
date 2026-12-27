-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.Window

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large
open HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec5
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {W R M E ε : ℝ}

variable {n : ℕ} {Q : Box d.toNat}
abbrev State (Q : Box n) := Module.End ℂ (Fock (↥Q.sites × Fin 2))
def ValidState (Q : Box n) (j : ℕ) (σ : State Q) :=
  j ≤ Q.sites.card ∧ σ.IsPositive ∧ LinearMap.trace ℂ _ σ = 1 ∧
    LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
      electronSector (↥Q.sites × Fin 2) (Q.sites.card - j)

def NearBox (Q : Box n) (R W : ℝ) (X : Finset ↥Q.sites) :=
  ∀ x ∈ X, ∀ y ∈ X, y ∈ boxWindowBox Q R W x

open Classical in
def boxBad (Q : Box n) (R W : ℝ) (σ : State Q) :=
  ∑ S, basisProb σ S * if NearBox Q R W (emptySites S) then (0:ℝ) else 1

variable {σ : State Q}

lemma result_count (h : ValidState Q j σ) {S} (hp : basisProb σ S ≠ 0) :
    (emptySites S).card = j := by
  have hr : LinearMap.range σ ≤ projectedSpace ↥Q.sites ⊓
      electronSector (↥Q.sites × Fin 2) (Fintype.card ↥Q.sites - j) := by
    rw [Fintype.card_coe]
    exact h.2.2.2
  have hs : NoDouble S ∧ S.card = Fintype.card ↥Q.sites - j := by
    by_contra! hbad
    exact hp (basisProb_eq_zero_of_not_mem_range hr
      (by by_cases hnd : NoDouble S
          · exact Or.inr (hbad hnd)
          · exact Or.inl hnd))
  have hc := card_emptySites_of_noDouble hs.1
  rw [Fintype.card_coe] at hc hs
  have := h.1
  have := hs.2
  omega

lemma full_window {S : Finset (↥Q.sites × Fin 2)} (hS : (emptySites S).card = j)
    (h : NearBox Q R W (emptySites S)) (hR : 0 < R) {x} (hx : x ∈ emptySites S) :
    allOthers j (boxOtherWindowHoleConfig Q R W hR x S) = 1 := by
  let B := boxWindowBox Q R W x
  have he : (B.filter fun y => y ≠ x ∧ (y,(0:Fin 2)) ∉ S ∧ (y,(1:Fin 2)) ∉ S) =
      (emptySites S).erase x := by
    ext y
    rw [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun hy => ⟨hy.2.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy.2.2⟩⟩,
      fun hy => ⟨h _ hx _ hy.2,hy.1,(Finset.mem_filter.mp hy.2).2⟩⟩
  refine ite_eq_left ?_
  change (B.filter fun y => y ≠ x ∧ (y,(0:Fin 2)) ∉ S ∧ (y,(1:Fin 2)) ∉ S).card + 1 = j
  rw [he,Finset.card_erase_add_one hx,hS]

lemma box_lo (h : ValidState Q j σ) (hR : 0 < R) :
    0 ≤ boxTypicalHoleAvg Q R W hR j (allOthers j) σ := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => mul_nonneg
    (basisProb_nonneg h.2.1 _) (Finset.sum_nonneg fun _ _ => ?_))
  unfold allOthers
  split <;> norm_num

lemma boundary_lo (h : ValidState Q j σ) :
    0 ≤ boxBoundaryHoleFrac Q R W j σ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => mul_nonneg
    (basisProb_nonneg h.2.1 _) (Nat.cast_nonneg _))

lemma box_window (h : ValidState Q j σ) (hj : 1 ≤ j) (hR : 0 < R) :
    1 - boxBad Q R W σ ≤ boxBoundaryHoleFrac Q R W j σ +
      boxTypicalHoleAvg Q R W hR j (allOthers j) σ := by
  classical
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [boxBoundaryHoleFrac,boxTypicalHoleAvg,← mul_add,le_inv_mul_iff₀ hj',
    sub_eq_add_neg,boxBad]
  conv_lhs => arg 2; arg 1; rw [← sum_basisProb_eq_one h.2.2.1]
  rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  by_cases hz : basisProb σ S = 0
  · simp [hz]
  have hS := result_count h hz
  rw [← mul_add (basisProb σ S) _ _]
  split
  · rename_i hn
    let P := boxIsInteriorSite Q ⌈W*R⌉₊
    have he : (∑ x ∈ (emptySites S).filter P, allOthers j (boxOtherWindowHoleConfig Q R W hR x S)) =
        (((emptySites S).filter P).card:ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))
        (fun x hx => full_window hS hn hR (Finset.mem_filter.mp hx).1)]
      simp
    rw [he,mul_zero,neg_zero,add_zero,mul_comm]
    have hcard := Finset.card_filter_add_card_filter_not (s := emptySites S) P
    rw [hS] at hcard
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_eq
      (hcard.symm.trans (Nat.add_comm _ _)))) (basisProb_nonneg h.2.1 _)
  rw [mul_one,add_neg_cancel,mul_zero]
  refine mul_nonneg (basisProb_nonneg h.2.1 _) (add_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun x _ => ?_))
  unfold allOthers
  split <;> norm_num

end Large

end HubbardRegion
