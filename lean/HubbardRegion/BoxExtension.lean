-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardSurface.Sec4Boxes
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardRegion.BoxLimit

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

namespace Boxes

/-- Use one translate of the trial state construction from the open box.
The resulting torus state has no empty site outside the image of Q. -/
lemma insert_state (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Sample) (q j : ℕ) (Q : Box d.toNat),
      1 ≤ q → (∀ a, q ≤ Q.side a ∧ Q.side a ≤ 2*q) → 2*q < s.L →
      1 ≤ j → j ≤ Q.sites.card →
      ∀ η : ℝ, 0 < η → ∃ ρ : Operators d s,
        Projected d j s ρ ∧ InBox d s ρ Q ∧
        stateDopingY d s.L s.U j ρ ≤ boxEnergy Q (exchangeJ s.U) j +
          exchangeDensity d.toNat * exchangeJ s.U * Q.sites.card +
          C * exchangeJ s.U * (q : ℝ)^(d.toNat-1) + η := by
  obtain ⟨C, hc, hs⟩ := Sec4.lemma_4_1_state d
  refine ⟨C, hc, ?_⟩
  intro s q n Q hq hQ hqL hn hnQ η hη
  let U := s.U
  let W := projectedSpace ↥Q.sites ⊓
    electronSector (↥Q.sites × Fin 2) (Q.sites.card - n)
  have hne_W : ({r : ℝ | ∃ v : Fock (↥Q.sites × Fin 2),
      v ∈ W ∧ ‖v‖ = 1 ∧ r = (⟪v, boxHamiltonian Q (exchangeJ U) n v⟫_ℂ).re}).Nonempty := by
    have hle_univ : Q.sites.card - n ≤ (Finset.univ : Finset ↥Q.sites).card := by
      rw [Finset.card_univ, Fintype.card_coe]; omega
    obtain ⟨A_occ, -, hA_card⟩ := Finset.exists_subset_card_eq hle_univ
    let S₀ : Finset (↥Q.sites × Fin 2) := A_occ.image fun u => (u, (0 : Fin 2))
    have hS₀_nd : NoDouble S₀ := by
      rintro u ⟨_, h1⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
      cases (Prod.mk.inj heq).2
    have hS₀_card : S₀.card = Q.sites.card - n := by
      rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => (Prod.mk.inj h).1), hA_card]
    let v₀ : Fock (↥Q.sites × Fin 2) := EuclideanSpace.single S₀ (1 : ℂ)
    have hv₀_W : v₀ ∈ W := by
      refine ⟨fun S hnd => ?_, fun S hc => ?_⟩
      · by_cases h : S = S₀
        · subst h; exact absurd hS₀_nd hnd
        · simp [v₀, h]
      · by_cases h : S = S₀
        · subst h; exact absurd hS₀_card hc
        · simp [v₀, h]
    have hv₀_unit : ‖v₀‖ = 1 := by simp [v₀]
    exact ⟨_, v₀, hv₀_W, hv₀_unit, rfl⟩

  have hlt : boxEnergy Q (exchangeJ U) n < boxEnergy Q (exchangeJ U) n + η :=
    lt_add_of_pos_right _ hη
  obtain ⟨r, ⟨v, hv, hv₁, rfl⟩, hvlt⟩ := exists_lt_of_csInf_lt hne_W hlt
  obtain ⟨ρ, hN, hp, ht, hr, he, hpos, _⟩ :=
    hs q 1 n s.L U Q (fun _ => 0) (HubbardCoexistence.Phys.pureOp v) hq hQ
      le_rfl hn hnQ s.valid hqL s.positive
      (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))
      (CellMeas.pureOp_isPositive _) (CellMeas.pureOp_trace hv₁) (CellMeas.pureOp_range_le hv)
  rw [one_mul] at hN hr
  refine ⟨ρ, ⟨hN, hp, ht, hr⟩, ?_, ?_⟩
  · intro S hS
    have hm := hpos S hS.ne'
    simpa using! hm
  · rw [one_mul, Nat.cast_one, one_mul, CellMeas.stateExpect_pureOp] at he
    change _ < boxEnergy Q (exchangeJ U) n + η at hvlt
    dsimp only [U] at he hvlt
    linarith

/-- Corollary 5.3 from Proposition 5.2(a). The torus side is rounded up
to an even integer and the box corners are allowed to cross its seams. -/
theorem box_lower {d : Dim} {j : ℕ} (hj : 1 ≤ j) (hp : BoxStates d j) : BoxLower d j := by
  intro M hM c hc
  let ε := (cost (whole d) j - c) / 3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨C, hC, hstate⟩ := insert_state d
  obtain ⟨B, _, hb⟩ := uniform_state hj hM (show c + 2*ε < cost (whole d) j by unfold ε; linarith) hp
  let A := C * (M+1)^(d.toNat-1) / ε
  refine ⟨max 2 (max B A), by positivity, ?_⟩
  intro U hu hr Q hQ hN
  obtain ⟨hr₂, hrest⟩ := max_le_iff.mp hr
  obtain ⟨hB, hA⟩ := max_le_iff.mp hrest
  obtain ⟨s, rfl, htor, hL⟩ := torus_choice d hu hM hr₂
  let R := s.R d
  let q := ⌈M*R⌉₊
  have hR : 2 ≤ R := hr₂
  have hrpos : 0 < R := by linarith
  have hm : 0 < M := by linarith
  have hq₀ : 1 ≤ q := Nat.ceil_pos.mpr (by positivity)
  have hqu : (q : ℝ) ≤ (M+1)*R := by
    have hqc : (q : ℝ) < M*R + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hbd := boundary (d := d) (s := s) (q := q) (M := M) hC he hqu hA
  obtain ⟨ρ, hρ, hIn, hy⟩ := hstate s q j Q hq₀ hQ hL hj hN (ε / R^2) (by positivity)
  have htest := hb s hB htor ρ hρ Q hQ hIn
  have hy' := mul_le_mul_of_nonneg_left hy (sq_nonneg R)
  rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hrpos.ne')] at hy'
  unfold scaledState at htest
  dsimp only [R, Sample.R] at hbd htest hy' ⊢
  linarith

end Boxes

end HubbardRegion
