-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.Modified

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large
open HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec5
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {W R M E ε : ℝ}

variable {Q : Box d.toNat} {σ : State Q}
open HubbardSurface.CellMeas

variable {τ γ g C δ : ℝ}

def energyAt (s : Sample) (Q : Box d.toNat) (n : ℕ) (σ : State Q) :=
  stateExpect (boxHamiltonian Q (exchangeJ s.U) n) σ +
    exchangeDensity d.toNat * exchangeJ s.U * Q.sites.card

theorem open_charge (hj : 1 ≤ j) (hM : 1 ≤ M) (hW : 0 < W) (hτ : 0 < τ)
    (hε : 0 < ε) (hc : Controls d j W τ (ε/2)) (hγ : 0 < γ) :
    ∃ A : ℝ, ∀ (s : Sample), A ≤ s.R d → ∀ Q, boxSides d Q M (s.R d) →
      ∀ σ : State Q, ValidState Q j σ →
        cost (whole d) j + τ * (boxBad Q (s.R d) W σ - ε) ≤
          s.R d ^ 2 * energyAt (d := d) s Q j σ + γ := by
  obtain ⟨C,hC,hins⟩ := insert d
  obtain ⟨A,hA⟩ := uniform_charge hj hM hW hτ hε hc
  refine ⟨max 2 (max A (C * (M+1) ^ (d.toNat-1) / γ)),fun s hr Q hQ σ hσ => ?_⟩
  obtain ⟨hr₂,hh⟩ := max_le_iff.mp hr
  obtain ⟨ha,hb⟩ := max_le_iff.mp hh
  obtain ⟨t,ht,hL,hqL⟩ := Boxes.torus_choice d s.positive hM hr₂
  have he : t.R d = s.R d := by rw [Sample.R,ht,Sample.R]
  rw [he] at hqL
  let q := ⌈M*s.R d⌉₊
  have hmr : 1 ≤ M*s.R d := one_le_mul_of_one_le_of_one_le hM (by linarith)
  have hq : 1 ≤ q := by exact_mod_cast (hmr.trans (Nat.le_ceil _) : (1:ℝ) ≤ q)
  have hqu : (q:ℝ) ≤ (M+1)*s.R d := by
    have hh : (q:ℝ) < M*s.R d+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  obtain ⟨ρ,hρ,hin,hlaw,hcost⟩ := hins t q j Q hq hQ hqL hj σ hσ
  have hh := hA t ρ Q (he.symm ▸ ha) hL (by rwa [he]) hin hρ
  rw [hlaw,scaledState,he,ht] at hh
  have hm := mul_le_mul_of_nonneg_left hcost (sq_nonneg (s.R d))
  rw [mul_add,ht] at hm
  exact hh.trans (hm.trans (add_le_add le_rfl (Boxes.boundary (s := s) (d := d) hC hγ hqu hb)))

lemma observation_lo (h : ValidState Q k σ) (hR : 0 < R) :
    0 ≤ boxTypicalHoleAvg Q R W hR k (allOthers j) σ := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => mul_nonneg
    (basisProb_nonneg h.2.1 _) (Finset.sum_nonneg fun _ _ => ?_))
  unfold allOthers
  split <;> norm_num

def localCost (s : Sample) (C : ℝ) (q : ℕ) (Q : Box d.toNat) (n : ℕ) (σ : State Q) :=
  energyAt (d := d) s Q n σ - C * exchangeJ s.U * (q:ℝ)^(d.toNat-1)

theorem all_counts (hj : 1 ≤ j) (hM : 1 ≤ M) (hW : 0 < W) (hτ : 0 < τ)
    (hε : 0 < ε) (hc : Controls d j W τ (ε/2)) (hγ : 0 < γ) (hC : 0 < C) :
    ∃ A : ℝ, ∀ s : Sample, A ≤ s.R d →
      ∀ Q, boxSides d Q M (s.R d) → ∀ n : ℕ, 1 ≤ n → n ≤ j →
      ∀ σ : State Q, ValidState Q n σ →
        cost (whole d) n + τ / j * n *
          (1 - boxTypicalHoleAvg Q (s.R d) W (s.R_pos d) n (allOthers j) σ -
            boxBoundaryHoleFrac Q (s.R d) W n σ - ε - (if (n:ℝ) < j then 1 else 0)) ≤
          s.R d ^ 2 * localCost (d := d) s C ⌈M*s.R d⌉₊ Q n σ + 2*γ := by
  obtain ⟨A,hA⟩ := open_charge hj hM hW hτ hε hc hγ
  obtain ⟨B,_,hB⟩ := Boxes.uniform hM hγ (corollary_5_3 d) j
  let D := C * (M+1) ^ (d.toNat-1) / γ
  refine ⟨max (max A B) (max 1 D),fun s hr Q hQ n hn hnj σ hσ => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hr
  obtain ⟨ha,hb⟩ := max_le_iff.mp h₁
  obtain ⟨hr₁,hd⟩ := max_le_iff.mp h₂
  have hqu : (⌈M*s.R d⌉₊:ℝ) ≤ (M+1)*s.R d := by
    have hmr := one_le_mul_of_one_le_of_one_le hM hr₁
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ M*s.R d)]
  have hbd := Boxes.boundary (s := s) (d := d) hC hγ hqu hd
  unfold localCost
  rw [mul_sub (s.R d ^ 2)]
  rcases hnj.eq_or_lt with rfl|hlt
  · have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [ite_eq_right (lt_irrefl _),sub_zero,div_mul_cancel₀ _ hnp.ne']
    have h := hA s ha Q hQ σ hσ
    have hw := mul_le_mul_of_nonneg_left (box_window (W := W) hσ hn (s.R_pos d)) hτ.le
    linarith only [h,hbd,hw]
  rw [ite_eq_left (by exact_mod_cast hlt : (n:ℝ) < j)]
  have hnon := observation_lo (W := W) (j := j) hσ (s.R_pos d)
  have hbo := boundary_lo (W := W) (R := s.R d) hσ
  have hl := hB s hb Q hQ n hn hnj hσ.1
  have hle : boxEnergy Q (exchangeJ s.U) n ≤ stateExpect
      (boxHamiltonian Q (exchangeJ s.U) n) σ :=
    ground_le_expect _ _ _ hσ.2.1 hσ.2.2.1 hσ.2.2.2
  have hneg : τ / j * n * (1 - boxTypicalHoleAvg Q (s.R d) W (s.R_pos d) n
      (allOthers j) σ - boxBoundaryHoleFrac Q (s.R d) W n σ - ε - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hnon,hbo,hε])
  unfold energyAt
  linarith only [hneg,hbd,hl,mul_le_mul_of_nonneg_left hle (sq_nonneg (s.R d))]

end Large

end HubbardRegion
