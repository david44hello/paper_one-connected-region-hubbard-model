-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Localization
public import HubbardRegion.Size.Result

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large
open HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec5
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {W R M E ε : ℝ}

def allOthers (j : ℕ) {n : ℕ} {ℓ : ℝ} (ξ : PointConfig n ℓ) : ℝ :=
  if ξ.1 + 1 = j then 1 else 0

theorem continuous_test (j n : ℕ) (ℓ : ℝ) : Continuous (allOthers j (n := n) (ℓ := ℓ)) := by
  apply continuous_sigma_iff.mpr
  intro i
  exact continuous_const (y := if i + 1 = j then (1:ℝ) else 0)

lemma test_le (j : ℕ) {n : ℕ} {ℓ : ℝ} (ξ : PointConfig n ℓ) : |allOthers j ξ| ≤ 1 := by
  unfold allOthers
  split <;> simp

lemma sees_all {Y : Type} [Fintype Y] [DecidableEq Y] {S : Finset (Y × Fin 2)}
    (hS : (emptySites S).card = j) {x : Y} (hx : x ∈ emptySites S) (B : Finset Y)
    (h : (B.filter fun y => y ≠ x ∧ (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S).card + 1 = j) :
    (emptySites S).erase x ⊆ B := by
  let A := B.filter fun y => y ≠ x ∧ (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S
  have hsub : A ⊆ (emptySites S).erase x := by
    intro y hy
    obtain ⟨_,hne,hh⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩
  have he : A = (emptySites S).erase x := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_erase_of_mem hx,hS]
    change A.card + 1 = j at h
    omega)
  rw [← he]
  exact Finset.filter_subset _ _

lemma coord_window {L : ℕ} [NeZero L] (z : ZMod L) (hW : 0 < W)
    (h : - (W/2) ≤ (windowCoord z:ℝ) ∧ (windowCoord z:ℝ) < W/2) :
    ((z + (⌊W⌋₊:ZMod L)).val:ℝ) ≤ 2*W := by
  let k := windowCoord z
  have hh : (k:ZMod L) = z := by
    unfold k windowCoord
    split <;> simp
  have hn : -(⌊W⌋₊:ℤ) ≤ k := by
    rw [neg_le]
    have hl : ((-k:ℤ):ℝ) ≤ W := by push_cast; unfold k; linarith [h.1]
    have ht : (-k).toNat ≤ ⌊W⌋₊ := by
      rw [Nat.le_floor_iff hW.le]
      by_cases hk : 0 ≤ -k
      · rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]
        exact hl
      simp [Int.toNat_eq_zero.mpr (not_le.mp hk).le,hW.le]
    omega
  have he : (((k+(⌊W⌋₊:ℤ)).toNat : ℕ):ZMod L) = z + ⌊W⌋₊ := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_add,hh,Int.cast_natCast]
  rw [← he,ZMod.val_natCast]
  refine (Nat.cast_le.mpr (Nat.mod_le _ _)).trans ?_
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  unfold k
  linarith [h.2,Nat.floor_le hW.le]


lemma test_cluster {S : Occupation d s} (hS : (emptySites S).card = j)
    (hW : 0 < W) {x : Sites d s} (hx : x ∈ emptySites S)
    (hh : (otherWindowHoleConfig d s.L (s.R d) W (s.R_pos d) x S).1 + 1 = j) :
    Clustered d s (2*W*s.R d) (emptySites S) := by
  have hw := mul_pos hW (s.R_pos d)
  have ht := sees_all hS hx (typicalWindowBox d s.L (s.R d) W x) hh
  refine ⟨fun a => x a - (⌊W*s.R d⌋₊:ZMod s.L),fun y hy a => ?_⟩
  have hc : -(W*s.R d/2) ≤ (windowCoord (y a-x a):ℝ) ∧
      (windowCoord (y a-x a):ℝ) < W*s.R d/2 := by
    by_cases he : y = x
    · subst y
      simp only [sub_self,windowCoord,ZMod.val_zero,mul_zero,if_pos (NeZero.pos _),
        Int.cast_zero,Nat.cast_zero]
      constructor <;> linarith
    exact (Finset.mem_filter.mp (ht (Finset.mem_erase.mpr ⟨he,hy⟩))).2 a
  rw [sub_sub_eq_add_sub,add_sub_right_comm,mul_assoc]
  exact coord_window _ hw hc

theorem window_le (hj : 1 ≤ j) (hρ : Projected d j s ρ) (hW : 0 < W) :
    (∫ ξ, allOthers j ξ ∂(typicalHoleProcessLaw d s.L (s.R d) W (s.R_pos d) j hj
      hρ.1 ρ hρ.2.1 hρ.2.2.1 hρ.2.2.2 : Measure (PointConfig d.toNat W))) ≤
      clusterProbability d s (2*W*s.R d) ρ := by
  classical
  rw [integral_typicalHoleProcessLaw _ _ _ _ _ _ _ _ (continuous_test _ _ _) (test_le _)]
  obtain ⟨hn,hp,htr,hsub⟩ := hρ
  have hcard : Fintype.card (Sites d s) = torusSites d s.L := by
    simp [Sites, Site, torusSites]
  have hs : LinearMap.range ρ ≤ projectedSpace (Sites d s) ⊓
      electronSector (Sites d s × Fin 2) (Fintype.card (Sites d s) - j) := by rwa [hcard]
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [inv_mul_le_iff₀ hj',clusterProbability,Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hz : basisProb ρ S = 0
  · simp [hz]
  have hv : NoDouble S ∧ S.card = Fintype.card (Sites d s) - j := by
    by_contra! hbad
    exact hz (basisProb_eq_zero_of_not_mem_range hs
      (by by_cases hnd : NoDouble S
          · exact Or.inr (hbad hnd)
          · exact Or.inl hnd))
  have he : (emptySites S).card = j := by
    have hc := card_emptySites_of_noDouble hv.1
    have hcast : Fintype.card (Sites d s) = Fintype.card (Site d.toNat s.L) := rfl
    have := hv.2
    omega
  split
  · rw [mul_comm (j:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (basisProb_nonneg hp _)
    refine le_trans (Finset.sum_le_sum (fun x _ => (le_abs_self _).trans
      (test_le j (otherWindowHoleConfig d s.L (s.R d) W (s.R_pos d) x S)))) ?_
    simp [he]
  rename_i hh
  rw [Finset.sum_eq_zero, mul_zero, mul_zero]
  intro x hx
  exact ite_eq_right fun ha => hh ⟨hv.1,test_cluster he hW hx ha⟩

end Large

end HubbardRegion
