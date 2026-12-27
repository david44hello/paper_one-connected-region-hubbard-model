-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Rotation

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} {J : ℝ}

namespace Rotation
variable (U : Rotation V) {r : ℝ} {m : ℕ}

open Classical in
def small (U : Rotation V) (j m : ℕ) (r : ℝ) : Prop :=
  r ∈ Set.Icc (0:ℝ) 1 ∧ (∀ X : Finset V, X.card ≤ j → ∀ z, ‖U.correction X z‖ ≤ r) ∧
    ∀ x, (Finset.univ.filter fun z => U.turn x z ≠ 0).card ≤ m

lemma delta_inner {x y : V} {Y : Finset V} (hx : x ∉ Y) (hy : y ∉ Y)
    (hY : Y.card + 1 = j) (hs : U.small j m r) :
    diffInner U.spin Y x y ≤ 8 * m * r^2 := by
  classical
  let A (x) := Finset.univ.filter fun z => U.turn x z ≠ 0
  let B := common x y ∩ (A x ∪ A y)
  let f := fun z => ‖1-⟪assigned U.spin (insert y Y) z, assigned U.spin (insert x Y) z⟫_ℂ‖
  have he : diffInner U.spin Y x y = ∑ z ∈ B, f z := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro z hz hn
    have h0 : U.turn x z = 0 ∧ U.turn y z = 0 := by
      simpa [A,B,hz] using hn
    have hyz : z ≠ y := (Finset.mem_erase.mp hz).1
    have hxz : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hh : assigned U.spin (insert y Y) z = assigned U.spin (insert x Y) z := by
      simp only [assigned,Finset.mem_insert,hxz,hyz,false_or,spin,U.inserted hx,
        U.inserted hy,h0.1,h0.2]
    unfold f
    rw [hh,inner_self_eq_norm_sq_to_K,assigned_unit U.spin_unit]
    simp
  have hb : B.card ≤ m+m :=
    (Finset.card_le_card Finset.inter_subset_right).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (hs.2.2 x) (hs.2.2 y)))
  rw [he]
  refine (Finset.sum_le_card_nsmul B f (4*r^2) ?_).trans ?_
  · intro z hz
    have hz' := (Finset.mem_inter.mp hz).1
    have hyz : z ≠ y := (Finset.mem_erase.mp hz').1
    have hxz : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz').2).1
    by_cases h : z ∈ Y
    · simp [f,assigned,h,inner_self_eq_norm_sq_to_K,up_norm]
      positivity
    simp only [f,assigned,Finset.mem_insert,hxz,hyz,h,or_false,ite_false,prod_conj]
    exact near_inner (U.unit _) (U.tangent _ _) (U.tangent _ _) hs.1.2
      (hs.2.1 _ (by rw [Finset.card_insert_of_notMem hx,hY]) _)
      (hs.2.1 _ (by rw [Finset.card_insert_of_notMem hy,hY]) _)
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hb) (by positivity : 0 ≤ 4*r^2)).trans_eq ?_
  push_cast
  ring
end Rotation
end Trial

end HubbardRegion
