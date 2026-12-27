-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Remote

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
variable (U : Rotation V) {r δ : ℝ} {m : ℕ}

def crowd (Y : Finset V) (x : V) :=
  ∑ z, (if z ∈ Y then 1 else 0 : ℝ) * ‖U.turn z x‖^2

lemma crowd_nonneg (Y : Finset V) (x : V) : 0 ≤ U.crowd Y x :=
  Finset.sum_nonneg fun z _ => mul_nonneg (by split <;> norm_num) (sq_nonneg _)

lemma crowd_bound (Y : Finset V) (x : V) :
    ‖U.correction Y x‖^2 ≤ Y.card * U.crowd Y x := by
  have he : U.crowd Y x = ∑ z ∈ Y, ‖U.turn z x‖^2 := by
    simp only [crowd,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    simp
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (by simpa using Finset.sum_mul_sq_le_sq_mul_sq Y (fun _ => (1:ℝ)) (fun z => ‖U.turn z x‖))

def first (y x : V) := U.base x + U.turn y x

lemma endpoint_error {y : V} {Y : Finset V} (hy : y ∉ Y)
    (hY : Y.card+1 = j) (hs : U.small j m r) (x : V) :
    ‖U.spin (insert y Y) x - U.first y x‖^2 ≤ 2*(r^4 + j*U.crowd Y x) := by
  have hm : ‖U.spin (insert y Y) x - (U.base x + U.correction (insert y Y) x)‖ ≤ r^2 :=
    (normalized_error (U.unit _) (U.tangent _ _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hs.2.1 _ (by rw [Finset.card_insert_of_notMem hy,hY]) _) _)
  have hc := U.crowd_bound Y x
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (by omega : Y.card ≤ j)) (U.crowd_nonneg Y x)
  have hu : ‖U.spin (insert y Y) x - U.first y x‖ ≤ r^2 + ‖U.correction Y x‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U.base x + U.correction (insert y Y) x) _).trans
      (add_le_add hm ?_)
    rw [U.inserted hy,first,← add_assoc,add_sub_cancel_left]
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  linarith only [hc,he,sq_nonneg (r^2 - ‖U.correction Y x‖)]

end Rotation
end Trial

end HubbardRegion
