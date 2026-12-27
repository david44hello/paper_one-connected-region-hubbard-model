-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Normalize
public import HubbardRegion.Trial.Hop

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} {J : ℝ}

structure Rotation (V : Type) where
  base : V → Spinor
  turn : V → V → Spinor
  unit : ∀ x, ‖base x‖ = 1
  perp : ∀ x z, ⟪base z,turn x z⟫_ℂ = 0

namespace Rotation
variable (U : Rotation V)

def correction (X : Finset V) (z : V) := ∑ x ∈ X, U.turn x z

def spin (X : Finset V) (z : V) := normalize (U.base z + U.correction X z)

lemma tangent (X : Finset V) (z : V) : ⟪U.base z,U.correction X z⟫_ℂ = 0 := by
  simp [correction,inner_sum,U.perp]

lemma spin_unit (X : Finset V) (z : V) : ‖U.spin X z‖ = 1 :=
  normed (tilt_lb (U.unit z) (U.tangent X z))

lemma inserted {x : V} {Y : Finset V} (hx : x ∉ Y) (z : V) :
    U.correction (insert x Y) z = U.turn x z + U.correction Y z :=
  Finset.sum_insert hx

lemma turn_diff {x y : V} {Y : Finset V} (hx : x ∉ Y) (hy : y ∉ Y) (z : V) :
    ‖U.spin (insert y Y) z - U.spin (insert x Y) z‖ ≤ ‖U.turn y z - U.turn x z‖ := by
  unfold spin
  refine (norm_distance (U.unit _) (U.tangent _ _) (U.tangent _ _)).trans_eq ?_
  rw [U.inserted hx,U.inserted hy,add_sub_add_right_eq_sub]

lemma delta_spin {x y : V} {Y : Finset V} (hx : x ∉ Y) (hy : y ∉ Y) :
    diffSpin U.spin Y x y ≤ ∑ z ∈ common x y, ‖U.turn y z - U.turn x z‖^2 := by
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨hzy,hz'⟩ := Finset.mem_erase.mp hz
  have hzx := (Finset.mem_erase.mp hz').1
  by_cases h : z ∈ Y
  · simp only [assigned,Finset.mem_insert,h,or_true,ite_true,sub_self,norm_zero,
      zero_pow two_ne_zero]
    exact sq_nonneg _
  simp only [assigned,Finset.mem_insert,h,hzx,hzy,or_false,ite_false]
  have he (u v : Spinor) : conjugate u - conjugate v = conjugate (u-v) := by
    ext i
    simp [conjugate]
  rw [he,norm_conj]
  exact pow_le_pow_left₀ (norm_nonneg _) (U.turn_diff hx hy z) _

end Rotation
end Trial

end HubbardRegion
