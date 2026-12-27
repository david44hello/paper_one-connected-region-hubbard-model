-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Slopes

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Pieces.Turn Resistor Discrete
variable {d : Dim} {s : Sample} {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]

namespace Profile
variable (p : Profile d) (e : Lattice d →+ V) (u : Directions d V) {M δ : ℝ}

def gradientPenalty (M δ : ℝ) := (1+δ⁻¹)*(2*p.costBound M)^2

lemma tail_estimate (h : ℝ) (φ : V → ℂ) (hc : p.Clean e)
    (hd : 0 < δ) (hu : ∀ a z, ‖u.slope a z‖ ≤ M) :
    (∑ c, ∑ x, ‖φ x‖^2 * (p.rotation e h u).tail x (x+e (ez c))) ≤
    h^2 * ((1+δ) * (p.S * ∑ x, ∑ a, ‖normal u φ a x‖^2) +
      (d.toNat:ℝ)* (p.gradientPenalty M δ * p.oscillation e (scaled u φ))) := by
  have he : (∑ _ : Fin d.toNat, ∑ x, ∑ w ∈ p.frame,
      ‖scaled u φ (x+e w) - scaled u φ x‖^2) =
      (d.toNat:ℝ) * p.oscillation e (scaled u φ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,Finset.sum_comm]
    rfl
  rw [← p.profile_sum e u φ,mul_left_comm (d.toNat:ℝ),← he]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun x _ => ?_
  refine (mul_le_mul_of_nonneg_left (p.tail_total e h u hc x c) (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => by
    simpa only [mul_add,gradientPenalty,mul_assoc] using mul_le_mul_of_nonneg_left
      (p.lifted_estimate u φ hd hu c w x (x+e w)) (sq_nonneg h)


lemma leak_term {h : ℝ} (hh : 0 ≤ h) (φ : V → ℂ) (hc : p.Clean e)
    (hu : ∀ a z, ‖u.slope a z‖ ≤ M) (x : V) :
    (∑ z, ‖scaled u φ z - scaled u φ x‖^2 * ‖(p.rotation e h u).turn z x‖^2) ≤
    (h*p.costBound M)^2 * ∑ w ∈ p.frame, ‖scaled u φ (x-e w) - scaled u φ x‖^2 := by
  have hi : Set.InjOn (fun w => x - e w) (↑p.frame : Set (Lattice d)) :=
    fun _ hw _ hw' he => hc hw hw' (by change x - e _ = x - e _ at he; exact sub_right_inj.mp he)
  rw [← Finset.sum_subset (Finset.subset_univ (p.frame.image fun w => x-e w)) ?_,
    Finset.sum_image hi,Finset.mul_sum]
  · refine Finset.sum_le_sum fun w _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (p.bound e h u hh hu _ x) 2) (sq_nonneg _)
  intro z _ hz
  have ht : x-z ∉ p.core.image e := by
    intro hw
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hw
    exact hz (Finset.mem_image.mpr ⟨w,p.core_sub hw,by rw [he,sub_sub_cancel]⟩)
  simp [p.missing e h u ht]

lemma leak_estimate {h : ℝ} (hh : 0 ≤ h) (j : ℕ) (r : ℝ) (φ : V → ℂ) (hc : p.Clean e)
    (hu : ∀ a z, ‖u.slope a z‖ ≤ M) :
    (∑ x, (p.rotation e h u).singleLeak j r φ x) ≤
    (∑ x, ‖φ x‖^2)*r^4 + j * ((h*p.costBound M)^2 * p.oscillation e (scaled u φ)) := by
  have he : (∑ x, ∑ w ∈ p.frame, ‖scaled u φ (x-e w) - scaled u φ x‖^2) =
      p.oscillation e (scaled u φ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (e w))
      (fun x => ‖scaled u φ (x-e w) - scaled u φ x‖^2)]
    simp [norm_sub_rev]
  simp only [Rotation.singleLeak,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  rw [← he, Finset.mul_sum (s := Finset.univ) (a := (h*p.costBound M)^2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => p.leak_term e u hh φ hc hu x) (Nat.cast_nonneg _))

end Profile
end Trial

end HubbardRegion
