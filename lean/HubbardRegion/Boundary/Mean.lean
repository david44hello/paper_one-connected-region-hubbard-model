-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Calculus

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boundary
open Contact
variable {d : Dim} {ν x : Space d} {κ m b C R r A L : ℝ} {f g v : Space d → ℝ}

variable {U : Set (Space d)} {M : ℝ} {dv : Space d → Space d}

def WeakLower (U : Set (Space d)) (v : Space d → ℝ) (dv : Space d → Space d)
    (C : ℝ) : Prop :=
  scalarInterior U v dv ∧
  ∀ φ, InteriorTest U φ → (∀ x, 0 ≤ φ x) →
    (∫ x in U, ⟪dv x, gradient φ x⟫_ℝ) ≤ C * ∫ x in U, φ x

/-- Usual local properties of the upper representative with Laplacian
bounded below. Only comparison with smooth functions and the interior
mean inequality for a nonnegative difference will be needed. -/
structure Upper (U : Set (Space d)) (v : Space d → ℝ) (C M K : ℝ) : Prop where
  usc : UpperSemicontinuousOn v U
  bound : ∀ x ∈ U, v x ∈ Set.Icc 0 M
  zero : ∀ V ⊆ U, IsOpen V → (∀ᵐ x ∂volume.restrict V, v x = 0) → ∀ x ∈ V, v x = 0
  maximum : ∀ q : Space d → ℝ, ContDiff ℝ ∞ q → ∀ x ∈ U,
    IsLocalMax (v - q) x → -C ≤ lap q x
  mean : ∀ q : Space d → ℝ, ContDiff ℝ ∞ q → ∀ (z : Space d) (r : ℝ), 0 < r →
    Metric.closedBall z r ⊆ U →
    (∀ x ∈ Metric.closedBall z r, v x ≤ q x ∧ lap q x ≤ -C) →
    (∫ x in Metric.ball z r, q x - v x) ≤ K*r^d.toNat * (q z - v z)

def WeakSubmean (d : Dim) : Prop :=
  ∀ (U : Set (Space d)), IsOpen U → ∀ (v : Space d → ℝ) (dv : Space d → Space d)
    (C M : ℝ), 0 < C → WeakLower U v dv C →
    (∀ᵐ x ∂volume.restrict U, v x ∈ Set.Icc 0 M) →
    ∃ (w : Space d → ℝ) (K : ℝ), v =ᵐ[volume.restrict U] w ∧ 0 < K ∧ Upper U w C M K

variable {K : ℝ}

lemma Upper.compare {S : Set (Space d)} (h : Upper U v C M K)
    (hs : IsCompact S) (hu : S ⊆ U) (hq : ContDiff ℝ ∞ f)
    (hi : ∀ x ∈ S, f x < v x → lap f x < -C ∧
      ∀ᶠ y in 𝓝 x, y ∈ S ∨ v y - f y ≤ v x - f x) :
    ∀ x ∈ S, v x ≤ f x := by
  intro z hz
  have hc : UpperSemicontinuousOn (v - f) S := by
    rw [sub_eq_add_neg]
    exact (h.usc.mono hu).add hq.continuous.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ⟨z,hz⟩ hs
  by_contra! hbad
  have hp : f x < v x := sub_pos.mp ((sub_pos.mpr hbad).trans_le (hm hz))
  obtain ⟨hl,he⟩ := hi x hx hp
  apply hl.not_ge
  apply h.maximum f hq x (hu hx)
  filter_upwards [he] with y hy
  exact hy.elim (fun h => hm h) id

end Boundary

end HubbardRegion
