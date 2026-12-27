-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Move
public import HubbardRegion.Touch.Strong
public import HubbardRegion.Contact.Lemma

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

abbrev ballVol (d : Dim) := (volume : Measure (Space d)).restrict (unitBall d)

instance finite_ballVol (d : Dim) : IsFiniteMeasure (ballVol d) :=
  ⟨by rw [ballVol,Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

def ray (ν : Space d) (u : Fin j → Spinor) : Field d (Space d) j where
  value i x := negativePart ν x • u i
  grad i a x := if ⟪x,ν⟫_ℝ < 0 then (-ν a) • u i else 0

def ridge (ν : Space d) (u w : Fin j → Spinor) := plus (ray ν u) (ray (-ν) w)

structure Aligned (χ : Spinor) (u w : Fin j → Spinor) (i : Fin j) : Prop where
  unit : ‖χ‖ = 1
  left : ∀ k, ∃ z : ℂ, u k = z • χ
  right : ∀ k, ∃ z : ℂ, w k = z • χ
  active : u i ≠ 0
  other : ∃ k, w k ≠ 0
  acute : 0 ≤ ⟪w i,u i⟫_ℝ

def vector (β : ℝ) (g : EuclideanSpace ℂ (Fin j)) (χ : Spinor) (i : Fin j) :=
  β • (g i • χ)

lemma profile_ray (ν : Space d) (β : ℝ) (g : EuclideanSpace ℂ (Fin j)) (χ : Spinor) :
    profile ν β g χ = ray ν (vector β g χ) := by
  unfold profile ray
  congr 1
  · funext i x
    rw [vector,smul_smul,mul_comm]
  · funext i a x
    rw [vector,smul_smul,neg_mul,neg_mul,mul_comm]

lemma real_map (L : Spinor →L[ℂ] Spinor) (t : ℝ) (x : Spinor) :
    L (t • x) = t • L x := map_smul (L.restrictScalars ℝ) t x

lemma ray_map (L : Spinor →L[ℂ] Spinor) (ν : Space d) (u : Fin j → Spinor) :
    transform L (ray ν u) = ray ν (L ∘ u) := by
  unfold transform ray
  congr 1
  · funext i x
    simp
  · funext i a x
    simp [apply_ite L]

lemma vector_nonzero {β : ℝ} (hb : 0 < β) {g : EuclideanSpace ℂ (Fin j)}
    (hg : ‖g‖ = 1) (hχ : ‖χ‖ = 1) : ∃ i, vector β g χ i ≠ 0 := by
  have hh : ∃ i, g i ≠ 0 := by
    by_contra! h
    have he : g = 0 := by ext i; simp [h]
    simp [he] at hg
  obtain ⟨i,hi⟩ := hh
  exact ⟨i,smul_ne_zero hb.ne' (smul_ne_zero hi (norm_ne_zero_iff.mp (hχ.trans_ne one_ne_zero)))⟩

lemma vector_line (β : ℝ) (g : EuclideanSpace ℂ (Fin j)) (χ : Spinor) (i : Fin j) :
    ∃ z : ℂ, vector β g χ i = z • χ := by
  exact ⟨(β : ℂ) * g i,by rw [vector,RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul]; rfl⟩

lemma align {β γ : ℝ} {g h : EuclideanSpace ℂ (Fin j)} {η : Spinor}
    (hb : 0 < β) (hc : 0 < γ) (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hχ : ‖χ‖ = 1) (hη : ‖η‖ = 1) :
    ∃ (V : Rotation) (i : Fin j), Aligned χ (vector β g χ) (spin V ∘ vector γ h η) i := by
  obtain ⟨i,hi⟩ := vector_nonzero hb hg hχ
  obtain ⟨k,hk⟩ := vector_nonzero hc hh hη
  obtain ⟨V,hV⟩ := rotate_to hη hχ
  have hr (m) : ∃ z : ℂ, V (vector γ h η m) = z • χ := by
    obtain ⟨z,hz⟩ := vector_line γ h η m
    exact ⟨z,by rw [hz,map_smul,hV]⟩
  by_cases hp : 0 ≤ ⟪V (vector γ h η i),vector β g χ i⟫_ℝ
  · exact ⟨V,i,hχ,vector_line _ _ _,hr,hi,⟨k,fun he => hk (V.injective (he.trans
      (map_zero V).symm))⟩,hp⟩
  obtain ⟨W,hW⟩ := rotate_to hη (show ‖-χ‖ = 1 by rw [norm_neg,hχ])
  have hneg (m) : W (vector γ h η m) = -V (vector γ h η m) := by
    obtain ⟨z,hz⟩ := vector_line γ h η m
    rw [hz,map_smul,map_smul,hW,hV,smul_neg]
  refine ⟨W,i,hχ,vector_line _ _ _,?_,hi,⟨k,?_⟩,?_⟩
  · intro m
    obtain ⟨z,hz⟩ := hr m
    exact ⟨-z,(hneg m).trans (by rw [hz,neg_smul])⟩
  · exact fun he => hk (W.injective (he.trans (map_zero W).symm))
  · change 0 ≤ ⟪W (vector γ h η i),vector β g χ i⟫_ℝ
    rw [hneg,inner_neg_left]
    exact neg_nonneg.mpr (le_of_not_ge hp)

end Touch

end HubbardRegion
