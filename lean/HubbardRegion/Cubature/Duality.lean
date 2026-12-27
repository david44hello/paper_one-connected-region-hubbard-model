-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Hull

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture
variable {I : Type} [Fintype I]

abbrev Vector (I : Type) := (I → ℝ) × ℝ

def evaluation (g : I → ℝ) (p : ℝ) (v : Vector I) := (∑ i, g i * v.1 i) + p*v.2

lemma form (f : StrongDual ℝ (Vector I)) :
    ∃ g : I → ℝ, ∀ v, f v = evaluation g (f (0,1)) v := by
  classical
  let u : I → Vector I := fun i : I => (Pi.single i (1:ℝ),(0:ℝ))
  refine ⟨fun i => f (u i),fun v => ?_⟩
  have hv : (∑ i, v.1 i • u i) + v.2 • ((0,1) : Vector I) = v := by
    ext i
    · simp [u,Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
    simp [u,Prod.snd_sum]
  have h := congrArg f hv
  rw [map_add,map_sum,map_smul] at h
  simpa only [evaluation,map_smul,smul_eq_mul,mul_comm] using h.symm

omit [Fintype I] in
lemma nonneg_last (f : StrongDual ℝ (Vector I)) {B u : ℝ} {x : I → ℝ}
    (h : ∀ r ≤ B, f (x,r) < u) : 0 ≤ f (0,1) := by
  by_contra! hn
  have hb := h B le_rfl
  let v := (u - f (x,B))/(-f (0,1))
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hb.le) (neg_nonneg.mpr hn.le)
  have h1 := h (B-v) (sub_le_self _ hv)
  have he : ((x,B-v) : Vector I) = (x,B) - v • ((0,1):Vector I) := by simp
  rw [he,map_sub,map_smul,smul_eq_mul] at h1
  have h2 := div_mul_cancel₀ (u - f (x,B)) (neg_ne_zero.mpr hn.ne)
  change v * (-f (0,1)) = _ at h2
  linarith

theorem duality {S : Set (Vector I)} {P : I → ℝ} {B : ℝ} (hs : IsCompact S)
    (h : ∀ (g : I → ℝ) (p v : ℝ), 0 ≤ p →
      (∀ z ∈ S, v ≤ evaluation g p z) → v ≤ evaluation g p (P,B)) :
    ∃ b ≤ B, (P,b) ∈ convexHull ℝ S := by
  by_contra! hn
  let T := {P} ×ˢ Set.Iic B
  have ht : Convex ℝ T := Convex.prod (convex_singleton _) (convex_Iic _)
  have hc : IsClosed T := isClosed_singleton.prod isClosed_Iic
  have hd : Disjoint T (convexHull ℝ S) := by
    rw [Set.disjoint_left]
    rintro ⟨x,r⟩ ⟨hx,hr⟩
    change x = P at hx
    subst x
    exact hn r hr
  obtain ⟨f,u,v,h1,h2,h3⟩ := geometric_hahn_banach_closed_compact ht hc
    (convex_convexHull _ _) (compact_hull hs) hd
  obtain ⟨g,hg⟩ := form f
  have hf : ∀ r ≤ B, f (P,r) < u := fun r hr => h1 (P,r) ⟨rfl,hr⟩
  have h4 := h g (f (0,1)) v (nonneg_last f hf) (fun z hz => by
    rw [← hg]; exact (h3 z (subset_convexHull ℝ S hz)).le)
  rw [← hg] at h4
  exact ((hf B le_rfl).trans h2).not_ge h4

end Cubature
end HubbardRegion
