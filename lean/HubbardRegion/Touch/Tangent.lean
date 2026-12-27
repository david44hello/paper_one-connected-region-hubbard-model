-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Near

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

lemma recenter_min (hf : Minimizes D F) (p : Space d) : Minimizes (center D p) F := by
  refine minimizes_iff.mpr ⟨center_competitor hf.1 p,fun G hG => ?_⟩
  apply (minimizes_iff.mp hf).2 G
  have h := center_competitor hG (-p)
  rwa [show center (center D p) (-p) = D by simp [center]] at h

lemma preconnected_split {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {S : Set Y} (hc : IsCompact S) (h : ¬ IsPreconnected S) :
    ∃ A B : Set Y, IsCompact A ∧ IsCompact B ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ S = A ∪ B := by
  rw [isPreconnected_closed_iff] at h
  push Not at h
  obtain ⟨a,b,ha,hb,hs,ha',hb',hn⟩ := h
  refine ⟨S ∩ a,S ∩ b,hc.inter_right ha,hc.inter_right hb,ha',hb',?_,?_⟩
  · exact Set.disjoint_left.mpr fun x hx hy => Set.eq_empty_iff_forall_notMem.mp hn x ⟨hx.1,hx.2,hy.2⟩
  · rw [← Set.inter_union_distrib_left,Set.inter_eq_self_of_subset_left hs]

variable [TopologicalSpace X]

lemma support_nonempty [NeZero j] (hf : Admissible D F)
    (he : phase F =ᵐ[D.vol] support D F) : (support D F).Nonempty := by
  by_contra h
  have hz : ∀ᵐ x ∂D.vol, F.value 0 x = 0 := by
    filter_upwards [he] with x hx
    exact zero_off_phase F (fun hh => h ⟨x,(show x ∈ phase F ↔ x ∈ support D F
      from Iff.of_eq hx).mp hh⟩) 0
  have hh : gram D F 0 0 = 0 :=
    integral_eq_zero_of_ae (hz.mono fun _ he' => by simp [he'])
  simp [hf.2.1] at hh

def Tangent (D : Geometry d X) (j : ℕ) :=
  ∃ (T : Field d X j) (s : ℕ → ℝ) (ν : Space d) (u w : Fin j → Spinor)
      (χ : Spinor) (i : Fin j),
    Minimizes D T ∧ Tendsto s atTop (𝓝[>] 0) ∧ ‖ν‖ = 1 ∧ Aligned χ u w i ∧
      strongH1Ball (fun n => blowUp D T 0 (s n)) (ridge ν u w)

variable [AddCommGroup X] [T2Space X] [BorelSpace X] [IsTopologicalAddGroup X]
  [D.vol.IsAddRightInvariant]

lemma tangent_of_split (hd : Atlas D R) (hR : 0 < R) (h : Additive D)
    (hc : EveryContact D j) (hf : Minimizes D F)
    (he : phase F =ᵐ[D.vol] support D F)
    (ha : IsCompact A) (hb : IsCompact B) (hna : A.Nonempty) (hnb : B.Nonempty)
    (hab : Disjoint A B) (hs : support D F = A ∪ B) :
    ∃ p, Tangent (center D p) j := by
  obtain ⟨p,v,hp,hq,hv⟩ := nearest hd h ha hb hna hnb hab
  let ν := ‖v‖⁻¹ • v
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hv.1.ne']
  have hsc : ‖v‖ • ν = v := smul_inv_smul₀ hv.1.ne' v
  have h₁ := hc F hf p ν (‖v‖/4) (by rw [hs]; exact Or.inl hp) hν
    (div_pos hv.1 (by norm_num)) (by rw [hs]; exact half_gap h hv hp hq hν hsc)
  have h₂ : AtContact D F (p+v) (-ν) := by
    have hn : ‖-ν‖ = 1 := by rw [norm_neg,hν]
    have hh := half_gap h (hv.rev h) hq (by simpa using hp) hn
      (by rw [norm_neg,smul_neg,hsc])
    rw [norm_neg,Set.union_comm,← hs] at hh
    exact hc F hf _ _ _ (by rw [hs]; exact Or.inr hq) hn (div_pos hv.1 (by norm_num)) hh
  obtain ⟨s,β,γ,g,k,χ,η,ht,hβ,hγ,hg,hk,hχ,hη,hl,hr⟩ := paired_sequence h₁ h₂
  obtain ⟨V,i,hV⟩ := align hβ hγ hg hk hχ hη
  rw [hs] at he
  have hleft := strong_part hd hR h hv hp hf.1.1.1 he ht hl
  have hright := strong_part hd hR h (hv.rev h) hq hf.1.1.1
    (by rw [Set.union_comm]; exact he) ht hr
  let T := assemble F A B (D.cover v) V
  have hm : Minimizes D T := assemble_minimizes hd hR h ha.isClosed hb.isClosed hab hv hf he V
  refine ⟨p,T,s,ν,_,_,χ,i,recenter_min hm p,ht,hν,hV,?_⟩
  have hbl (r : ℝ) : blowUp (center D p) T 0 r = blowUp D T p r := by
    simp only [blowUp,center,zero_add,add_comm _ p]
  simp_rw [hbl,T,blow_assemble h]
  have hlim := strong_field_plus (μ := ballVol d) (S := fun n => blowUp D (part F A) p (s n))
    (F := ray ν (vector β g χ)) hleft (strong_field_map (μ := ballVol d)
      (S := fun n => blowUp D (part F B) (p+v) (s n)) (F := ray (-ν) (vector γ k η))
      (spin V) hright)
  rw [ray_map] at hlim
  exact hlim

end Touch

end HubbardRegion
