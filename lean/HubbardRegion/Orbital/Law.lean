-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Orbital.Truncate
public import HubbardRegion.Mixture.Marginal

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Orbital
open Discrete Mixture
attribute [local instance] Mixture.points_borel Mixture.law_borel

variable {d : Dim} {l : Period} {j : ℕ} {s : Sample}
  {sg : Sites d s → Sites d s → ℝ} {f : Finset (Sites d s) → ℂ} {χ : Sites d s → Spinor}

def position (d : Dim) (s : Sample) (j : ℕ) (l : Period) (X : Finset (Sites d s)) :
    Points d l j :=
  if h : X.card = j then
    (fun i => embed (s := s) (d := d) l ((X.equivFinOfCardEq h).symm i).val) else 0

def probabilities (d : Dim) (s : Sample) (j : ℕ) (f : Finset (Sites d s) → ℂ)
    (u : Finset (Sites d s) × Equiv.Perm (Fin j)) :=
  ‖f u.1‖^2 / (Fintype.card (Equiv.Perm (Fin j)) : ℝ)

lemma weights (h : Normal sg j f) : Weights (probabilities d s j f) := by
  refine ⟨fun _ => by unfold probabilities; positivity,?_⟩
  rw [Fintype.sum_prod_type]
  simp [probabilities,Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀,h.unit]

def pointLaw (l : Period) (h : Normal sg j f) : Law d l j :=
  mixture (weights h) (fun u => position d s j l u.1 ∘ u.2)

lemma symmetric (l : Period) (h : Normal sg j f) : symmetricLaw (pointLaw l h) := by
  intro σ
  let I := Finset (Sites d s) × Equiv.Perm (Fin j)
  let Φ : I ≃ I := Equiv.prodCongr (Equiv.refl _) (Equiv.mulRight σ)
  let X := fun u : I => position d s j l u.1 ∘ u.2
  let P := fun u : I => ENNReal.ofReal (probabilities d s j f u) • Measure.dirac (X u)
  have hm : Measurable (fun x : Points d l j => x ∘ σ) := by fun_prop
  change (∑ i, P i).map _ = ∑ i, P i
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hm hA,Measure.finsetSum_apply,Measure.finsetSum_apply]
  refine Eq.trans ?_ (Equiv.sum_comp Φ (fun i => P i A))
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [P,Measure.smul_apply,Measure.dirac_apply' _ (hm hA),
    Measure.dirac_apply' _ hA,Set.indicator,Set.mem_preimage]
  rfl

lemma mean_identity (h : Normal sg j f) (G : C(Points d l j,ℝ)) (hg : symmetricTest G) :
    testMean G (pointLaw l h) =
      ∑ X : Finset (Sites d s), testValue s G X * ‖f X‖^2 := by
  rw [testMean,pointLaw,integral_mixture,mean,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun X _ => ?_
  unfold symmetricTest at hg
  simp only [hg,probabilities,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _
    (by positivity : (Fintype.card (Equiv.Perm (Fin j)):ℝ) ≠ 0)]
  by_cases hx : X.card = j
  · simp [position,testValue,hx,mul_comm]
  simp [h.holes _ hx]


lemma site_probe (s : Sample) (g : C(Torus d l,ℝ)) (X : Finset (Sites d s)) (hx : X.card = j) :
    testValue s (probe j g) X = ∑ x ∈ X, g (embed (s := s) (d := d) l x) := by
  rw [testValue,dite_eq_left hx]
  let e : Fin j ≃ X := (X.equivFinOfCardEq hx).symm
  let G := fun x => g (embed (s := s) (d := d) l x)
  exact (Equiv.sum_comp e (fun x : X => G x)).trans (Finset.sum_coe_sort X G)

lemma symmetric_probe (j : ℕ) (g : C(Torus d l,ℝ)) : symmetricTest (probe j g) :=
  fun x σ => Equiv.sum_comp σ (fun i => g (x i))

lemma law_marginal (h : Normal sg j f) (hc : ∀ x, ‖χ x‖ = 1)
    (l : Period) (Ω : Finset (Sites d s)) :
    Marginal (s := s) (truncate sg f χ Ω) (pointLaw l h) := by
  refine ⟨symmetric l h,h.particle_le hc Ω,fun g => ?_⟩
  let G := fun x => g (embed (s := s) (d := d) l x)
  have he : testMean (probe j g) (pointLaw l h) =
      ∑ X, (∑ x ∈ X, G x) * ‖f X‖^2 := by
    rw [mean_identity h _ (symmetric_probe j g)]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hx : X.card = j
    · rw [site_probe s g X hx]
    simp [h.holes _ hx]
  rw [he]
  exact h.omitted hc Ω G fun x => g.norm_coe_le_norm _

end Orbital
end HubbardRegion
