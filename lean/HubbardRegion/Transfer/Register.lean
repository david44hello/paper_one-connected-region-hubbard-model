-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Transfer.Generator
public import HubbardCoexistence.Phys.PinnedLocal.Expect

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Block
open HubbardCoexistence.Phys HubbardCoexistence.Phys.Rot
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {U : ℝ}

open HubLocal Compare
variable {X : TagConf V → ℂ} {ψ : Fock (V × Fin 2)} {g : TJConf V → ℝ} {j : ℕ} {err : ℝ}

/-- The unnormalized rotated vector in the register with no double occupancy. -/
def kept (X : TagConf V → ℂ) : Fock (V × Fin 2) :=
  projectionOp V (WithLp.toLp 2 (fun S => X (∅,S)))

lemma kept_coord (X : TagConf V → ℂ) (S : Conf V) :
    kept X S = if NoDouble S then X (∅,S) else 0 := rfl

lemma kept_proj (X : TagConf V → ℂ) : kept X ∈ projectedSpace V :=
  fun S hS => by rw [kept_coord, ite_eq_right hS]

lemma kept_gauge (hX : SuppOn (fun c => c.1 = ∅) X) (g : TJConf V → ℝ) :
    Pinned.gst g (kept X) = ens g X ∅ := by
  funext η
  let c := unmarked (emb η)
  have hf : fillC c = η := by
    rw [fillC, show markAll c = _ from markAll_unmarked_emb η, tagFill_markHoles]
  have hr : regC c = ∅ := by
    rw [regC, show markAll c = _ from markAll_unmarked_emb η, tagReg_markHoles]
  have hs : sgnC g c = g η := by
    rw [sgnC, show markAll c = _ from markAll_unmarked_emb η, pullSign_markHoles]
  rw [Pinned.gst, kept_coord, ite_eq_left (noDouble_emb η), ens, push, Finset.sum_eq_single c]
  · rw [ite_eq_left hf, ite_eq_left hr, hs]; rfl
  · intro t _ ht
    by_cases h : t.1 = ∅
    · by_cases he : fillC t = η
      · have hn : regC t ≠ ∅ := fun r => ht (conf_ext (c := t) (d := c) h
          (he.trans hf.symm) (r.trans hr.symm))
        simp [he, hn]
      · simp [he]
    · simp [hX t h]
  · simp

lemma kept_sector (hg : IsLocalGauge G g) (hX : IsPull g G Δ U j err ψ X) :
    kept X ∈ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - j) := by
  refine ⟨kept_proj X, ?_⟩
  intro S hs
  by_cases hd : NoDouble S
  · obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hd
    have he := hX.supp ∅ η (by simp; have := Compare.card_emb η; omega)
    rw [← kept_gauge hX.marks, Pinned.gst] at he
    exact (mul_eq_zero.mp he).resolve_left
      (Complex.ofReal_ne_zero.mpr (fun h => by have := hg.sq_one η; simp [h] at this))
  · exact kept_proj X S hd

lemma kept_weight (hg : IsLocalGauge G g) (hX : IsPull g G Δ U j err ψ X) :
    nsq (ens g X ∅) = ‖kept X‖ ^ 2 := by
  rw [← kept_gauge hX.marks]
  exact Pinned.nsq_gst hg.sq_one (kept_proj X)

lemma kept_mass (hg : IsLocalGauge G g) (hX : IsPull g G Δ U j err ψ X) :
    ‖kept X‖ ≤ 1 ∧ 1 - ‖kept X‖ ^ 2 ≤ err := by
  have he := kept_weight hg hX
  have ht := hX.total
  have h0 := Finset.single_le_sum (f := fun T => nsq (ens g X T))
    (fun T _ => nsq_nonneg _) (Finset.mem_univ ∅)
  refine ⟨by nlinarith only [he, ht, h0], ?_⟩
  have hu : ∑ T, nsq (ens g X T) ≤
      (∑ T : Conf V, (T.card : ℝ) * nsq (ens g X T)) + nsq (ens g X ∅) := by
    have hi : nsq (ens g X ∅) = ∑ T : Conf V, if T = ∅ then nsq (ens g X T) else 0 := by simp
    rw [hi]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro T _
    by_cases hT : T = ∅
    · simp [hT]
    · have hc : (1 : ℝ) ≤ T.card := by
        exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
      rw [ite_eq_right hT, add_zero]
      exact le_mul_of_one_le_left (nsq_nonneg _) hc
  linarith only [hu, he, ht, hX.few]

end Block

end HubbardRegion
