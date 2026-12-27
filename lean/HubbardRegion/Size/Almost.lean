-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Extract
public import HubbardRegion.Pieces.EnergyLimitSets

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation Growth HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {F G H : Field d (Space d) j}
  {y : Space d} {r s t g L K δ : ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c C M : ℝ}

open Discrete Direct
variable {S : ℕ → Field d (Space d) j} {i : Fin j}

lemma volume_converges (hf : ∀ n, Competitor (whole d) (S n))
    (hg : Minimizes (whole d) G) (hw : weakSequence volume S G)
    (he : Tendsto (fun n => energy (whole d) (S n)) atTop (𝓝 (cost (whole d) j))) :
    Tendsto (fun n => volume (phase (S n))) atTop (𝓝 (volume (phase G))) := by
  have hcl := Closure.closed_chart (j := j) (Closure.chart_whole (d := d))
  obtain ⟨hk,hv,_⟩ := (hcl S G (fun i => ⟨(hf i).1.1,(hf i).1.2.2⟩)
    hg.1.1.1 hw).2 Set.univ MeasurableSet.univ
  simp only [localKinetic,Set.univ_inter] at hk hv
  change ∀ a < kinetic (whole d) G, ∀ᶠ n in atTop, a < kinetic (whole d) (S n) at hk
  have ha := exchangeDensity_pos d
  have ht : Tendsto (fun n => (volume (phase (S n))).toReal) atTop
      (𝓝 (volume (phase G)).toReal) := by
    apply tendsto_order.mpr
    refine ⟨fun a hh => vol_lower hf hg.1.2.1 hv a hh,?_⟩
    intro a h
    let t := exchangeDensity d.toNat * (a - (volume (phase G)).toReal)/2
    have hp : 0 < t := half_pos (mul_pos ha (sub_pos.mpr h))
    rw [← hg.2] at he
    filter_upwards [hk _ (sub_lt_self _ hp), he.eventually_lt_const (lt_add_of_pos_right _ hp)]
      with n hn hn'
    apply lt_of_mul_lt_mul_left _ ha.le
    dsimp only [energy,whole] at hn hn' ⊢
    unfold t at *
    linarith only [hn,hn']
  have hlim := ENNReal.tendsto_ofReal ht
  simpa only [ENNReal.ofReal_toReal (show volume (phase G) ≠ ⊤ from hg.1.2.1),
    fun n => ENNReal.ofReal_toReal (show volume (phase (S n)) ≠ ⊤ from (hf n).2.1)] using hlim

theorem compact_of_bounds (hb : Bounds d c C) (hj : 1 ≤ j) : CompactModuloTranslation d j := by
  intro f hf he
  letI : NeZero j := ⟨by omega⟩
  obtain ⟨p,hp⟩ := phase_tight hb hj hf he
  let S := fun n => shift (f n) (p n)
  have hs (n) : Competitor (whole d) (S n) := (shift_ok (hf n) _).1
  have hlim : Tendsto (fun n => energy (whole d) (S n)) atTop (𝓝 (cost (whole d) j)) :=
    he.congr fun n => (shift_ok (hf n) _).2.symm
  obtain ⟨M,hM⟩ := hlim.bddAbove_range
  have hbd (n) : energy (whole d) (S n) ≤ M := hM (Set.mem_range_self n)
  have hm := mass_tight hb hs ((energy_nonneg _ _).trans (hbd 0)) hbd hp
  obtain ⟨k,G,hk,hG,hw⟩ := tight_limit hs hbd hm
  have ht : Tendsto (fun n => energy (whole d) ((S ∘ k) n)) atTop (𝓝 (cost (whole d) j)) :=
    hlim.comp hk.tendsto_atTop
  obtain ⟨hg,hl⟩ := limit_lower (Closure.closed_chart Closure.chart_whole)
    (F := S ∘ k) (fun n => hs _) hG hw ht
  have hmin : Minimizes (whole d) G := ⟨hg,le_antisymm hl (cost_le hg)⟩
  have hv := volume_converges (S := S ∘ k) (fun n => hs _) hmin hw ht
  obtain ⟨a,ha,hval⟩ := values_subseq (D := whole d) (F := S ∘ k)
    (G := G) (fun i => (hw i).1)
  refine ⟨k ∘ a,p ∘ k ∘ a,G,hk.comp ha,hmin,fun i => (hw i).1.comp ha.tendsto_atTop,?_⟩
  refine Pieces.phase_symmDiff (μ := volume) (A := fun n => phase (S (k (a n)))) (B := phase G)
    (fun n => phase_nullMeasurable (hs (k (a n))).1.1) (phase_nullMeasurable hg.1.1) hg.2.1
    (hv.comp ha.tendsto_atTop) ?_
  filter_upwards [hval] with x hx hm
  have hd : Tendsto (fun n => density (S (k (a n))) x) atTop (𝓝 (density G x)) :=
    tendsto_finsetSum _ fun i _ => (hx i).norm.pow 2
  exact hd.eventually_const_lt (show 0 < density G x from hm)

end Size

end HubbardRegion
