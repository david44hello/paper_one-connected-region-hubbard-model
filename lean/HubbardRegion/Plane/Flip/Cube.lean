-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardPlane.Flip.Cube
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardPlane.Flip.Cube
import all HubbardPlane.Flip.Cube
public import HubbardRegion.Plane.Exact

/-! The coefficient-dependent estimates of HubbardPlane.Flip.Cube with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardPlane

local macro "ps":tactic=>`(tactic|positivity)

local macro "sf":tactic=>`(tactic|(split_ifs<;>positivity))

local notation:max "§" x:max=>‖x‖^2

local notation "Ĉ"=>Z2->ℂ

open Finset Function Lean.Parser.Command

open scoped Classical

local notation "Ŵ" b:max=>({x:Z2//x∈box b}->ℂ)

local macro "lm" n:ident s:declSig v:declVal:command=>`(private theorem $n:ident $s $v)

variable (b:ℕ)

local macro "go" x:term:max a:term:max:tactic=>`(tactic|(
 have:=jz $x
 try simp only [jy,ja,jf] at*
 rcases je $a with h|h<;>(try subst h)<;>omega))

local macro "cs" l:(Lean.Parser.Tactic.location)?:tactic=>`(tactic|simp only [jk,jc,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,add_sub_cancel_right] $(l)?)

lm sharp_kl (u:Ĉ)(hu:∀ x,¬ja b x->u x=0):sharpK*∑ a,§(u (ez a)-u (-ez a))<=boxE' b u:=by
 rw [←zb b u hu]
 apply sharp_dipole
 refine (box b).finite_toSet.subset ?_
 intro x hx
 by_contra hn
 exact hx (hu x (kd b x hn))

lm sharp_qm (β M g:Ĉ)(hg:∀ x,¬ja b x->g x=0)
  (xa:∀ x,x≠0->g x=β x-M x)(ε:ℝ)(hε:0<ε):sharpK*∑ a,§(β (ez a)-β (-ez a))<=(1+ε)*boxE' b g+(1+1/ε)*(2*jb M):=by
 have ya:(0:ℝ)<=sharpK:=sharpK_pos.le
 have yf:sharpK<=1:=sharpK_le
 have hs:∑ a,§(β (ez a)-β (-ez a))<=(1+ε)*∑ a,§(g (ez a)-g (-ez a))+(1+1/ε)*(2*jb M):=by
  unfold jb
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun a _=>?_
  rw [show β (ez a)-β (-ez a)=g (ez a)-g (-ez a)+((M (ez a)-M 0)+(M 0-M (-ez a))) by
   rw [xa _ (jw a),xa _ (jx a)];ring]
  exact (kf _ _ ε hε).trans (add_le_add le_rfl (mL
   ((ju _ _).trans (mul_add _ _ _).ge) (by ps)))
 linarith [mR yf (mul_nonneg (by ps:(0:ℝ)<=1+1/ε) (by linarith [qf M]:0<=2*jb M)),mL hs ya,mL (sharp_kl b g hg) (by ps:(0:ℝ)<=1+ε)]

lm sharp_qq (δ:ℝ)(hδ:0<δ)(hδ1:δ<1/8)(b:ℕ)(hb:2<=b)
  (xc:33280/δ^2<=(b:ℝ))(β M:Ĉ)(hβ:β 0=0)
  (ye:∀ x,¬ja b x->M x=β x)(hM:∀ x,ja b x->jg M x):(1-δ)*boxE b M+(1-δ)*sharpK*∑ a,§(β (ez a)-β (-ez a))<=boxE' b β∧∑ x∈box b,§(M x-β x)<=δ/b*∑ x∈box b,§(β x)+kc b*boxE' b β:=by
 have xp:(2:ℝ)<=b:=by exact_mod_cast hb
 have xe:(0:ℝ)<b:=by linarith
 let c:ℂ:=((β (ez 0)-M (ez 0))+(β (-ez 0)-M (-ez 0))+(β (ez 1)-M (ez 1))+(β (-ez 1)-M (-ez 1)))/4
 let g:Ĉ:=fun x=>if x=0 then c else β x-M x
 have xa:∀ x,x≠0->g x=β x-M x:=fun x hx=>if_neg hx
 have yn:g 0=(g (ez 0)+g (-ez 0)+g (ez 1)+g (-ez 1))/4:=by
  rw [xa _ (jw 0),xa _ (jw 1),xa _ (jx 0),xa _ (jx 1)]
  exact if_pos rfl
 have xq:∀ x,¬ja b x->g x=0:=by
  intro x hx
  have xb:x≠0:=by
   rintro rfl
   exact hx (kw b (by omega))
  rw [xa x xb,ye x hx,sub_self]
 have xw:=kp b M g hM xq
 rw [kn b (by omega) (fun x=>M x+g x),kn b (by omega) g,qg b (fun x=>M x+g x) β (fun x hx=>by rw [xa x hx];ring)] at xw
 have yo:=qz b (by omega) g yn
 have xr:=qk b hb M hM
 have x2:=qf M
 have xk:=(jp b M).1
 have yj:=(jp b g).2
 have yt:=(jp b β).2
 have xi:=ks b g xq
 rw [kn b (by omega) g] at xi
 set E:ℝ:=boxE b M
 set G:ℝ:=boxE' b g
 set B:ℝ:=boxE' b β
 set D:ℝ:=sharpK*∑ a,§(β (ez a)-β (-ez a)) with hD
 have hε:0<δ/8:=by ps
 have hη:0<δ/128:=by ps
 have x7:=za M g (δ/128) hη
 have xn:D<=(1+δ/8)*G+(1+1/(δ/8))*(2*jb M):=
  sharp_qm b β M g xq xa (δ/8) hε
 have xm:130/δ*jb M<=δ/16*E*(1/2):=by
  have h1:130/δ*(8/(b:ℝ))<=δ/32:=by
   rw [div_le_iff₀ (by ps)] at xc
   rw [div_mul_div_comm,div_le_div_iff₀ (by ps) (by norm_num)]
   nlinarith
  calc
   _<=130/δ*(8/(b:ℝ)*E):=mL xr (by ps)
   _=130/δ*(8/(b:ℝ))*E:=by ring
   _<=δ/32*E:=mR h1 xk
   _=_:=by ring
 have k:∀ c d:ℝ,0<=d->c+d<=130->(d+c/δ)*jb M<=δ/16*E*(1/2):=by
  intro c d hd h
  refine le_trans (mR ?_ x2) xm
  rw [le_div_iff₀ hδ,add_mul,div_mul_cancel₀ _ hδ.ne']
  nlinarith
 have yr:=k 128 1 (by norm_num) (by norm_num)
 have yq:=k 16 2 (by norm_num) (by norm_num)
 rw [one_div_div] at x7 xn
 have e:(1+8/δ)*(2*jb M)=(2+16/δ)*jb M:=by ring
 rw [e] at xn
 have yv:δ/128*jb g<=δ/8*G:=by
  have h:=mL yo hη.le
  linarith
 have ym:0<=δ*E:=mul_nonneg hδ.le xk
 have yk:0<=δ*G:=mul_nonneg hδ.le yj
 have yl:(1-δ/32)*E+(1-δ/8)*G<=B:=by
  linarith
 have yb:D<=(1+δ/8)*G+δ/32*E:=by linarith
 have xj:E<=2*B:=by nlinarith
 have yw:G<=2*B:=by nlinarith
 constructor
 ·have h1:(1-δ)*D<=(1-δ)*((1+δ/8)*G+δ/32*E):=
   mL yb (by linarith)
  rw [mul_assoc (1-δ) sharpK,←hD]
  nlinarith [mul_nonneg hδ.le ym,mul_nonneg hδ.le yk]
 ·exact ki δ hδ hδ1 b hb xc β M g hβ xa (xi.trans (mL (by linarith) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) xj

theorem sharp_cube_lemma (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∃ M : (Z2 → ℂ) →ₗ[ℂ] (Z2 → ℂ), (∀ β x, (∃ j, (b : ℤ) ≤ |x j|) → M β x = β x) ∧ ∀ β : Z2 → ℂ, β 0 = 0 →
      (1 - δ) * boxE b (M β) + (1 - δ) * sharpK * ∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2 ≤ boxE' b β ∧
      ∑ x ∈ box b, ‖M β x - β x‖ ^ 2 ≤ δ / b * ∑ x ∈ box b, ‖β x‖ ^ 2 + Cb * boxE' b β := by
 obtain ⟨n,hn⟩:=exists_nat_ge (33280/δ^2)
 refine ⟨n+2,fun b hb=>?_⟩
 have xc:33280/δ^2<=(b:ℝ):=hn.trans (by exact_mod_cast (show n<=b by omega))
 obtain ⟨M,x0,yd,-⟩:=harmonic_extension b (by omega)
 refine ⟨kc b,by unfold kc;ps,M,x0,?_⟩
 intro β hβ
 exact sharp_qq δ hδ hδ1 b (by omega) xc β (M β) hβ
  (fun x hx=>x0 β x ((kq b x).2 hx)) (fun x hx=>yd β x ((jl b x).2 hx))

end HubbardPlane
