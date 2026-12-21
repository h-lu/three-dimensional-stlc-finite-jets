/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BaseLimit
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

open Companion

variable {K : Base l} {f z : α → ℝ} {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : P × ℝ → ℝ} {a : P}

lemma prepare_at {d : ℕ} {r : ℝ} (hf : AnalyticAt ℝ F (a,0))
    (hr : r ≠ 0) (hl : Leading d (fun t => F (a,t)) r) :
    ∃ (c : P → Coeff d) (U : P × ℝ → ℝ),
      AnalyticAt ℝ c a ∧ c a = 0 ∧ AnalyticAt ℝ U (a,0) ∧ U (a,0) = r ∧
      ∀ᶠ y in 𝓝 (a,(0:ℝ)), F y = U y * poly (c y.1) y.2 := by
  let := FiniteDimensional.completeSpace ℝ P
  let A := fun y : P × ℝ => (y.1+a,y.2)
  let B := fun y : P × ℝ => (y.1-a,y.2)
  have hA : AnalyticAt ℝ A 0 := ((analytic_fst _).fun_add analyticAt_const).prod (analytic_snd _)
  have hB : AnalyticAt ℝ B (a,0) := ((analytic_fst _).fun_sub analyticAt_const).prod (analytic_snd _)
  have h₀ : B (a,0) = 0 := by simp [B]
  obtain ⟨c,U,hc,hc₀,hU,hU₀,he⟩ := prepare (hf.comp_of_eq hA (by simp [A])) hr
    (d := d) (by simpa [A] using hl)
  refine ⟨fun x => c (x-a),U ∘ B,
    hc.comp_of_eq (analyticAt_id.fun_sub analyticAt_const) (sub_self a),
    by simp [hc₀],hU.comp_of_eq hB h₀,by simp [h₀,hU₀],?_⟩
  have ht := hB.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [ht.eventually he] with x hx
  simpa only [A,B,Function.comp_apply,sub_add_cancel,Prod.mk.eta] using hx

def Prepared (K : Base l) (z f : α → ℝ) :=
  ∃ (d : ℕ) (c : α → Coeff d) (m u : α → ℝ),
    (∀ i, K.known (fun x => c x i)) ∧ K.known m ∧ Form K z u ∧
    (∃ r : ℝ, r ≠ 0 ∧ Tendsto u l (𝓝 r)) ∧
      ∀ᶠ x in l, f x = m x * u x * poly (c x) (z x)

lemma prepared_of_leading {p : α → P} {d : ℕ} {r : ℝ} {m : α → ℝ}
    (hp : K.Tuple p) (ht : Tendsto p l (𝓝 a)) (hz : Tendsto z l (𝓝 0))
    (hf : AnalyticAt ℝ F (a,0)) (hr : r ≠ 0) (hl : Leading d (fun t => F (a,t)) r)
    (hm : K.known m) (he : ∀ᶠ x in l, f x = m x * F (p x,z x)) : Prepared K z f := by
  obtain ⟨c,U,hc,_,hU,hU₀,heq⟩ := prepare_at hf hr hl
  have ht' := ht.prodMk_nhds hz
  have hu : Form K z (fun x => U (p x,z x)) :=
    ((Form.param hz hp ht).prod (Form.coord K hz)).bind ht' hU
  refine ⟨d,fun x => c (p x),_,_,fun i => (hp.apply ht hc) (ContinuousLinearMap.proj i),hm,hu,
    ⟨_,hU₀.trans_ne hr,hU.continuousAt.tendsto.comp ht'⟩,?_⟩
  filter_upwards [he,ht'.eventually heq] with x hx hx'
  rw [hx,hx',mul_assoc]

theorem Form.prepared (h : Form K z f) : (∀ᶠ x in l, f x = 0) ∨ Prepared K z f := by
  obtain ⟨hz,P,_,_,_,p,a,F,hp,ht,hf,hh⟩ := h
  obtain ⟨d,hd,c,b,hc,hb,he,_⟩ := AnalyticGerm.uniform_truncation hf
  let := Fin.pos_iff_nonempty.mp hd
  have hk (i : Fin d) : K.known (fun x => c (p x) i) :=
    hp.apply ht hc (ContinuousLinearMap.proj i)
  have hw := (ht.prodMk_nhds hz).eventually he
  rcases K.normalize hk with h₀|⟨j,q,hn,hq,hs⟩
  · left
    filter_upwards [hh,hw,h₀] with x hx hx' he'
    rw [hx,hx']
    simp [AnalyticGerm.jetValue,he']
  right
  let w := fun x i => c (p x) i / c (p x) j
  have hv : K.Tuple w := K.tuple_pi (fun i => K.div (hk i) (hk j)) hs
  have hq' : q ≠ 0 := fun he => by simp [he] at hq
  obtain ⟨k,hk',hl⟩ := AnalyticGerm.jet_lead hb hq'
  refine prepared_of_leading (hp.prod hv) (ht.prodMk_nhds hs) hz
    (AnalyticGerm.jet_analytic hb q) hk' hl (hk j) ?_
  filter_upwards [hh,hw,hn] with x hx hx' hn'
  rw [hx,hx']
  rw [← AnalyticGerm.jet_smul]
  have h₁ : c (p x) j • w x = c (p x) := by
    ext i
    exact mul_div_cancel₀ _ hn'
  rw [h₁]

end Tame
end STLC3
