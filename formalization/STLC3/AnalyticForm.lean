/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.KnownTuple

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l}
    {E H G V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {z : α → V} {w : α → W} {u : α → E} {v : α → H}

/-- An analytic expression in bounded base parameters and one extra
tuple of small variables. All identities are along the indicated filter. -/
def Form (K : Base l) (z : α → V) (u : α → E) :=
  Tendsto z l (𝓝 0) ∧ ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
    (_ : FiniteDimensional ℝ P) (p : α → P) (a : P) (F : P × V → E),
    K.Tuple p ∧ Tendsto p l (𝓝 a) ∧ AnalyticAt ℝ F (a,0) ∧
    ∀ᶠ x in l, u x = F (p x,z x)

namespace Form

lemma congr {u' : α → E} (h : Form K z u) (he : u =ᶠ[l] u') : Form K z u' := by
  obtain ⟨hz,P,_,_,_,p,a,F,hp,ht,hf,hh⟩ := h
  exact ⟨hz,P,inferInstance,inferInstance,inferInstance,p,a,F,hp,ht,hf,he.symm.trans hh⟩

lemma coord (K : Base l) (hz : Tendsto z l (𝓝 0)) : Form K z z :=
  ⟨hz,ℝ,inferInstance,inferInstance,inferInstance,fun _ => 0,0,Prod.snd,K.tuple_const _,
    tendsto_const_nhds,analytic_snd _,Eventually.of_forall fun _ => rfl⟩

lemma const (K : Base l) (hz : Tendsto z l (𝓝 0)) (e : E) : Form K z (fun _ => e) :=
  ⟨hz,ℝ,inferInstance,inferInstance,inferInstance,fun _ => 0,0,fun _ => e,K.tuple_const _,
    tendsto_const_nhds,analyticAt_const,Eventually.of_forall fun _ => rfl⟩

lemma param [FiniteDimensional ℝ E] (hz : Tendsto z l (𝓝 0)) (hu : K.Tuple u)
    {a : E} (ht : Tendsto u l (𝓝 a)) : Form K z u :=
  ⟨hz,E,inferInstance,inferInstance,inferInstance,u,a,Prod.fst,hu,ht,analytic_fst _,
    Eventually.of_forall fun _ => rfl⟩

lemma scalar {f : α → ℝ} (hz : Tendsto z l (𝓝 0)) (hf : K.known f)
    {a : ℝ} (ht : Tendsto f l (𝓝 a)) : Form K z f :=
  param hz (K.tuple_scalar hf) ht

lemma limit (h : Form K z u) : ∃ a : E, Tendsto u l (𝓝 a) := by
  obtain ⟨hz,P,_,_,_,p,a,F,_,ht,hf,hh⟩ := h
  exact ⟨F (a,0),(hf.continuousAt.tendsto.comp (ht.prodMk_nhds hz)).congr'
    (EventuallyEq.symm hh)⟩

lemma bind {a : E} {g : E → H} (h : Form K z u)
    (hu : Tendsto u l (𝓝 a)) (hg : AnalyticAt ℝ g a) : Form K z (fun x => g (u x)) := by
  let := K.proper
  obtain ⟨hz,P,_,_,_,p,b,F,hp,ht,hf,hh⟩ := h
  have he := tendsto_nhds_unique
    ((hf.continuousAt.tendsto.comp (ht.prodMk_nhds hz)).congr' (EventuallyEq.symm hh)) hu
  exact ⟨hz,P,inferInstance,inferInstance,inferInstance,p,b,g ∘ F,hp,ht,hg.comp_of_eq hf he,
    hh.mono fun _ hx => congrArg _ hx⟩

lemma linear (h : Form K z u) (L : E →L[ℝ] H) : Form K z (fun x => L (u x)) := by
  obtain ⟨a,ha⟩ := h.limit
  exact h.bind ha (L.analyticAt _)

lemma prod (h : Form K z u) (h' : Form K z v) : Form K z (fun x => (u x,v x)) := by
  obtain ⟨hz,P,_,_,_,p,a,F,hp,ht,hf,hh⟩ := h
  obtain ⟨_,Q,_,_,_,q,b,G,hq,ht',hg,hh'⟩ := h'
  let A := fun y : (P × Q) × V => (y.1.1,y.2)
  let B := fun y : (P × Q) × V => (y.1.2,y.2)
  have ha : AnalyticAt ℝ A ((a,b),0) :=
    ((analytic_fst _).comp (analytic_fst _)).prod (analytic_snd _)
  have hb : AnalyticAt ℝ B ((a,b),0) :=
    ((analytic_snd _).comp (analytic_fst _)).prod (analytic_snd _)
  refine ⟨hz,P × Q,inferInstance,inferInstance,inferInstance,_,(a,b),_,
    hp.prod hq,ht.prodMk_nhds ht',(hf.comp_of_eq ha rfl).prod (hg.comp_of_eq hb rfl),?_⟩
  filter_upwards [hh,hh'] with x hx hx'
  exact Prod.ext hx hx'

lemma subst (h : Form K z u) (hw : Form K w z) : Form K w u := by
  obtain ⟨hz,P,_,_,_,p,a,F,hp,ht,hf,hh⟩ := h
  exact (((param hw.1 hp ht).prod hw).bind (ht.prodMk_nhds hz) hf).congr (EventuallyEq.symm hh)

end Form
end Tame
end STLC3
