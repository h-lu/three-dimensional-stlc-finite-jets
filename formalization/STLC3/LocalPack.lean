/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TameRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α : Type} {u : Ultrafilter α}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : α × V → ℝ} {p : α × V → E} {q : α × V → H}
    {a b c : α → ℝ} {A : E} {B : H} {C : ℝ}

/-- A neighbourhood in the variable independent of the index. -/
abbrev box (u : Ultrafilter α) (V : Type) [NormedAddCommGroup V] :=
  (u : Filter α) ×ˢ 𝓝 (0:V)

def fixed (u : Ultrafilter α) (V : Type) [NormedAddCommGroup V] : Base (box u V) :=
  (Base.total u).pull tendsto_fst

omit [NormedSpace ℝ V] in
lemma fixedSlide (u : Ultrafilter α) (V : Type) [NormedAddCommGroup V] :
    Slide u (fixed u V) Prod.snd Prod.fst :=
  ⟨tendsto_fst,fun c => (Base.total u).pull_known tendsto_fst (a := c) trivial,tendsto_snd⟩

abbrev Pack (u : Ultrafilter α) (p : α × V → E) := Form (fixed u V) Prod.snd p

omit [NormedSpace ℝ V] in
lemma box_zero (u : Ultrafilter α) (V : Type) [NormedAddCommGroup V] :
    Tendsto (fun i => (i,(0:V))) (u : Filter α) (box u V) :=
  tendsto_id.prodMk tendsto_const_nhds

omit [NormedSpace ℝ V] in
lemma box_bound {P : α × V → Prop} (h : ∀ᶠ z in box u V, P z) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in u, ∀ v : V, ‖v‖ < r → P (i,v) := by
  obtain ⟨S,hS,T,hT,hST⟩ := mem_prod_iff.mp h
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hT
  exact ⟨r,hr,(eventually_mem_set.mpr hS).mono fun i hi v hv =>
    hST ⟨hi,ht (by simpa using hv)⟩⟩

omit [NormedSpace ℝ V] in
lemma box_of_bound {P : α × V → Prop} (r : ℝ) (hr : 0 < r)
    (h : ∀ᶠ i in u, ∀ v : V, ‖v‖ < r → P (i,v)) : ∀ᶠ z in box u V, P z := by
  filter_upwards [(tendsto_fst (g := 𝓝 (0:V))).eventually h,
    tendsto_snd.eventually (eventually_mem_set.mpr (ball_mem_nhds (0:V) hr))] with z hz ht
  exact hz _ (by simpa using ht)

lemma pack_model (h : Pack u p) :
    ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
      (_ : FiniteDimensional ℝ P) (b : α → P) (d : P) (F : P × V → E),
      Tendsto b (u : Filter α) (𝓝 d) ∧ AnalyticAt ℝ F (d,0) ∧
        ∀ᶠ z in box u V, p z = F (b z.1,z.2) := by
  obtain ⟨_,P,_,_,_,y,d,F,hy,ht,hF,he⟩ := h
  obtain ⟨b,hb,hq⟩ := pull_tuple (tendsto_fst (g := 𝓝 (0:V)) (f := (u : Filter α))) hy ht
  refine ⟨P,inferInstance,inferInstance,inferInstance,b,d,F,hb,hF,?_⟩
  filter_upwards [he,hq] with z hz hq
  rw [hz,hq]

lemma pack_const (u : Ultrafilter α) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E) : Pack u (fun _ : α × V => A) :=
  Form.const _ tendsto_snd _

lemma pack_var (u : Ultrafilter α) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Pack u (@Prod.snd α V) := Form.coord _ tendsto_snd

lemma pack_scalar (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ha : ∀ᶠ i in u, |a i| ≤ C) : Pack u (fun z : α × V => a z.1) :=
  (fixedSlide u V).scalar ha

lemma pack_param [FiniteDimensional ℝ E] (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {y : α → E} (hy : Tendsto y (u : Filter α) (𝓝 A)) :
    Pack u (fun z : α × V => y z.1) :=
  Form.param tendsto_snd (fun L => (fixedSlide u V).known (L ∘ y)) (hy.comp tendsto_fst)

lemma pack_comp (h : Pack u p) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {v : α × W → V} (hv : Pack u v) (ht : Tendsto v (box u W) (𝓝 0)) :
    Pack u (fun z => p (z.1,v z)) := by
  obtain ⟨P,_,_,_,b,d,F,hb,hF,he⟩ := pack_model h
  have he' : Tendsto (fun z : α × W => (z.1,v z)) (box u W) (box u V) :=
    tendsto_fst.prodMk ht
  exact (((pack_param W hb).prod hv).bind ((hb.comp tendsto_fst).prodMk_nhds ht) hF).congr
    (EventuallyEq.symm (he'.eventually he))

end Tame.Preparation
end STLC3
