/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TameCompact
public import STLC3.FiniteOrders

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {E H G V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} {K : Base l} {z : ι → α → ℝ}
    {u : α → E} {v : α → H} {a b : ℝ} {f g : α → ℝ}

def coords (z : ι → α → ℝ) (s : Finset ι) (x : α) (i : ↥s) := z i.val x

/-- Only finitely many of the allowed coordinates are used in a
joint analytic expression. -/
def FiniteForm (K : Base l) (z : ι → α → ℝ) (u : α → E) :=
  (∀ i, Tendsto (z i) l (𝓝 0)) ∧ ∃ s : Finset ι, Form K (coords z s) u

namespace FiniteForm

lemma small (hz : ∀ i, Tendsto (z i) l (𝓝 0)) (s : Finset ι) :
    Tendsto (coords z s) l (𝓝 0) :=
  tendsto_pi_nhds.mpr fun i => hz i.val

lemma congr (h : FiniteForm K z u) {u' : α → E} (he : u =ᶠ[l] u') :
    FiniteForm K z u' := by
  obtain ⟨hz,s,hs⟩ := h
  exact ⟨hz,s,hs.congr he⟩

lemma const (K : Base l) (hz : ∀ i, Tendsto (z i) l (𝓝 0)) (e : E) :
    FiniteForm K z (fun _ => e) := ⟨hz,∅,Form.const K (small hz _) e⟩

lemma scalar (hz : ∀ i, Tendsto (z i) l (𝓝 0)) (hf : K.known f) (ht : Tendsto f l (𝓝 a)) :
    FiniteForm K z f := ⟨hz,∅,Form.scalar (small hz _) hf ht⟩

lemma refine {s t : Finset ι} (hz : ∀ i, Tendsto (z i) l (𝓝 0))
    (h : Form K (coords z s) u) (hst : s ⊆ t) : Form K (coords z t) u :=
  h.subst (Form.pi (small hz t) fun i =>
    (Form.coord K (small hz t)).linear (ContinuousLinearMap.proj (⟨i.val,hst i.property⟩ : ↥t)))

lemma coord (K : Base l) (hz : ∀ i, Tendsto (z i) l (𝓝 0)) (i : ι) :
    FiniteForm K z (z i) :=
  ⟨hz,{i},(Form.coord K (small hz {i})).linear
    (ContinuousLinearMap.proj (⟨i,Finset.mem_singleton_self _⟩ : ↥({i} : Finset ι)))⟩

lemma limit (h : FiniteForm K z u) : ∃ a, Tendsto u l (𝓝 a) := by
  obtain ⟨_,_,hs⟩ := h
  exact hs.limit

lemma prod (h : FiniteForm K z u) (h' : FiniteForm K z v) :
    FiniteForm K z (fun x => (u x,v x)) := by
  classical
  obtain ⟨hz,s,hs⟩ := h
  obtain ⟨_,t,ht⟩ := h'
  exact ⟨hz,s ∪ t,(refine hz hs Finset.subset_union_left).prod
    (refine hz ht Finset.subset_union_right)⟩

lemma bind {e : E} {F : E → H} (h : FiniteForm K z u)
    (ht : Tendsto u l (𝓝 e)) (hf : AnalyticAt ℝ F e) :
    FiniteForm K z (fun x => F (u x)) := by
  obtain ⟨hz,s,hs⟩ := h
  exact ⟨hz,s,hs.bind ht hf⟩

lemma mul (h : FiniteForm K z f) (h' : FiniteForm K z g) :
    FiniteForm K z (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := h.limit
  obtain ⟨b,hb⟩ := h'.limit
  exact (h.prod h').bind (F := fun p => p.1*p.2) (ha.prodMk_nhds hb)
    ((analytic_fst _).fun_mul (analytic_snd _))

lemma add (h : FiniteForm K z f) (h' : FiniteForm K z g) :
    FiniteForm K z (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := h.limit
  obtain ⟨b,hb⟩ := h'.limit
  exact (h.prod h').bind (F := fun p => p.1+p.2) (ha.prodMk_nhds hb)
    ((analytic_fst _).fun_add (analytic_snd _))

lemma pi {κ : Type} [Fintype κ] {p : α → κ → ℝ}
    (hz : ∀ i, Tendsto (z i) l (𝓝 0)) (h : ∀ i, FiniteForm K z (fun x => p x i)) :
    FiniteForm K z p := by
  classical
  choose s hs using fun i => (h i).2
  refine ⟨hz,Finset.univ.biUnion s,Form.pi (small hz _) fun i => ?_⟩
  exact refine hz (hs i) fun _ hi => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hi⟩

end FiniteForm
end Tame
end STLC3
