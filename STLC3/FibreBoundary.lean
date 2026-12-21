/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ParameterLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Sturm

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open FibreTest

def compress (r : ℝ) := r/(1+|r|)

lemma compress_mem (r : ℝ) : compress r ∈ Ioo (-1:ℝ) 1 := by
  have hp : 0 < 1+|r| := by positivity
  rw [compress,mem_Ioo,← abs_lt,abs_div,abs_of_pos hp]
  exact (div_lt_one hp).mpr (by linarith)

lemma expand_compress (r : ℝ) : expand (compress r) = r := by
  have hp : 0 < 1+|r| := by positivity
  rw [expand,compress,abs_div,abs_of_pos hp,show 1 - |r|/(1+|r|) = 1/(1+|r|) by field_simp; ring]
  field_simp

lemma continuous_compress : Continuous compress :=
  continuous_id.div (continuous_const.add continuous_id.abs) (fun r => by
    change 1+|r| ≠ (0:ℝ)
    positivity)

lemma expand_func : Func expand :=
  Func.id.div ((Func.const 1).sub Func.id.abs)

lemma fixed_not_frontier {P : ℝ → Prop} {r : ℝ} (hh : Fixed (𝓝 r) P) :
    r ∉ frontier {y | P y} := by
  obtain ⟨b,hb⟩ := hh
  rintro ⟨hc,hi⟩
  obtain ⟨y,hy,he⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually hb).exists
  exact hi (mem_interior_iff_mem_nhds.mpr (hb.mono fun _ hx => hx.mpr (he.mp hy)))

namespace Rel
variable {P : E × ℝ → Prop} {u : Ultrafilter (E × ℝ)}

lemma fibre_open (h : Rel P) {l : Filter E} {K : Base l} (hk : K.Tuple id)
    (hu : OpenCut K u) : ∀ᶠ z : E × ℝ in u, Fixed (𝓝 z.2) (fun y => P (z.1,y)) := by
  obtain ⟨L,hL,ht⟩ := hu.cut.extend
  obtain ⟨b,hb⟩ := h L ((show L.Tuple Prod.fst from
    fun M => hL (K.pull_known hu.proj (hk M))).prod (L.tuple_scalar ht))
  obtain ⟨a,c,_,_,ha,hh⟩ := hb
  filter_upwards [ha,hu.fst.eventually hh] with z hz hz'
  refine ⟨b,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hz] with r hr
  exact hz' r hr

lemma boundary_graph (h : Rel P) (u : Ultrafilter (E × ℝ)) :
    ∃ f : E → ℝ, ∀ᶠ z : E × ℝ in u,
      z.2 ∈ frontier {r | P (z.1,r)} → z.2 = f z.1 := by
  by_cases hh : ∃ f : E → ℝ, ∀ᶠ z : E × ℝ in u, z.2 = f z.1
  · obtain ⟨f,hf⟩ := hh
    exact ⟨f,hf.mono fun _ hx _ => hx⟩
  let w := u.map (fun z => (z.1,compress z.2))
  let K := Base.total (w.map Prod.fst)
  have hc : OpenCut K w := by
    constructor
    · rw [Ultrafilter.coe_map]
      exact tendsto_map
    · unfold w
      rw [Ultrafilter.coe_map,eventually_map]
      exact Eventually.of_forall (fun z : E × ℝ => compress_mem z.2)
    intro a _
    rw [show w = u.map (fun z => (z.1,compress z.2)) from rfl,
      Ultrafilter.coe_map,eventually_map]
    apply Ultrafilter.eventually_not.mpr
    intro he
    exact hh ⟨expand ∘ a,he.mono fun z hz => by
      change compress z.2 = a z.1 at hz
      rw [Function.comp_apply,← hz,expand_compress]⟩
  have ho := (h.comp (Func.fst.prod (expand_func.comp Func.snd))).fibre_open
    (K := K) (fun _ => trivial) hc
  unfold w at ho
  rw [Ultrafilter.coe_map,eventually_map] at ho
  refine ⟨fun _ => 0,?_⟩
  filter_upwards [ho] with z hz hh'
  obtain ⟨b,hb⟩ := hz
  apply False.elim
  apply fixed_not_frontier (P := fun r => P (z.1,r)) _ hh'
  exact ⟨b,((continuous_compress.tendsto z.2).eventually hb).mono fun _ hx => by
    simpa only [expand_compress] using hx⟩


/-- Uniform finiteness of the boundary of a one-dimensional fibre,
including unbounded fibres. -/
theorem uniform_boundary (h : Rel P) : ∃ n : ℕ, ∀ x, (frontier {r | P (x,r)}).encard ≤ n := by
  obtain ⟨s,hs⟩ := finite_witness (P := fun (f : E → ℝ) (z : E × ℝ) =>
    z.2 ∈ frontier {r | P (z.1,r)} → z.2 = f z.1) h.boundary_graph
  refine ⟨s.card,fun x => ?_⟩
  have ht : frontier {r | P (x,r)} ⊆ (fun f => f x) '' (s : Set (E → ℝ)) := by
    intro r hr
    obtain ⟨f,hf,he⟩ := hs (x,r)
    exact ⟨f,hf,(he hr).symm⟩
  exact (Set.encard_mono ht).trans ((Set.encard_image_le _ _).trans_eq
    (Set.encard_coe_eq_coe_finsetCard _))
end Rel
end Tame
end STLC3
