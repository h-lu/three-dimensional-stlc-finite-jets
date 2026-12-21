/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledFlow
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

variable {r w : α × V × E → E} {U Z : α × E → E}

namespace Shift
variable {t : α → V} {a : α × E → E}

omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
lemma fixedTime (ht : Tendsto t (u : Filter α) (𝓝 0)) :
    Tendsto (fun z : α × E => (z.1,t z.1,z.2)) (box u E) (box u (V × E)) :=
  box_lift ((ht.comp tendsto_fst).prodMk_nhds tendsto_snd)

omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
lemma atTime (ht : Tendsto t (u : Filter α) (𝓝 0)) :
    Tendsto (fun i => (i,t i,(0:E))) (u : Filter α) (box u (V × E)) :=
  (fixedTime ht).comp (box_zero u E)

lemma stationary (u : Ultrafilter α) (V E : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Shift u (fun z : α × V × E => z.2.2) :=
  ⟨pack_snd u V E,Eventually.of_forall fun _ => rfl⟩

variable {g : α × ℝ × E → E}

def next (r : α × V × E → E) (g : α × ℝ × E → E) (L : V →L[ℝ] ℝ)
    (z : α × V × E) := g (z.1,L z.2.1,r z)

lemma append (hr : Shift u r) (hg : Shift u g) (L : V →L[ℝ] ℝ) :
    Shift u (next r g L) := by
  have hL := (pack_fst u V E).linear L
  have ht := pack_input hL (Eventually.of_forall fun _ => map_zero L)
  refine ⟨pack_comp hg.pack (hL.prod hr.pack) (ht.prodMk_nhds hr.small),?_⟩
  filter_upwards [hr.initial,hg.initial] with z hz he
  rw [next,hz,map_zero,he]

variable [CompleteSpace E]

lemma pull_limit (hr : Shift u r) (hU : Pack u U) (ht : Tendsto t (u : Filter α) (𝓝 0))
    (h₀ : Tendsto (fun i => U (i,0)) (u : Filter α) (𝓝 A)) :
    Tendsto (fun i => pull r U (i,t i,0)) (u : Filter α) (𝓝 A) := by
  have he := (box_zero u E).eventually (hr.pull_zero U)
  exact (pack_limit (hr.pull_pack hU) (h₀.congr' (EventuallyEq.symm he))).comp (atTime ht)

lemma pull_deriv (hr : Shift u r) (hU : Pack u U) (ht : Tendsto t (u : Filter α) (𝓝 0))
    {L : E →L[ℝ] E}
    (h₀ : Tendsto (fun i => fderiv ℝ (fun x => U (i,x)) 0) (u : Filter α) (𝓝 L)) :
    Tendsto (fun i => fderiv ℝ (fun x => pull r U (i,t i,x)) 0) (u : Filter α) (𝓝 L) := by
  have he := (box_zero u E).eventually (box_local (hr.pull_zero U))
  have hs : Tendsto (fun i => spatial (pull r U) (i,0)) (u : Filter α) (𝓝 L) := by
    refine h₀.congr' (EventuallyEq.symm ?_)
    filter_upwards [he] with i hi
    exact EventuallyEq.fderiv_eq (f₁ := fun x => pull r U (i,0,x))
      (f := fun x => U (i,x)) hi
  exact (pack_limit (pack_spatial (hr.pull_pack hU)) hs).comp (atTime ht)

end Shift
end Tame.Preparation
end STLC3
