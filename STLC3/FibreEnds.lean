/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FibreDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : E × ℝ → Prop} {f : E × ℝ → ℝ}

lemma Rel.eventual (h : Rel P) : Rel (fun x => ∀ᶠ s in 𝓝[>] (0:ℝ), P (x,s)) := by
  apply h.tail.ex.congr
  intro x
  rw [Filter.eventually_iff,mem_nhdsGT_iff_exists_Ioo_subset]
  exact ⟨fun ⟨d,hd,he⟩ => ⟨d,hd,fun _ hs => he _ hs.1 hs.2⟩,
    fun ⟨d,hd,he⟩ => ⟨d,hd,fun _ hx hy => he ⟨hx,hy⟩⟩⟩

lemma Func.pos_limit (h : Func f) :
    Rel (fun z : E × ℝ => Tendsto (fun s => f (z.1,s)) (𝓝[>] 0) (𝓝 z.2)) := by
  have v := Func.fst (E := (E × ℝ) × ℝ) (F := ℝ)
  have x := Func.fst.comp (Func.fst.comp v)
  have y := Func.snd.comp (Func.fst.comp v)
  have r := Func.snd.comp v
  have he := (((h.comp (x.prod Func.snd)).sub y).abs.lt r).eventual
  apply (((Func.const 0).lt Func.snd).imp he).univ.congr
  intro z
  simp only [Metric.tendsto_nhds,Real.dist_eq]

def edgeValue (f : E × ℝ → ℝ) (x : E) :=
  sSup {z | Tendsto (fun s => f (x,s)) (𝓝[>] 0) (𝓝 z)}

lemma Func.edgeValue (h : Func f) : Func (Tame.edgeValue f) := h.pos_limit.sup

lemma Func.edge {l u : ℝ} (h : Func f) (x : E)
    (hm : ∀ᶠ s in 𝓝[>] (0:ℝ), f (x,s) ∈ Icc l u) :
    Tame.edgeValue f x ∈ Icc l u ∧ Tendsto (fun s => f (x,s)) (𝓝[>] 0) (𝓝 (Tame.edgeValue f x)) := by
  obtain ⟨v,hv,ht⟩ := one_limit (h one ((one.tuple_const x).prod regular.point)) isCompact_Icc hm
  have he : Tame.edgeValue f x = v := by
    unfold Tame.edgeValue
    rw [show {z | Tendsto (fun s => f (x,s)) (𝓝[>] 0) (𝓝 z)} = {v} from
      Set.ext fun z => ⟨fun hz => tendsto_nhds_unique hz ht,fun hz =>
        (show z = v from hz).symm ▸ ht⟩,csSup_singleton]
  rw [he]
  exact ⟨hv,ht⟩

end Tame
end STLC3
