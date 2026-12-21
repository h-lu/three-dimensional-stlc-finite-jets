/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StrongRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {l u h a b c w x y z t s k M L : ℝ} {f g : ℝ → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type} {U : Ultrafilter α}

/-- State ordering in each row is time, height, horizontal position.
The fee is a parameter held constant while differentiating. -/
abbrev Point (E : Type) := (E × ℝ) × ℝ

structure Field (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : Point E × ℝ → ℝ
  f : Point E × ℝ → ℝ
  g : Point E × ℝ → ℝ
  fee : E → ℝ
  horizontal : Func a
  time : Func f
  height : Func g
  fixed : Func fee

namespace Field
variable (W : Field E)

def cost (q : Point E) := W.fee q.1.1

def K := ratio W.f W.g W.cost

lemma cost_tame : Func W.cost := W.fixed.comp (Func.fst.comp Func.fst)

lemma K_tame : Func W.K := ratio_tame W.time W.height W.cost_tame

def lists (C : Point E → ℝ) : Fin 5 → Point E → ℝ :=
  ![C,fun z => W.K (z,C z),fun z => W.f (z,C z),fun z => W.a (z,C z),
    fun z => rowDeriv W.K (z,C z)]

lemma lists_tame {C : Point E → ℝ} (h : Func C) : ∀ i, Func (W.lists C i) := by
  have hc := Func.id.prod h
  refine Fin.cases h (Fin.cases (W.K_tame.comp hc) (Fin.cases (W.time.comp hc)
    (Fin.cases (W.horizontal.comp hc) (Fin.cases ((row_deriv_tame W.K_tame).comp hc)
      (fun i => Fin.elim0 i)))))

def At (p : Point E) (h l u : ℝ) :=
  Bracket (slice W.f p) (slice W.g p) (W.cost p) h l u

def Good (p : Point E) (h l u y : ℝ) := CriticalAt W.f W.g W.cost p h l u y

lemma choose_positions : ∃ s : Finset (Point E → ℝ), (∀ C ∈ s, Func C) ∧
    ∀ p h l u, W.At p h l u → ∃ C ∈ s, W.Good p h l u (C p) :=
  critical_positions W.time W.height W.cost_tame

variable {p : α × ℝ → E} {H L R S : α → ℝ × ℝ → ℝ}
def heightAt (p : α × ℝ → E) (H : α → ℝ × ℝ → ℝ) (i : α) (z : ℝ × ℝ) :
    Point E := ((p (i,z.2),z.1),H i z)

lemma height_tame (hp : ∀ i, Func (fun r => p (i,r)))
    (hH : ∀ i, Func (H i)) (i : α) : Func (heightAt p H i) :=
  (((hp i).comp Func.snd).prod Func.fst).prod (hH i)

theorem choose (hp : ∀ i, Func (fun r => p (i,r))) (hH : ∀ i, Func (H i))
    (hs : ∀ i, Func (S i)) (hl : ∀ i, Func (L i)) (hr : ∀ i, Func (R i))
    (he : ∀ᶠ i in U, ∀ᶠ z in tower tiny tiny,
      W.At (heightAt p H i z) (S i z) (L i z) (R i z)) :
    ∃ C : Point E → ℝ, Func C ∧ OnCurves (Centres U) tiny (fun z =>
      let q := heightAt p H z.1.1.1 (z.1.1.2+z.2,z.1.2)
      W.Good q (localize S z) (localize L z) (localize R z) (C q)) := by
  obtain ⟨s,hf,hc⟩ := W.choose_positions
  let P := fun (C : ↥s) i z => W.Good (heightAt p H i z) (S i z)
    (L i z) (R i z) (C.val (heightAt p H i z))
  have ht (C : ↥s) i : Rel (P C i) := by
    have ha := height_tame hp hH i
    exact critical_tame W.time W.height W.cost_tame ha (hs i) (hl i) (hr i)
      ((hf _ C.property).comp ha)
  obtain ⟨C,hC⟩ := fixed_branch (u := U) ht (he.mono fun _ hi => hi.mono fun _ hz => by
    obtain ⟨C,hC,hh⟩ := hc _ _ _ _ hz
    exact ⟨⟨C,hC⟩,hh⟩)
  exact ⟨_,hf _ C.property,hC⟩

end Field
end Comparison
end STLC3
