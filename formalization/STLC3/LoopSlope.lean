/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LoopStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

variable {M : Move} {K L δ γ s : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T P Q Z W B D J : E → ℝ}

lemma Link.rel (A : Study) (hm : Rel M.upto) (ht : Func T) (hp : Func P)
    (hz : Func Z) (hq : Func Q) (hw : Func W) :
    Rel fun x => A.Link M (T x) (P x) (Z x) (Q x) (W x) :=
  hm.comp (ht.prod ((A.ray_func.comp (hp.prod hz)).prod (A.ray_func.comp (hq.prod hw))))

lemma Support.rel (A : Study) (hm : Rel M.upto) (ht : Func T) (hp : Func P)
    (hz : Func Z) (ha : Func J) (hb : Func B) (hd : Func D) :
    Rel fun x => A.Support M (T x) (P x) (Z x) (J x) (B x) (D x) := by
  have p := Func.fst (E := E) (F := ℝ × ℝ × ℝ)
  have y := Func.snd (E := E) (F := ℝ × ℝ × ℝ)
  have u := Func.fst.comp y
  have v := Func.fst.comp (Func.snd.comp y)
  have h := Func.snd.comp (Func.snd.comp y)
  have r := hp.comp p
  have q := r.add u
  have z := (hz.comp p).add v
  have e := (u.abs.add v.abs).add h.abs
  have i := Func.fst (E := E × ℝ × ℝ × ℝ) (F := ℝ)
  have w := Func.snd (E := E × ℝ × ℝ × ℝ) (F := ℝ)
  have hh := Link.rel A hm ((ht.comp p).comp i) (q.comp i) (z.comp i) ((q.add h).comp i) w
  have he := ((r.comp i).mul (w.sub ((z.add ((ha.comp p).mul h)).comp i)).abs).le
    (((hb.comp p).mul (e.pow 2)).comp i)
  have h₁ := ((e.le (hd.comp p)).imp (hh.and he).ex).univ
  refine (((Func.const 0).lt hb).and (((Func.const 0).lt hd).and
    ((ha.abs.le hb).and h₁))).congr ?_
  intro x
  constructor
  · rintro ⟨hb,hd,hb',he⟩
    exact ⟨hb,hd,hb',fun u v h => he (u,v,h)⟩
  · intro h
    exact ⟨h.pos,h.small,h.bound,fun y => h.step y.1 y.2.1 y.2.2⟩

end

def slope (A : Study) (M : Move) (t : ℝ) (x : ℝ × ℝ) :=
  sSup {a | ∃ K δ, A.Support M t x.1 x.2 a K δ}

lemma slope_func (A : Study) (hm : Rel M.upto) (t : ℝ) : Func (A.slope M t) := by
  have p := Func.fst (E := ((ℝ × ℝ) × ℝ) × ℝ) (F := ℝ)
  have d := Func.snd (E := ((ℝ × ℝ) × ℝ) × ℝ) (F := ℝ)
  have b := Func.fst.comp p
  have y := Func.fst.comp b
  exact (Support.rel A hm (Func.const t) (Func.fst.comp y) (Func.snd.comp y)
    (Func.snd.comp b) (Func.snd.comp p) d).ex.ex.sup

lemma Support.eq_slope (h : A.Support M s r z a K δ) (hr : 0 < r)
    (hs : A.Safe M t r z) (ht : s ≤ t) : a = A.slope M t (r,z) := by
  have he : {b | ∃ L γ, A.Support M t r z b L γ} = {a} := by
    ext b
    constructor
    · rintro ⟨L,γ,hb⟩
      exact hb.unique (h.mono ht le_rfl) hr hs
    · rintro (rfl : b = a)
      exact ⟨_,_,h.mono ht le_rfl⟩
  unfold slope
  rw [he,csSup_singleton]


end Study
end System
end STLC3
