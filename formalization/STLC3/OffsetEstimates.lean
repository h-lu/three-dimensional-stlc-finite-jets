/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale
variable {Ω : Type} {U : Ultrafilter Ω}

namespace Site
variable {A : Site U} {V W K : Ω → Jet} {H L : Ω → Hess} {j : Ω → State}
    {w r : Ω → ℝ} {x y z₀ M N D : Value U} {k : ℕ}

namespace Offset
variable (h : A.Offset V r)
include h


lemma time (ht : along U r ≲ₐ M) : (A.move V r).a V-A.a V ≲ₐ M*A.a V := by
  have he := (ht.mul_bound h.bound).mul h.change.close.1
  have hk : (A.move V r).a V-A.a V = -(along U r*A.b V*(A.move V r).a V) := by
    rw [h.actual]
    have hn := h.pos_factor.ne'
    field_simp
    ring
  rw [hk,Dominated.neg_left]
  exact he

lemma value (g : (A.move V r).Marked V) :
    A.F V - (A.move V r).a V*A.S V ≲ₐ |A.P| + A.ξ := by
  have he := g.value
  rw [G_def g.moving,h.S] at he
  exact he

lemma ref (ha : A.a V = 1) (hb : A.b V = 0) : (A.move V r).a V = 1 := by
  rw [h.actual,ha,hb]
  simp

lemma pay : A.ξ/(A.move V r).a V ≲ₐ A.ξ/A.a V := by
  rw [h.actual,div_div_eq_mul_div]
  exact ((same _).mul_bound ((same 1).add h.small.weak)).right _

lemma flow (g : (A.move V r).Marked V) (hm : A.Motion V H L w) (hl : mag U L ≲ₐ 1)
    (hk : mag U (fun i => (A.next V H L i).D) ≲ₐ 1) :
    A.dotS V H L w ≲ₐ
      |A.S V| + (|A.σ*A.F (A.next V H L)| + A.ξ/A.a V + |A.P|)/A.σ := by
  rw [h.derivative hm]
  have he := g.flow (H := H) hl hk
  rw [h.S] at he
  have hi := abs_nonneg (A.σ*A.F (A.next V H L))
  have hx := div_nonneg (show 0 < A.ξ from g.pos).le h.pos.le
  have hj := add_nonneg hi hx
  have hp := abs_nonneg A.P
  have hz := div_nonneg (add_nonneg hj hp) (show 0 < A.σ from g.lower).le
  apply he.take (Scale.first (abs_nonneg (A.S V)) hz)
  apply Dominated.trans _ (last (abs_nonneg (A.S V)) hz)
  exact ((((Scale.first hi hx).add (h.pay.trans (last hi hx))).trans
    (Scale.first hj hp)).add (last hj hp)).right _

lemma shift (g : (A.move V r).Marked V) (l : (A.move V r).Level K x)
    (hd : A.eD K ≲ₐ 1) :
    x*A.pair V K - (A.move V r).a V/A.σ*(A.σ*x*A.F K) ≲ₐ
      |x*A.val K| + A.a V/A.σ*(A.σ*|A.S V|+|A.P|) + A.ξ/A.σ := by
  have he := g.shift l hd
  rw [h.S] at he
  have hs : 0 < A.σ := g.lower
  have hx : 0 < A.ξ := g.pos
  have hn := abs_nonneg (x*A.val K)
  have hb := mul_nonneg (div_nonneg h.pos.le hs.le)
    (add_nonneg (mul_nonneg hs.le (abs_nonneg (A.S V))) (abs_nonneg A.P))
  have hp := div_nonneg hx.le hs.le
  apply he.take _ (last (add_nonneg hn hb) hp)
  apply Dominated.trans _ (Scale.first (add_nonneg hn hb) hp)
  exact (Scale.first hn hb).add
    (((h.change.close.1.right A.σ).mul_right _).trans (last hn hb))

omit h in
lemma normalized (g : (A.normalizeMove V r).Free D) (v : (A.normalizeMove V r).Light V D)
    (hv : A.val V ≲ₐ A.charge D) (l : (A.normalizeMove V r).Level K x)
    (hd : A.eD K ≲ₐ D) :
    x*(A.pair V K + A.eD V*A.val K) - (A.move V r).a V/A.σ*(A.σ*x*A.F K) ≲ₐ
      |x*A.val K| + |A.F V| + A.gap D/A.σ :=
  g.shift v hv l hd

end Offset
end Site
end Transport
end STLC3
