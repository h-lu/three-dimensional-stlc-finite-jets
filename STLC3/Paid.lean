/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Bid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame Times
variable {m n : ℕ} {X Y : System m} {F : Frame} {b : ℝ≥0} {i : Fin n → Label m}
    {j : Label m} {l η ε k : ℝ} {t ρ σ : Times n} {s : State × ℝ}
    {x : Plane} {L : Plane →L[ℝ] ℝ} {P : Depot X} {Q : Depot Y}
namespace Depot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The chosen slot prices are multipliers of l. The total cost below
is measured in multiples of this base price. -/
def Paid (P : Depot X) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m) (k ε : ℝ)
    (q : Query n) (o : Choice n) :=
  (∀ r, 1 ≤ q.1 r) ∧ P.Winner F b i q o ∧ charge q.1 o.2 < ε ∧
    k * (‖q.2.2-F.P (result i X o)‖ + o.1.2) < ε*q.2.1

lemma paid_iff (h : ∀ r, 1 ≤ ρ r) :
    P.Paid F b i k ε (ρ,l,x) (s,t) ↔
      SmallCost F (P.assign i ρ h) b x l k ε s (plan i ρ t) := by
  simp only [Paid,winner_iff h,result,charge]
  exact ⟨fun ⟨_,hw,hc,hd⟩ =>
    ⟨hw,by rwa [Times.cost],by rwa [Times.finish]⟩,
    fun hu => ⟨h,hu.optimal,by rw [← Times.cost (i := i)]; exact hu.cost,
      by rw [← Times.finish (ρ := ρ)]; exact hu.distance⟩⟩

lemma paid_rel (P : Depot X) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m) (k : ℝ)
    {e : E → ℝ} {q : E → Query n} {o : E → Choice n} (he : Func e)
    (hq : Func q) (ho : Func o) :
    Rel (fun z => P.Paid F b i k (e z) (q z) (o z)) := by
  obtain ⟨G,hG,hg⟩ := P.outcome i
  have ha := Func.fst.comp hq
  have hd := Func.snd.comp hq
  have hr := Rel.all (fun r => (Func.const (1:ℝ)).le (ha.coord r))
  have hw := (P.winner_rel F b i).comp (hq.prod ho)
  have hc := Func.sum (fun r => (ha.coord r).mul ((Func.snd.comp ho).coord r))
  have ht := ((Func.snd.comp hd).sub ((Func.linear F.P).comp (hG.comp ho))).norm
  have hs := (Func.const k).mul (ht.add (Func.snd.comp (Func.fst.comp ho)))
  apply (hr.and (hw.and ((hc.lt he).and (hs.lt (he.mul (Func.fst.comp hd)))))).congr
  intro z
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  rw [hg _ h.1]
  rfl

lemma Paid.raise {q : Query n} {o : Choice n} (h : P.Paid F b i k η q o) (hp : 0 < q.2.1)
    (he : η ≤ ε) : P.Paid F b i k ε q o :=
  ⟨h.1,h.2.1,h.2.2.1.trans_le he,h.2.2.2.trans_le (mul_le_mul_of_nonneg_right he hp.le)⟩

def vertexRadius (X : System m) (j : Label m) : ℝ :=
  (Metric.nhds_basis_closedBall.mem_iff.mp
    (show AnalyticAt ℝ (X.vertex j) 0 from X.velocity_analytic _).eventually_analyticAt).choose

lemma vertexRadius_spec (X : System m) (j : Label m) : 0 < vertexRadius X j ∧
    ∀ z ∈ closedBall (0:State) (vertexRadius X j), AnalyticAt ℝ (X.vertex j) z :=
  (Metric.nhds_basis_closedBall.mem_iff.mp
    (show AnalyticAt ℝ (X.vertex j) 0 from X.velocity_analytic _).eventually_analyticAt).choose_spec

def Deficit (F : Frame) (X : System m) (j : Label m) (ρ : Times n)
    (l ε : ℝ) (q : State) (L : Plane →L[ℝ] ℝ) :=
  q ∈ closedBall 0 (vertexRadius X j) ∧
    l < ε * -(F.normal L (X.vertex j q)) ∧
    ∀ r, l * ρ r < ε * -(F.normal L (X.vertex j q))

lemma deficit_rel (F : Frame) (X : System m) (j : Label m) {ρ : E → Times n}
    {l ε : E → ℝ} {q : E → State} {L : E → Plane →L[ℝ] ℝ}
    (hr : Func ρ) (hl : Func l) (he : Func ε) (hq : Func q) (hL : Func L) :
    Rel (fun z => Deficit F X j (ρ z) (l z) (ε z) (q z) (L z)) := by
  obtain ⟨V,hV,hv⟩ := near_compact (isCompact_closedBall _ _) (vertexRadius_spec X j).2
  have h := hV.comp hq
  have hn := he.mul (((Func.linear F.Z).comp h).sub
    (hL.clm ((Func.linear F.P).comp h))).neg
  apply (((Rel.closedBall 0 (vertexRadius X j)).comp hq).and
    ((hl.lt hn).and (Rel.all fun r => (hl.mul (hr.coord r)).lt hn))).congr
  intro z
  refine and_congr_right fun h => ?_
  rw [(hv _ h).self_of_nhds]
  rfl

lemma Deficit.raise {q : State} (h : Deficit F X j ρ l η q L)
    (hl : 0 < l) (ha : 0 < η) (he : η ≤ ε) : Deficit F X j ρ l ε q L := by
  have hd := pos_of_mul_pos_right (hl.trans h.2.1) ha.le
  have hh := mul_le_mul_of_nonneg_right he hd.le
  exact ⟨h.1,h.2.1.trans_le hh,fun r => (h.2.2 r).trans_le hh⟩

end Depot
end STLC3
