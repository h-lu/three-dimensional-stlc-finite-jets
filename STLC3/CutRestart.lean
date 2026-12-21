/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WeightedGap
public import STLC3.AvoidOrigin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open STLC3.System
variable {m : ℕ} {X : System m} {F : Frame} {a c t δ : ℝ} {B : X.Region}
    {b : ℝ≥0} {M N : System.Move} {n k : ℕ} {S U : Set (State × ℝ)}
    {x y : State} {p : Plane} {s r : State × ℝ} {w u v : Plan m}
    {D : PriceData X} {J : PriceData X.opposite}

variable {γ : ℝ → Plane} {C η ε l α q : ℝ} {j : Label m}

/-- Positive half of an analytic regular plane arc, in fixed coordinates. -/
structure RegularCut (γ : ℝ → Plane) : Prop where
  analytic : AnalyticAt ℝ γ 0
  zero : γ 0 = 0
  regular : deriv γ 0 ≠ 0

/-- Bounds on height lost upon hitting the cut. The first time
argument of the move is the true prefix time, the second is the
ambient budget needed to include the initial source. -/
def Frame.RestartCut (F : Frame) (C t η : ℝ) (γ : ℝ → Plane) (S : Set (State × ℝ))
    (M : Move) :=
  ∀ q ∈ Icc 0 η, ∃ r ∈ S, F.P r.1 = γ q ∧
  ∀ s ∈ S, ∀ u ∈ Icc 0 t, ∀ x, M (u,s.1,x) → M (t,s.1,x) → F.P x = γ q →
    F.Z r.1 - F.Z x ≤ C*u*s.2

lemma Frame.RestartCut.avoid (h : F.RestartCut C D.T η γ D.S M) (hl : 0 < l)
    (hm : M.Lists X n) (hn : D.L.length ≤ n) (hw : D.Optimal F b l p s w)
    (he : 2*C*s.2 ≤ l) (hs : F.restartRate b D.B*w.time < 1)
    (g : w.Slice X s.1 u v) (ht : 0 < u.time) (hq : q ∈ Icc 0 η) :
    F.P (u.finish X s.1) ≠ γ q := by
  intro hp
  obtain ⟨r,hr,hp',hh⟩ := h _ hq
  have hn' := g.length.trans (show w.length ≤ n by simpa [← hw.layout,Plan.layout] using hn)
  have hu := g.time_le.trans hw.time
  have hx := hh _ hw.source _ ⟨ht.le,hu⟩ _
    (hm.apply hw.source g.before hn' le_rfl hu) (hm.apply hw.source g.before hn' hu le_rfl) hp
  have hy := hw.shortfall g hr hl hs ht (hp.trans hp'.symm)
  linarith only [hx,hy,mul_le_mul_of_nonneg_right he ht.le]

lemma SmallCost.low_weight (h : SmallCost F D b p l α ε s w) (hα : 0 < α)
    (hC : 0 ≤ C) (he : 2*C*ε ≤ α) (hl : 0 ≤ l) : 2*C*s.2 ≤ l := by
  have hx := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (norm_nonneg (p-F.P (w.finish X s.1)))) hα.le).trans h.distance.le
  apply le_of_mul_le_mul_left _ hα
  calc
    α * (2*C*s.2) = 2*C*(α*s.2) := by ring
    _ ≤ 2*C*(ε*l) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 2*C*ε*l := by ring
    _ ≤ α*l := mul_le_mul_of_nonneg_right he hl

lemma Frame.RestartCut.avoid_small (h : F.RestartCut C D.T η γ D.S M) (hα : 0 < α)
    (hm : M.Lists X n) (hn : D.L.length ≤ n) (hC : 0 ≤ C) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {p l s w}, 0 < l → SmallCost F D b p l α ε s w →
      ∀ {u v}, w.Slice X s.1 u v → 0 < u.time → ∀ q ∈ Icc 0 η,
        F.P (u.finish X s.1) ≠ γ q := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [(ht.const_mul (2*C)).eventually_le_const (by simpa using hα : 2*C*0 < α),
    (ht.const_mul (F.restartRate b D.B)).eventually_lt_const
      (by simp : F.restartRate b D.B*0 < 1)] with ε he hδ p l s w hl hw u v h' hu q hq
  have hs := (mul_le_mul_of_nonneg_left hw.time.le (F.restartRate_nonneg b D.B)).trans_lt hδ
  exact h.avoid hl hm hn hw.optimal (hw.low_weight hα hC he hl.le) hs h' hu hq

namespace System.Study.Lifts
variable {A : Study} {H : A.Lifts} {Y : ℝ → Set State}

lemma Safe.restart (h : H.Safe t) (hm : H.Launch Y M t) :
    A.frame.RestartCut H.C t t (fun q => q • A.dir) (H.starts Y t) M := by
  intro q hq
  refine ⟨_,H.start_point Y hq,H.plane_point q,?_⟩
  intro s hs u hu x hx hx' hp
  have hh := h.meeting hm hu hs hx hx' hq
  rw [Frame.gain,hp,H.plane_point,sub_self,norm_zero,mul_zero,sub_zero] at hh
  exact hh
end System.Study.Lifts

end STLC3
