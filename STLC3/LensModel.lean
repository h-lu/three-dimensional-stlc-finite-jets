/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HorizontalFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}

namespace Lens
variable {C : Lens V} {w : PlaneWeight} {t L : ℕ}
open PlaneWeight

structure Model (C : Lens V) (w : PlaneWeight) (t L : ℕ) (i : Label m) where
  a : Polynomial ℝ
  b : Polynomial ℝ
  c : Polynomial ℝ
  u : ℝ × Space → ℝ
  f : ℝ × Space → ℝ
  g : ℝ × Space → ℝ
  basic : w.y ≤ L
  time : t ≤ V.δ w i
  allowed : w.Allows (V.δ w i) L (C.G i)
  first : w.Part t L (V.δ w i) w.x (C.u i) a u
  second : w.Part t L (V.δ w i) w.y (C.f i) b f
  third : w.Part t L (V.δ w i) L (C.g i) c g

lemma model (hr : AxisChoice.Ready F X) (hl : w.y ≤ L) (ht : t ≤ V.δ w i)
    (ht' : t ≤ L) (hh : w.Allows (V.δ w i) L (C.G i)) :
    Nonempty (C.Model w t L i) := by
  have hp := w.ypos.trans_le hl
  obtain ⟨a,u,hu⟩ := expand_space (C.u_an i) (C.axial_bound w i)
    hp (w.sorted.trans hl) ht ht'
  obtain ⟨b,f,hf⟩ := expand_space (C.f_an i) (C.transverse_bound hr w i).1 hp hl ht ht'
  obtain ⟨c,g,hg⟩ := expand_space (C.g_an i) hh hp le_rfl ht ht'
  exact ⟨a,b,c,u,f,g,hl,ht,hh,hu,hf,hg⟩

namespace Model
variable (A : C.Model w t L i) {v : Space}

def U := A.a.coeff 0
def F₀ := A.b.coeff 0
def field (z : ℝ × Space) : Space := (A.u z,A.f z,A.g z)
def limit (v : Space) := A.field (0,v)

lemma degree_le : A.c.natDegree ≤ PlaneWeight.degree (C.G i) :=
  A.third.face.degree_le A.allowed

lemma analytic (hv : Ground t v) : AnalyticAt ℝ A.field (0,v) :=
  (A.first.analytic v hv).prod ((A.second.analytic v hv).prod (A.third.analytic v hv))

lemma limit_an (hv : Ground t v) : AnalyticAt ℝ A.limit v :=
  (A.analytic hv).comp (f := fun x => (0,x)) (analyticAt_const.prod analyticAt_id)

lemma formula (hd : 0 < V.δ w i) (hv : Ground t v) (hx : 0 < v.1) :
    A.limit v = (v.1^(1-w.ratio (V.δ w i)) * A.U,
      v.1^(w.ratio w.y-w.ratio (V.δ w i)) * A.F₀,
      v.1^(w.ratio L-w.ratio (V.δ w i)) * A.c.eval (v.2.1 / v.1^w.ratio w.y)) := by
  rw [limit,field,A.first.horizontal hd w.sorted hv hx,A.second.horizontal hd le_rfl hv hx,
    A.third.vertical (.inl hd) hv hx,w.ratio_x]
  rfl

lemma ground_height (hz : v.2.2 = 0) (hx : 0 < v.1) :
    (A.limit v).2.2 = v.1^(w.ratio L-w.ratio (V.δ w i)) *
      A.c.eval (v.2.1 / v.1^w.ratio w.y) :=
  A.third.vertical (.inr hz) (.inr hz) hx

lemma axial (hd : 0 < V.δ w i) (hu : A.U ≠ 0) :
    V.δ w i = w.x ∧ A.U = C.u i 0 := A.first.face.first hd hu

lemma stopped (hd : 0 < V.δ w i) (hs : X.vertex i 0 = 0) : A.U = 0 := by
  by_contra hn
  exact hn ((A.axial hd hn).2.trans (C.still hs).1)

end Model
end Lens
end FastSector

end STLC3
