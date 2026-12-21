/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlowIndices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

namespace Lens.Model
open PlaneWeight
variable {w : PlaneWeight} {L : ℕ} (A : C.Model w 0 L i)
    {p q : Space} {a b : ℝ}


open Monom PolynomialFlow
variable {J : Individual C i} {Φ : ℝ → Space}

lemma radial_side (hr : AxisChoice.Ready F X) (h : S.Radial V i) (hb : S.Basic)
    (hw : S.Fits w) : A.F₀ = 0 := by
  by_contra hn
  obtain ⟨l,hl⟩ := A.second.face.used 0 hn
  have he : V.δ w i + w.x*l = w.y := by simpa [level] using hl
  have hu : A.F₀ = Taylor.cell (traceAt (C.f i)) l 0 := A.second.face.read l 0 hl
  cases ho : V.order i with
  | none =>
    have hf : (fun x => C.f i (x,0)) =ᶠ[𝓝 0] (fun _ => 0) :=
      (C.axis_zero hr ho).mono fun _ h => h.1
    exact hn (hu.trans ((Taylor.term_congr hf l).trans (Taylor.leading_term (Leading.zero _))))
  | some k =>
    exact hn (hu.trans (Taylor.cell_axis ((C.side_lead hr ho).2.mono (h.side hb hw ho he))))

lemma up_side (hr : AxisChoice.Ready F X) (h : S.Lateral V i) (hb : S.Basic)
    (hw : S.Fits w) : A.U = 0 ∧ A.F₀ = C.side i (V.height i) := by
  refine ⟨?_,A.second.face.axis_value (h.index hb hw) (C.side_lead hr h.1).2⟩
  by_contra hn
  have hd := h.duration hb hw
  exact hn (A.stopped hd (h.slow hb hw (A.axial hd hn).1))

lemma identify {Z : Space → Space}
    (ha : AnalyticOnNhd ℝ Z univ)
    (he : ∀ p : Space, 0 < p.1 → A.limit p = Z p) : ∀ p, A.limit p = Z p := by
  have hb : AnalyticOnNhd ℝ A.limit univ := fun _ _ => A.limit_an (.inl rfl)
  have hf : A.limit =ᶠ[𝓝 ((1,0,0):Space)] Z :=
    (continuousAt_fst.eventually (lt_mem_nhds (zero_lt_one (α := ℝ)))).mono he
  exact fun p => hb.eqOn_of_preconnected_of_eventuallyEq ha isPreconnected_univ
    (mem_univ _) hf (mem_univ p)

lemma linear (hr : AxisChoice.Ready F X) (h : S.Radial V i) (hb : S.Basic)
    (hw : S.Fits w) (hc : A.c = 0) :
    A.Explicit (line (C.U i)) := by
  apply straight
  apply A.identify (fun _ _ => analyticAt_const)
  intro p hp
  have hd := h.index hb hw
  have hu : A.U = C.U i := A.first.face.read 0 0 (by simp [level,hd])
  rw [A.formula (hd.symm ▸ w.positive) (.inl rfl) hp,A.radial_side hr h hb hw,
    hd,w.ratio_x,hu,hc]
  simp

end Lens.Model
end FastSector

end STLC3
