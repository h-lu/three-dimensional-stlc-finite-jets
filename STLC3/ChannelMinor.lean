/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OuterPositions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

open Turn

def minor (Q : ℝ → State) (V : Field) (s : ℝ) :=
  radial (D.Y.T ∘ Q) s * D.vertical V (Q s) -
    radial (D.Y.Z ∘ Q) s * D.axial V (Q s)

def wall : Space →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (basis 0) +
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (basis 1)

lemma wall_det (w v : Space) :
    det (wall w) (wall v) = w.1*v.2.2-w.2.2*v.1 := by
  simp [wall,det,basis]

def side (q : State) : Projector := wall.comp (fderiv ℝ D.Y.read q)

lemma side_limit : ContinuousAt D.side 0 :=
  continuousAt_const.clm_comp D.Y.analytic.fderiv.continuousAt

lemma side_eval : ∀ᶠ p in 𝓝 (0:State), ∀ v,
    D.side p v = wall (fderiv ℝ D.Y.T p v,fderiv ℝ D.Y.A p v,fderiv ℝ D.Y.Z p v) := by
  filter_upwards [D.Y.time.eventually_analyticAt,D.Y.axis.eventually_analyticAt,
    D.Y.height.eventually_analyticAt] with p ht ha hz v
  have hh := ht.differentiableAt.hasFDerivAt.prodMk
    (ha.differentiableAt.hasFDerivAt.prodMk hz.differentiableAt.hasFDerivAt)
  change HasFDerivAt D.Y.read _ p at hh
  rw [side,hh.fderiv]
  rfl

lemma side_minor (h : AnalyticAt ℝ Q 0) (hz : Q 0 = 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ V : Field, det (D.side (Q s) (radial Q s))
      (D.side (Q s) (V (Q s))) = D.minor Q V s := by
  have ht := h.continuousAt.tendsto
  rw [hz] at ht
  filter_upwards [ht.eventually D.side_eval,Twin.chain h hz D.Y.time,
    Twin.chain h hz D.Y.height] with s he hh ha V
  rw [he,he,wall_det,hh,ha]
  rfl

end Channel
end MonotoneChart

namespace Turn

def expense (F : Frame) (C : ℝ) (p : Axis × Projector) :=
  |jac (Turn.restrict F p.1 p.2)| + overhead F p.1 p.2 * C

lemma expense_cont (F : Frame) (C : ℝ) : Continuous (expense F C) :=
  (jac_cont.comp (restrict_cont F)).abs.add ((overhead_cont F).mul continuous_const)

lemma expense_bound {F : Frame} {C : ℝ} {n : Axis} {p q : State} (L : Projector)
    (hn : n (F.point 0 1) = 1)
    (hc : cost F n p q ≤ C*|det (F.P p) (F.P q)|) :
    |det (L p) (L q)| ≤ expense F C (n,L)*|det (F.P p) (F.P q)| := by
  have he := (det_error hn L p q).trans
    (mul_le_mul_of_nonneg_left hc (overhead_nonneg _ _ _))
  have ht := abs_sub_abs_le_abs_sub (det (L p) (L q))
    (jac (Turn.restrict F n L)*det (F.P p) (F.P q))
  rw [abs_mul] at ht
  unfold expense
  dsimp only
  linarith

end Turn

namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {f j} {l r : Label m} {w : f.Visit} {u v : Input m} {V W : Field}
open MonotoneChart Tame.Radius

variable (L : Channel F X l) {C : ℝ}

namespace Visit
lemma Negative.minor_bound (hn : w.Negative V) (A : RadialArc w.plane)
    (h : f.Realizes P Q b c) (hv : AnalyticAt ℝ V 0)
    (hc : 0 < C) (ht : w.Transverse V C) :
    ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ),
      |L.minor w.raised V s| ≤ M * |L.jacobian w.raised V s| := by
  have ha := hn.channel L A h hv hc ht
  have hu := (w.normal_analytic.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).prodMk_nhds (L.side_limit.tendsto.comp w.raised_limit)
  let d := expense F C (w.normal 0,L.side 0)
  let m := |d|+1
  have hd : d < m := (le_abs_self d).trans_lt (lt_add_one _)
  have he := ((expense_cont F C).continuousAt.tendsto.comp hu).eventually_le_const hd
  refine ⟨m*(2/|Turn.area F (L.proj 0)|),?_⟩
  filter_upwards [ha,hn.lift_cost h hv ht,w.normal_unit,w.projected,he,
    (L.side_minor w.raised_analytic w.raised_zero).filter_mono nhdsWithin_le_nhds]
    with s ha hm hn hp he hs
  rw [← hs]
  have hh := expense_bound (L.side (w.raised s)) hn
    (p := radial w.raised s) (q := V (w.raised s)) (C := C)
    (by rw [← hp.2]; exact hm.le)
  apply (hh.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))).trans
  rw [← hp.2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold m; positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr L.proj_ne),mul_comm]
  exact ha.2

end Visit
end Hierarchy.Family
end STLC3
