/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame.Preparation
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {q p : ℝ → E} {W : E → H} {M : Value tiny}

lemma analytic_diff (hw : AnalyticAt ℝ W 0) (hq : Tendsto q (tiny : Filter ℝ) (𝓝 0))
    (hp : Tendsto p (tiny : Filter ℝ) (𝓝 0)) (hh : mag tiny (fun s => q s - p s) ≲ₐ M) :
    mag tiny (fun s => W (q s) - W (p s)) ≲ₐ M := by
  obtain ⟨D,hd,_,he⟩ := Average.factor hw
  have ht : Tendsto (fun s => (q s,p s)) (tiny : Filter ℝ) (𝓝 0) := hq.prodMk_nhds hp
  rw [mag_eq (g := fun s => D (q s,p s) (q s - p s)) (ht.eventually he)]
  simpa only [one_mul] using! mag_mul (mag_limit (hd.continuousAt.tendsto.comp ht)) hh

end Scale

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}

namespace Fast
variable (h : G.Fast e o)
include h

lemma off (i : Fin n) (hu : Inside u) (L : Axis) (hw : AnalyticAt ℝ W 0) :
    G.fieldAt i u L W - along tiny (fun s => L (W (G.F.X₁ (G.q i u s) • G.F.ex))) ≲ₐ
      |G.y i u| + |G.z i u| := by
  let Q := G.q i u
  let P := fun s => G.F.X₁ (Q s) • G.F.ex
  have hp : Tendsto P (tiny : Filter ℝ) (𝓝 0) := by
    simpa using (h.coord_limit i hu G.F.X₁).smul_const G.F.ex
  have hd : mag tiny (fun s => Q s - P s) ≲ₐ |G.y i u| + |G.z i u| := by
    have he (s : ℝ) : Q s - P s =
        G.F.Y₁ (Q s) • G.F.ey + G.F.Z (Q s) • G.F.ez := by
      rw [sub_eq_iff_eq_add]
      exact (G.F.expand (Q s)).symm.trans (by unfold P; ac_rfl)
    simp only [he]
    refine mag_sum ?_ ?_
    · rw [mag_smul]
      exact (Dominated.abs_left.mpr (left_abs _ _)).mul_bound (mag_const _)
    rw [mag_smul]
    exact (Dominated.abs_left.mpr (right_abs _ _)).mul_bound (mag_const _)
  have he := fixed_row L (analytic_diff hw (h.limit i hu) hp hd)
  simp only [map_sub,along_sub] at he
  exact he

lemma transverse (i : Fin n) (hu : Inside u) (hb : Vanishes G.F (G.Y b) L (o b))
    (hx : G.x i u ≲ₐ R) (hr : R ≲ₐ 1) (k : ℕ) :
    R^k * G.fieldAt i u L (ad (G.Y e) (G.Y b) k) ≲ₐ
      |AxisChoice.size (o b) R| + (|G.y i u| + |G.z i u|) := by
  have ha := hb.brackets h.axis (h.field e) (h.field b) (h.coord_limit i hu G.F.X₁) hx hr k
  have hd := h.off i hu L (ad_analytic (h.field e) (h.field b) k)
  have hh := hr.pow k
  rw [one_pow] at hh
  have hl := hh.unit_mul hd
  rw [mul_sub] at hl
  have h₁ := hl.trans (last (abs_nonneg (AxisChoice.size (o b) R))
    (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have h₂ := ha.trans (Dominated.abs_right.mpr (same _) |>.trans
    (first (abs_nonneg _) (add_nonneg (abs_nonneg (G.y i u)) (abs_nonneg (G.z i u)))))
  simpa only [Function.comp_apply,sub_add_cancel] using h₁.add h₂

end Fast
end Transport.FlowWord

end STLC3
