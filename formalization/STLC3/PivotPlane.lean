/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotEstimate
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

variable {e : FastLabel F X}

open Monom
namespace Spot
variable {f : Space → ℝ} {u₀ : ℝ × ℝ → ℝ}

namespace Pivot
variable (h : S.Pivot P e)
include h

lemma y : S.atPlane (ground (C.cy e)) ∼ₐ S.y := by
  have ha := ground_an (C.cy_an e)
  have ht : Tendsto (fun s => ((S.q s).1,(S.q s).2.1)) (tiny : Filter ℝ) (𝓝 0) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _ |>.comp h.tends
  apply h.toBasic.zero_trace (ha.fun_sub (analytic_snd _))
    (by simp [ground,show ((0:ℝ),0,0) = (0:Space) from rfl]) h.yterm
  · have he : S.atPlane (Monom.dx (fun p => ground (C.cy e) p - p.2)) =
        S.atPlane (Monom.dx (ground (C.cy e))) := by
      apply along_eq.mpr
      filter_upwards [ht.eventually ha.eventually_analyticAt] with s hs
      have hh := (hs.differentiableAt.hasFDerivAt.sub (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
      exact (DFunLike.congr_fun hh ((S.q s).1,0)).trans (sub_zero _)
    rw [he]
    exact h.y_dx
  have he : S.atPlane (Monom.dy (fun p => ground (C.cy e) p - p.2)) =
      S.atPlane (Monom.dy (ground (C.cy e))) - S.y := by
    apply along_eq.mpr
    filter_upwards [ht.eventually ha.eventually_analyticAt] with s hs
    have hh := (hs.differentiableAt.hasFDerivAt.sub (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
    exact DFunLike.congr_fun hh (0,(S.q s).2.1)
  rw [he]
  exact h.y_dy.error

lemma plane : (S.slide C e).Basic :=
  h.toBasic.planar.image C e (h.valid.radial _ h.member) h.y

lemma x : (S.slide C e).x ∼ₐ scalar tiny (C.stretch e)*S.x :=
  h.toBasic.planar.pivot_x C e (h.valid.radial _ h.member)

lemma x_size : (S.slide C e).x ≍ₐ S.x := h.x.size.trans (scalar_factor h.positive.ne' _)

lemma real_y (hz : S.x*S.z ≪ₐ S.y) : S.eval (C.cy e) ∼ₐ S.y :=
  ((h.toBasic.plane_change (C.cy_an e) (C.change_vertical e).2.1).faint hz).step h.y.error

lemma z_control :
    S.Controlled (ground (C.cz e)) (S.slide C e).z :=
  (h.zterm.regular h.toBasic (ground_an (C.cz_an e))).control h.toBasic

lemma z_pure (hn : ¬ (S.slide C e).z ≪ₐ P.G S) :
    ∃ k, S.PureY (ground (C.cz e)) k := by
  have ht := h.fixed_x (C.cz_an e) (h.toBasic.planar.location C e).2
    h.z_control.2.2 (not_not.mp (mt smaller hn))
  exact h.toBasic.pure (ground_an (C.cz_an e)) (C.cz_zero e) h.zterm ht
    (fun he => hn (by change S.atPlane (ground (C.cz e)) ≪ₐ _; rw [he]; exact no_cost _))

lemma z_bound : (S.slide C e).z ≲ₐ S.y := by
  by_cases hn : (S.slide C e).z ≪ₐ P.G S
  · exact hn.weak.trans (h.bound h.valid)
  obtain ⟨k,hk,_,hv,_⟩ := h.z_pure hn
  apply hv.1.trans
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ']
  exact (same _).mul_bound (by simpa using h.thin.weak.pow l)

end Pivot
end Spot
end FastSector

end STLC3
