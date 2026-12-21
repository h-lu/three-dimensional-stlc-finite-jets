/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplacePolynomial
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

open PolynomialFlow Lens.Model
variable {w : PlaneWeight} {L : ℕ} {J : Individual C i}
    {A : C.Model w 0 L i} {B : BoxTime → Space} {P₀ : FastSector.Pattern C}
    {q : ℝ → Space} {γ : ℝ → ℝ} {u₀ t : ℝ}

namespace Spot
namespace Zoom
variable (Z : S.Zoom w L)
include Z


lemma input (h : D.Basic) (hy : D.y ≪ₐ S.y) (hz : D.z ≪ₐ grain^L) (r : ℝ) :
    ∃ q : ℝ → Space, AnalyticAt ℝ q 0 ∧ q 0 = Z.launchAt r ∧
      ∀ᶠ s in tiny, w.D 0 L s (q s) = (r*(S.q s).1,(D.q s).2) := by
  have ht := hy.trans Z.fits.2.1
  obtain ⟨y,ha,he⟩ := coefficient h.y_an ht.weak
  obtain ⟨z,hb,hf⟩ := coefficient h.z_an hz.weak
  have hy' : AtScale D.y w.S (y 0) :=
    AtScale.from_limit (ha.continuousAt.tendsto.comp tiny_limit) (along_eq.mpr
      (tiny_limit.eventually he))
  have hz' : AtScale D.z (grain^L) (z 0) :=
    AtScale.from_limit (hb.continuousAt.tendsto.comp tiny_limit) (along_eq.mpr
      (tiny_limit.eventually hf))
  refine ⟨fun s => (r*(Z.q s).1,y s,z s),
    (analyticAt_const.fun_mul ((analytic_fst _).comp Z.analytic)).prod (ha.prod hb),?_,?_⟩
  · exact Prod.ext rfl (Prod.ext (hy'.unique (.zero ht) w.spos.ne')
      (hz'.unique (.zero hz) (pow_ne_zero _ grain_pos.ne')))
  filter_upwards [Z.state,tiny_limit.eventually he,tiny_limit.eventually hf] with s hs hu hv
  refine Prod.ext ?_ (Prod.ext hu.symm hv.symm)
  change s^w.x*(r*(Z.q s).1) = r*(S.q s).1
  rw [mul_left_comm,← hs]
  rfl

lemma output (h : E.Basic) (hy : S.y ∼ₐ E.y) :
    ∃ y : ℝ → ℝ, AnalyticAt ℝ y 0 ∧ y 0 = (Z.q 0).2.1 ∧
      ∀ᶠ s in tiny, (E.q s).2.1 = s^w.y*y s := by
  obtain ⟨y,ha,he⟩ := coefficient h.y_an (hy.lower.trans Z.fits.2.1)
  have hh : AtScale E.y w.S (y 0) :=
    AtScale.from_limit (ha.continuousAt.tendsto.comp tiny_limit) (along_eq.mpr
      (tiny_limit.eventually he))
  exact ⟨y,ha,hh.unique (Z.scaled_y.changed (hy.symm.error.trans Z.fits.2.1)) w.spos.ne',
    tiny_limit.eventually he⟩

end Zoom
end Spot
end FastSector

end STLC3
