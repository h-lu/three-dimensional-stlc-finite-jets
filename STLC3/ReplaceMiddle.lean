/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceStroke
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

structure Detour (S D E : Spot) (J : Individual C i) (r : ℝ) (M : Value tiny) where
  t : ℝ → ℝ
  x : ℝ → ℝ
  z : ℝ → ℝ
  duration : along tiny t ∼ₐ scalar tiny (1/r^V.height i)*C.l₀ i S
  radius : along tiny x ∼ₐ scalar tiny r*S.x
  height : along tiny z - scalar tiny (J.ratio r)*J.amount S ≪ₐ M
  motion : ∀ᶠ s in tiny,
    X.evolve (corner_cube i) (t s) (C.write (r*(S.q s).1,(D.q s).2)) =
      C.write (x s,(E.q s).2.1,z s)

lemma Stroke.detour (B : S.Stroke D E w L J r) (hr : 0 < r)
    (hx : S.Fits w) (hm : grain^L ≲ₐ M) :
    Nonempty (S.Detour D E J r M) := by
  refine ⟨⟨fun s => s^V.δ w i*B.t s,fun s => s^w.x*(B.q s).1,
    fun s => s^L*(B.q s).2.2,?_,?_,?_,?_⟩⟩
  · have hh := scalar_equiv (B.time.continuousAt.tendsto.comp tiny_limit) B.positive.ne'
    have he := hh.mul_left (V.factor w i)
    rw [mul_comm (V.factor w i) (scalar tiny (B.t 0))] at he
    exact he.trans B.duration.symm
  · have h₁ := AtScale.from_limit (((analytic_fst _).comp B.state).continuousAt.tendsto.comp
      tiny_limit) (x := along tiny fun s => s^w.x*(B.q s).1) (T := w.R) rfl
    have hp := B.radius.ne w.rpos.ne' (hx.1.2.trans (scalar_factor hr.ne' _).2)
    exact (h₁.main hp).trans (B.radius.main hp).symm
  · have h₁ := AtScale.from_limit (((analytic_snd _).comp ((analytic_snd _).comp
      B.state)).continuousAt.tendsto.comp tiny_limit)
      (x := along tiny fun s => s^L*(B.q s).2.2) (T := grain^L) rfl
    exact (h₁.error.step B.height.error.reverse).trans hm
  filter_upwards [B.motion,B.match_y] with s hh hy
  rw [hy,hh]
  rfl

lemma detour (hr : 0 < r) (hn : C.ε < 0) (h : S.Charged P i false T)
    (hj : J.Leads S) (ha : 0 < J.a) (hp : 0 < J.amount S)
    (hg : J.amount S ≍ₐ M) (hz : S.z ≲ₐ M)
    (hd : D.Basic) (hd₁ : D.y ≪ₐ S.y) (hd₂ : D.z ≪ₐ M)
    (he : E.Basic) (hy : S.y ∼ₐ E.y) :
    Nonempty (S.Detour D E J r M) := by
  obtain ⟨L,hL,hw⟩ := J.rescale h hj hg.1 fun hu => hu.not_ge (hg.symm.ne hp.ne') hg.2
  obtain ⟨_,hf⟩ := h.toBasic.fits
  obtain ⟨Z⟩ := h.toBasic.zoom hf hw (hz.trans hL.1)
  obtain ⟨B⟩ := Z.stroke hr hn h hj ha (hg.1.trans hL.1) (hz.trans hL.1)
    hd hd₁ (hd₂.trans hL.1) he hy
  exact B.detour hr hf hL.2

end Spot
end FastSector

end STLC3
