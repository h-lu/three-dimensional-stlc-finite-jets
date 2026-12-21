/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceInputs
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

structure Stroke (S D E : Spot) (w : PlaneWeight) (L : ℕ) (J : Individual C i) (r : ℝ) where
  t : ℝ → ℝ
  q : ℝ → Space
  time : AnalyticAt ℝ t 0
  state : AnalyticAt ℝ q 0
  positive : 0 < t 0
  duration : scalar tiny (1/r^V.height i)*C.l₀ i S ∼ₐ scalar tiny (t 0)*V.factor w i
  radius : AtScale (scalar tiny r*S.x) w.R (q 0).1
  height : AtScale (scalar tiny (J.ratio r)*J.amount S) (grain^L) (q 0).2.2
  match_y : ∀ᶠ s in tiny, (E.q s).2.1 = s^w.y*(q s).2.1
  motion : ∀ᶠ s in tiny,
    X.evolve (corner_cube i) (s^V.δ w i*t s) (C.write (r*(S.q s).1,(D.q s).2)) =
      C.write (w.D 0 L s (q s))

namespace Zoom
variable (Z : S.Zoom w L)
include Z

lemma stroke (hr : 0 < r) (hn : C.ε < 0) (h : S.Charged P i false T)
    (hj : J.Leads S) (ha : 0 < J.a) (hg : J.amount S ≲ₐ grain^L) (hz : S.z ≲ₐ grain^L)
    (hd : D.Basic) (hd₁ : D.y ≪ₐ S.y) (hd₂ : D.z ≪ₐ grain^L)
    (he : E.Basic) (hy : S.y ∼ₐ E.y) :
    Nonempty (S.Stroke D E w L J r) := by
  obtain ⟨A,c,hA,hh⟩ := Z.vertical hn h hj hg hz
  have hu := (h.lateral h.member).duration h.toBasic Z.fits
  obtain ⟨q,hq,hq₀,hq'⟩ := Z.input hd hd₁ hd₂ r
  obtain ⟨γ,hγ,hγ₀,hγ'⟩ := Z.output he hy
  obtain ⟨B,hB⟩ := hA.global hu (q 0) (Z.travel C i r)
  obtain ⟨d,hd,hd₀,hd'⟩ := hB.hit hq hγ (Z.tilt hr hn h).ne' (by
    intro s
    rw [hq₀,hγ₀]
    dsimp only [rise,launchAt]
    rw [zero_add,add_mul,Z.travel_eq hr hn h])
  let p := fun s => ((s,q s),d s)
  have hp : AnalyticAt ℝ p 0 := (analyticAt_id.prod hq).prod hd
  have hp₀ : p 0 = ((0,q 0),Z.travel C i r) := Prod.ext rfl hd₀
  have hb : AnalyticAt ℝ (B ∘ p) 0 := hB.smooth.comp_of_eq hp hp₀
  refine ⟨⟨d,B ∘ p,hd,hb,hd₀.symm ▸ Z.travel_pos hr hn h,?_,?_,?_,?_,?_⟩⟩
  · rw [hd₀,travel,show scalar tiny ((1/r^V.height i)*Z.step C i) =
      scalar tiny (1/r^V.height i)*scalar tiny (Z.step C i) from rfl,mul_assoc]
    exact (Z.duration hn h).mul_left _
  · rw [Function.comp_apply,hp₀,hB.value,hq₀]
    exact Z.scaled_x.scale r
  · rw [Function.comp_apply,hp₀,hB.value,hq₀,Z.travel_profile hr hn h ha]
    exact hh.scale _
  · filter_upwards [hd',hγ'] with s hs ht
    rw [ht,← hs]
    rfl
  have ht := hp.continuousAt.tendsto.comp tiny_limit
  rw [hp₀] at ht
  filter_upwards [ht.eventually hB.exact,hq'] with s hs ht'
  rw [← ht']
  exact hs.symm

end Zoom
end Spot
end FastSector

end STLC3
