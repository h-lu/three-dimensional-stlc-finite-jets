/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialHeightRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

open FastSector.PolynomialFlow MatchEnd
variable {J : Individual C (i x)} {J' : Individual C (i z)}
    (R₀ : (f.spot C x 1).Extension L J) (R₁ : (f.spot C z 0).Extension L J')
    (U : (f.spot C z 0).Shifted L R₀.down) (T₀ : f.Target C z L)


def residual (p : MatchEnd.Radial) :=
  R₀.arrive R₁ U (knobs p) - T₀.pos (displacement p)

def heightPart (p : Knobs) :=
  R₀.height*liftHeight J.key.2 p.1 +
    R₁.height*(liftHeight J'.key.2 (p.1+p.2)-liftHeight J'.key.2 p.1)

lemma matching_form (hy : R₀.Y₀ = R₁.Y₀) :
    MatchEnd.Form (residual R₀ R₁ U T₀) R₁.Y₀ (heightPart R₀ R₁) := by
  refine ⟨((R₀.arrive_an R₁ U).comp_of_eq knobs_an rfl).fun_sub
    (T₀.smooth.comp_of_eq displacement_an rfl),R₁.positive,by simp [heightPart],?_,?_⟩
  · filter_upwards [R₀.arrive_base R₁ U,T₀.base] with s he hh
    change R₀.arrive R₁ U ((s,0),0) - T₀.pos (s,0) = 0
    rw [he,hh,sub_self]
  let D := fun p : Space × ℝ => ((p.1.1,p.2),p.1.2.2)
  have hd : Tendsto D (𝓝 0) (𝓝 0) := (show Continuous D by unfold D; fun_prop).tendsto 0
  have ht : Tendsto (fun p : Space × ℝ => p.1.2.1) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.comp (continuousAt_snd.tendsto.comp continuousAt_fst.tendsto)
  filter_upwards [hd.eventually (R₀.arrive_x R₁ U),hd.eventually (R₀.arrive_yz R₁ U hy),
    ht.eventually T₀.face] with p hp hh he
  change (R₀.arrive R₁ U ((0,(D p).1),(D p).2) - T₀.pos (0,p.1.2.1)).1 = p.2 ∧
    (p.2 = 0 → (R₀.arrive R₁ U ((0,(D p).1),(D p).2) - T₀.pos (0,p.1.2.1)).2 = _)
  rw [he]
  refine ⟨?_,?_⟩
  · change (R₀.arrive R₁ U ((0,(D p).1),(D p).2)).1-0 = p.2
    rw [hp,sub_zero]
  intro h
  rw [hh h]
  simp [D,heightPart]

lemma heightPart_diag (v : ℝ) :
    heightPart R₀ R₁ (v,-v) =
    R₀.height*liftHeight J.key.2 v - R₁.height*liftHeight J'.key.2 v := by
  simp [heightPart,sub_eq_add_neg]

lemma matched (hy : R₀.Y₀ = R₁.Y₀) :
    Nonempty (MatchEnd.Solution (residual R₀ R₁ U T₀) (heightPart R₀ R₁)) := by
  apply (matching_form R₀ R₁ U T₀ hy).solve
  have hc (n : ℕ) : Continuous (liftHeight n) := by
    rw [show liftHeight n = _ from funext (lift_formula n)]
    fun_prop
  have ht := ((hc J.key.2).const_mul R₀.height).sub ((hc J'.key.2).const_mul R₁.height)
  simpa only [lift_zero,mul_zero,sub_zero] using!
    (show Tendsto (fun v => heightPart R₀ R₁ (v,-v)) (𝓝 0)
      (𝓝 (R₀.height*liftHeight J.key.2 0-R₁.height*liftHeight J'.key.2 0)) from
      (ht.tendsto 0).congr' (Eventually.of_forall fun v => (heightPart_diag R₀ R₁ v).symm))

end Hierarchy.Family

end STLC3
