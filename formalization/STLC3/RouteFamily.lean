/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RoutePieces
public import STLC3.BoundedWords
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite test for an exact compensated path. Only the time budget
and the mass must have analytic representatives. Actual times and
controls may vary without regularity. -/
structure RouteFamily (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ)
    (P : E → Prop) (a b : E → State) (T d : E → ℝ) : Prop where
  test : FiniteTest P
  time : AnalyticAt ℝ T 0
  time_zero : T 0 = 0
  mass : AnalyticAt ℝ d 0
  mass_zero : d 0 = 0
  actual : ∀ᶠ x in 𝓝 0, P x → ∃ t ≤ T x, X.Route L R (a x) (b x) t (d x) 0

namespace RouteFamily

variable {X : System m} {L : State →L[ℝ] ℝ} {R : ℝ} {P Q : E → Prop}
    {a b c : E → State} {S T d e : E → ℝ}

lemma join (h : X.RouteFamily L R P a b S d) (h' : X.RouteFamily L R Q b c T e) :
    X.RouteFamily L R (fun x => P x ∧ Q x) a c (fun x => S x + T x) (fun x => d x + e x) := by
  refine ⟨h.test.and h'.test,h.time.fun_add h'.time,by simp [h.time_zero,h'.time_zero],
    h.mass.fun_add h'.mass,by simp [h.mass_zero,h'.mass_zero],?_⟩
  filter_upwards [h.actual,h'.actual] with x hx hy hp
  obtain ⟨s,hs,hr⟩ := hx hp.1
  obtain ⟨t,ht,hr'⟩ := hy hp.2
  exact ⟨_,add_le_add hs ht,by simpa using hr.join hr'⟩

lemma reflect (h : X.RouteFamily L R P a b T d) :
    X.opposite.RouteFamily (-L) R P b a T d :=
  ⟨h.test,h.time,h.time_zero,h.mass,h.mass_zero,h.actual.mono (by
    intro x hx hp
    obtain ⟨s,hs,hh⟩ := hx hp
    exact ⟨s,hs,hh.reflect⟩)⟩

lemma word {w : Word m E} (hw : w.Based 0) (ha : AnalyticAt ℝ a 0) (ha₀ : a 0 = 0) :
    X.RouteFamily L R w.Positive a (fun x => X.run w x (a x)) w.time (fun _ => 0) := by
  refine ⟨Word.finite_positive hw,hw.time.1,hw.time.2,analyticAt_const,rfl,?_⟩
  obtain ⟨r,hr,he⟩ := Route.word (E := E) X L R
  have ht : ContinuousAt (fun x => ‖a x‖ + X.region.M * w.time x) 0 :=
    ha.continuousAt.norm.add (continuousAt_const.mul hw.time.1.continuousAt)
  filter_upwards [hw.time.1.continuousAt.tendsto.eventually_le_const (hw.time.2.trans_lt hr),
    ht.tendsto.eventually_le_const (by simpa [ha₀,hw.time.2] using hr)] with x h₁ h₂ hp
  exact ⟨_,le_rfl,he hp h₁ h₂⟩

lemma jump (hd : AnalyticAt ℝ (fun x => b x - a x) 0) (h₀ : b 0 = a 0) :
    X.RouteFamily L R (fun x => 0 ≤ L (b x - a x) ∧ ‖b x-a x‖ ≤ R*L (b x-a x))
      a b (fun _ => 0) (fun x => L (b x - a x)) := by
  have hm := (L.analyticAt _).comp hd
  refine ⟨(FiniteTest.le analyticAt_const hm).and
    (FiniteTest.norm_le hd (analyticAt_const.fun_mul hm)),analyticAt_const,rfl,
    hm,by simp [h₀],Eventually.of_forall ?_⟩
  exact fun _ hx => ⟨_,le_rfl,Route.jump hx.2 hx.1⟩

lemma add_jump {v : E → State} (hv : AnalyticAt ℝ v 0) (h₀ : v 0 = 0) :
    X.RouteFamily L R (fun x => 0 ≤ L (v x) ∧ ‖v x‖ ≤ R*L (v x))
      a (fun x => a x + v x) (fun _ => 0) (fun x => L (v x)) := by
  simpa only [add_sub_cancel_left] using jump (X := X) (L := L) (R := R) (a := a)
    (b := fun x => a x + v x) (by simpa only [add_sub_cancel_left] using hv) (by simp [h₀])

lemma trivial (a : E → State) :
    X.RouteFamily L R (fun _ => True) a a (fun _ => 0) (fun _ => 0) :=
  ⟨FiniteTest.const _,analyticAt_const,rfl,analyticAt_const,rfl,
    Eventually.of_forall (fun _ _ => ⟨_,le_rfl,Route.refl _⟩)⟩

variable [FiniteDimensional ℝ E] {F : Frame}

theorem no_return (h : X.RouteFamily F.Z R P (fun _ => 0) (fun _ => 0) T d)
    (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall) (hR : 0 ≤ R) :
    ∀ᶠ x in 𝓝 0, P x → d x = 0 := by
  obtain ⟨b⟩ := badTimes_of_failure hf
  obtain ⟨η,hη,he⟩ := b.forbid_tests (E := E) hX (F.Z_point 0 1)
    (fun x hx => (ho.coord x hx).direction) ho.up.direction hR
  obtain ⟨C,_,hc⟩ := linear_at_zero (h.time.prod h.mass)
    (by simp [h.time_zero,h.mass_zero,Prod.zero_eq_mk])
  have hn : ∀ᶠ x in 𝓝 0, ¬(P x ∧ 0 < d x) := by
    apply he (h.test.and (FiniteTest.lt analyticAt_const h.mass)) h.mass one_pos C
    filter_upwards [hc,h.actual] with x hx ha hp
    obtain ⟨t,ht,hr⟩ := ha hp.1
    rw [Prod.norm_def,max_le_iff] at hx
    rw [Real.rpow_one]
    exact ⟨hp.2,t,d x,0,ht.trans ((le_abs_self _).trans hx.1),(le_abs_self _).trans hx.2,
      le_rfl,(mul_pos hη hp.2).le,hr.compensated⟩
  filter_upwards [hn,h.actual] with x hx ha hp
  obtain ⟨_,_,_,_,_,hr⟩ := ha hp
  exact le_antisymm (le_of_not_gt (fun hpos => hx ⟨hp,hpos⟩)) hr.mass

end RouteFamily
end System
end STLC3
