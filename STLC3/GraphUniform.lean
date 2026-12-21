/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GraphDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {r x y t d a σ : ℝ} {j} {l : Fin n}

open STLC3.Crossing Tame
variable {p q p' q' : State → ℝ}

variable {f} {g : ℝ → ℝ}

open Radius
namespace Scene
variable (A : f.Scene b α μ R k)
include A

theorem graph_direction (hj : f.Live j)
    (hp : Level F p) (hq : Level F q) (hn : wedge F p q ≠ 0)
    (hg : Func g) (hσ : f.turnSign j = σ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 (f.dur s j),
      Crosses X (i j) p q g (σ*wedge F p q) (f.strip j (s,r)) := by
  obtain ⟨R,hR,he⟩ := graph_model hp hq hg (σ*wedge F p q) f j
  apply check_rel hR he
  intro a
  obtain ⟨u,hu,hv⟩ := analytic_germ a.analytic
  obtain ⟨b,hb⟩ := hR one (hu one regular.point)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ),
      Crosses X (i j) p q g (σ*wedge F p q) (a.visit.q t) ↔ b := by
    filter_upwards [hv.filter_mono nhdsWithin_le_nhds,hb,a.limit.eventually he] with t h₁ h₂ h₃
    exact h₃.trans ((congrArg R h₁).trans h₂).to_iff
  by_cases hb' : b
  · exact hh.mono fun _ h => h.mpr hb'
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), OnGraph p q g (a.visit.q t) :=
    hh.mono fun _ h => not_imp.mp (mt h.mp hb') |>.1
  exact graph_sign hp hq hg a.visit.q_analytic a.visit.q_zero hm (A.positive_pair a hj hp hq hn hσ)

end Scene

/-- Only the portion above strictly positive first coordinate is
tested. Outside it use a value with no zeros. -/
def compareAt (p q : State → ℝ) (g : ℝ → ℝ) (σ : ℝ) (y : State) :=
  if 0 < p y then σ*(q y - g (p y)) else 1

lemma compare_cont {y : State} (hp : AnalyticAt ℝ p y) (hq : AnalyticAt ℝ q y)
    (hg : AnalyticAt ℝ g (p y)) (hy : 0 < p y) :
    ContinuousAt (compareAt p q g σ) y := by
  have ht : AnalyticAt ℝ (fun x => σ*(q x - g (p x))) y :=
    analyticAt_const.fun_mul (hq.fun_sub (hg.comp hp))
  exact ht.continuousAt.congr ((hp.continuousAt.eventually_const_lt hy).mono
    fun _ h => (ite_eq_left h).symm)

lemma compare_derivative {V : ℝ → State} {l : Label m}
    (hp : AnalyticAt ℝ p (V t)) (hq : AnalyticAt ℝ q (V t))
    (hg : 0 < p (V t) → AnalyticAt ℝ g (p (V t)))
    (hd : HasDerivAt V (X.vertex l (V t)) t) (hσ : σ ≠ 0)
    (he : Crosses X l p q g σ (V t)) (hz : compareAt p q g σ (V t) = 0) :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun r => (1:ℝ)*compareAt p q g σ (V r)) v t := by
  unfold compareAt at hz
  split at hz
  next hy =>
    have h := he ⟨hy,sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hσ)⟩
    have h₁ := hp.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd
    have h₂ := hq.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd
    have h₃ := (hg hy).differentiableAt.hasDerivAt.comp t h₁
    refine ⟨_,h,?_⟩
    apply ((h₂.sub h₃).const_mul σ).congr_of_eventuallyEq
    filter_upwards [h₁.continuousAt.eventually_const_lt hy] with r hr
    change 0 < p (V r) at hr
    rw [one_mul,compareAt,ite_eq_left hr]
    rfl
  exact (one_ne_zero hz).elim

namespace Scene
variable (A : f.Scene b α μ R k)
include A

lemma graph_ascends (hp : Level F p) (hq : Level F q) (hn : wedge F p q ≠ 0)
    (hg : Func g) (hσ : ∀ j, f.Live j → f.turnSign j = σ) (hs : σ ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      f.Ascends s (fun _ => 1) (compareAt p q g (σ*wedge F p q)) := by
  apply eventually_all.mpr
  intro j
  by_cases hj : f.Live j
  · have ht := (f.strip_analytic j).continuousAt.tendsto
    rw [f.strip_zero] at ht
    have hh := shrink f j (p := fun z =>
      HasDerivAt (fun t => f.strip j (z.1,t)) (X.vertex (i j) (f.strip j z)) z.2 ∧
      AnalyticAt ℝ p (f.strip j z) ∧ AnalyticAt ℝ q (f.strip j z) ∧
      (0 < p (f.strip j z) → AnalyticAt ℝ g (p (f.strip j z))))
      (((f.strip_velocity j).and (ht.eventually (hp.analytic.eventually_analyticAt.and
        (hq.analytic.eventually_analyticAt.and (regular_near hp hg))))).mono fun _ h _ => h)
    filter_upwards [A.graph_direction hj hp hq hn hg (hσ _ hj),hh] with s he hh _ r hr hz
    obtain ⟨hd,h₁,h₂,h₃⟩ := hh r hr
    exact compare_derivative h₁ h₂ h₃ hd (mul_ne_zero hs hn) (he _ hr) hz
  exact Eventually.of_forall fun _ h => (hj h).elim

end Scene

end Hierarchy.Family
end STLC3
