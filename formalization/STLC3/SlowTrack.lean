/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowBox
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

def ride (q : State) (t : ℝ) := D.Y.read (X.evolve hv t q)

lemma ride_derivative :
    ∀ᶠ p in 𝓝 (0:ℝ × State), HasDerivAt (D.ride hv p.2)
      (D.longitudinal v (D.ride hv p.2 p.1),D.pair v (D.ride hv p.2 p.1)) p.1 := by
  have ht := X.evolve_tendsto hv
  filter_upwards [X.evolve_deriv hv,ht.eventually D.inv.reverse,
    ht.eventually D.Y.time.eventually_analyticAt,ht.eventually D.Y.axis.eventually_analyticAt,
    ht.eventually D.Y.height.eventually_analyticAt] with p hd he hx ht hh
  change D.I (D.Y.read (X.evolve hv p.1 p.2)) = _ at he
  simp only [longitudinal,pair,across,climb,ride,he]
  exact (hx.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hd).prodMk
    ((ht.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hd).prodMk
      (hh.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hd))

lemma track_derivative :
    ∀ᶠ p in 𝓝 (0:Pair), HasDerivAt (fun t => D.track hv (t,p.2))
      (D.longitudinal v (D.track hv p),D.pair v (D.track hv p)) p.1 := by
  have ht : Tendsto (fun p : Pair => (p.1,D.core p.2)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (D.core_limit.comp continuousAt_snd.tendsto)
  exact ht.eventually (D.ride_derivative hv)

lemma track_second :
    ∀ᶠ p in 𝓝 (0:Pair), dt (fun u => (D.track hv u).2) p = D.pair v (D.track hv p) := by
  have ha : AnalyticAt ℝ (fun p => (D.track hv p).2) 0 :=
    (analytic_snd _).comp (D.track_an hv)
  filter_upwards [D.track_derivative hv,ha.eventually_analyticAt] with p hd ha
  exact (dt_spec ha).unique hd.snd

lemma track_forcing (hz : X.velocity v 0 = 0)
    {y : ℝ × ℝ} (hh : Leading k (fun r => D.pair v (r,0)) y) :
    ∃ G : Pair → ℝ × ℝ, AnalyticAt ℝ G 0 ∧ G 0 = y ∧
      ∀ᶠ p in 𝓝 (0:Pair), (D.track hv p).2 = (p.1 * p.2^k) • G p := by
  obtain ⟨R,hR,hr,he⟩ := D.track_factor hv hz
  have hx : AnalyticAt ℝ (fun p => (D.track hv p).1) 0 :=
    (analytic_fst _).comp (D.track_an hv)
  have hx₀ : (D.track hv 0).1 = 0 := by simp
  obtain ⟨g,hg,hg₀,hg'⟩ := hh
  let b := fun p => R p^k • g (D.track hv p).1
  have hb : AnalyticAt ℝ b 0 := (hR.fun_pow k).fun_smul (hg.comp_of_eq hx hx₀)
  obtain ⟨J,hJ,_,hj⟩ := factor_state (D.pair_an v)
  let P := fun p : Pair => ((D.track hv p).1,(D.track hv p).2,((0,0):ℝ × ℝ))
  have hp : AnalyticAt ℝ P 0 :=
    hx.prod (((analytic_snd _).comp (D.track_an hv)).prod analyticAt_const)
  have hp₀ : P 0 = 0 := by unfold P; rw [D.track_zero hv]; rfl
  have ht := hp.continuousAt.tendsto
  rw [hp₀] at ht
  have hx' := hx.continuousAt.tendsto
  rw [hx₀] at hx'
  have hu : AnalyticAt ℝ (fun p => (D.track hv p).2) 0 :=
    (analytic_snd _).comp (D.track_an hv)
  have hd : ∀ᶠ p in 𝓝 (0:Pair), dt (fun u => (D.track hv u).2) p =
      p.2^k • b p + J (P p) (D.track hv p).2 := by
    filter_upwards [D.track_second hv,he,hx'.eventually hg',ht.eventually hj] with p hd he hg hh
    change D.pair v (D.track hv p) - D.pair v ((D.track hv p).1,0) =
      J (P p) ((D.track hv p).2 - 0) at hh
    rw [hg,sub_zero] at hh
    unfold b
    rw [hd,← hh,smul_smul,← mul_pow,← he,add_sub_cancel]
  obtain ⟨G,hG,hG₀,hG'⟩ := Division.forced hu hb (hJ.comp_of_eq hp hp₀)
    ((D.track_base hv).mono fun _ h => congrArg Prod.snd h) hd
  exact ⟨G,hG,by simpa [b,hr,hg₀] using hG₀,hG'⟩

end Channel
end MonotoneChart
end STLC3
