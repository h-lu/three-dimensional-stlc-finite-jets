/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialData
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

lemma trials_le : trials ≤ 𝓝 (0:Trial) := Coupled.Tube.box_zero

lemma trial_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Trial → E} (ha : AnalyticAt ℝ u 0) (he : u 0 = 0) :
    Tendsto u trials (𝓝 0) := by
  simpa only [he] using ha.continuousAt.tendsto.mono_left trials_le

namespace Revision

lemma empty (h : f.Adjoins x z) (hu : Tendsto u₀ trials (𝓝 0))
    (he : u₀ =ᶠ[trials] u₁) : Nonempty (f.Revision x z L u₀ u₁) := by
  have ht : ∀ᶠ s in tiny, (0:Times n) = inside x z (f.dur s) := by
    apply eventually_all.mpr (fun k => ?_) |>.mono (fun _ h => funext h)
    by_cases hk : k ∈ Ioo x z
    · filter_upwards [(f.dead_zero (h.gap k hk.1 hk.2)).filter_mono tiny_le] with s hs
      simp [inside,hk,hs]
    exact Eventually.of_forall fun _ => by simp [inside,hk]
  refine ⟨⟨0,0,analyticAt_const,rfl,Eventually.of_forall (fun _ _ _ => rfl),
    Eventually.of_forall (fun _ _ _ => rfl),ht,analyticAt_const,
    Eventually.of_forall (fun _ => rfl),?_,?_⟩⟩
  · filter_upwards [tendsto_fst.eventually ht] with p hp
    simp only [← hp,Pi.zero_apply,mul_zero,add_zero]
  filter_upwards [hu.eventually (flow_id i X),he] with p hp hq
  exact hp.trans hq

lemma join (P : f.Revision x y L u₀ u₁) (J : f.Retime y L u₁ u₂)
    (Q : f.Revision y z L u₂ u₃) (hl : f.Live y) (hy : y ∈ Ioo x z)
    (hu : Tendsto u₀ trials (𝓝 0)) : Nonempty (f.Revision x z L u₀ u₃) := by
  refine ⟨⟨fun p => P.dur p + J.dur p • unit y + Q.dur p,
    fun p => P.fee p + J.fee p + Q.fee p,
    (P.smooth.fun_add (J.smooth.smul analyticAt_const)).fun_add Q.smooth,
    by simp [P.small,J.small,Q.small],?_,?_,?_,
    (P.cost.fun_add J.cost).fun_add Q.cost,?_,?_,?_⟩⟩
  · filter_upwards [P.supported,Q.supported] with p hp hq
    exact hp.join hq hy _
  · filter_upwards [P.live,Q.live] with p hp hq k hk
    have hn : k ≠ y := by rintro rfl; contradiction
    simp [hp k hk,hq k hk,unit_apply,hn]
  · filter_upwards [P.base,J.base,Q.base] with s hp hj hq
    rw [hp,hj,hq,inside_link hy]
  · filter_upwards [P.free,J.free,Q.free] with k hp hj hq
    simp only [hp,hj,hq,add_zero]
  · filter_upwards [P.paid,J.paid,Q.paid] with p hp hj hq
    rw [add_charge,add_charge,one_charge,hp,hj,hq,← inside_link hy,add_charge,add_charge,
      one_charge]
    ring
  have ht := (trial_zero P.smooth P.small).prodMk_nhds ((trial_zero J.smooth J.small).prodMk_nhds
    ((trial_zero Q.smooth Q.small).prodMk_nhds hu))
  filter_upwards [P.motion,J.motion,Q.motion,P.supported,Q.supported,
    ht.eventually (concatenate i X y)] with p hp hj hq h₁ h₂ he
  rw [← he (h₁.divided h₂),hp,hj,hq]

end Revision
end Hierarchy.Family

end STLC3
