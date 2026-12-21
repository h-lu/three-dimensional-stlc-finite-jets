/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WeightedDriver
public import STLC3.RoutePieces
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion

variable {ι : Type*} [Fintype ι] {m : ℕ} {v : ι → Input m}
    {a : Coeff ι} {w : Signal m} {X : System m}

def budget (a : Coeff ι) := (Fintype.card ι:ℝ) * ‖a‖

lemma duration_le (a : Coeff ι) : duration a ≤ budget a := by
  have hb (s : ℝ) : ‖density a s‖ ≤ budget a := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : ι, ‖a‖ := Finset.sum_le_sum fun i _ =>
        ((a i).norm_coe_le_norm _).trans (norm_le_pi_norm a i)
      _ = _ := by simp [budget]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (f := density a) (fun t _ => hb t)
  exact (le_abs_self _).trans (by simpa [duration,Clock.time] using hi)

def path (hv : ∀ i, InCube (v i)) (X : System m) (z : Coeff ι × State) : PathSpace :=
  X.response.value (driver hv z.1,z.2)

def endpoint (hv : ∀ i, InCube (v i)) (X : System m) (z : Coeff ι × State) :=
  path hv X z finish

lemma path_analytic (hv : ∀ i, InCube (v i)) (X : System m) : AnalyticAt ℝ (path hv X) 0 :=
  by
  have ha : AnalyticAt ℝ (driver hv) 0 := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Coeff ι) (F := Driver m) (driver hv) (0 : Coeff ι)
  have he : AnalyticAt ℝ (fun z : Coeff ι × State => (driver hv z.1,z.2)) 0 :=
    (ha.comp (x := (0:Coeff ι × State)) (f := Prod.fst) (analytic_fst _)).prod (analytic_snd _)
  exact X.response.analytic.comp_of_eq he (by simp [Prod.zero_eq_mk])

lemma endpoint_analytic (hv : ∀ i, InCube (v i)) (X : System m) :
    AnalyticAt ℝ (endpoint hv X) 0 :=
  ((ContinuousMap.evalCLM ℝ (M := State) finish).analyticAt _).comp (path_analytic hv X)

lemma path_zero (hv : ∀ i, InCube (v i)) (X : System m) : path hv X 0 = 0 := by
  simp [path,show ((0:Driver m),(0:State)) = (0:System.Param m) from rfl,X.response.zero]

lemma endpoint_zero (hv : ∀ i, InCube (v i)) (X : System m) : endpoint hv X 0 = 0 := by
  rw [endpoint,path_zero]
  rfl

lemma small_norm {A E : Type*} [TopologicalSpace A] [Zero A] [NormedAddCommGroup E]
    {f : A → E} (hf : ContinuousAt f 0) (hz : f 0 = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (0:A), ‖f x‖ < r :=
  hf.norm.eventually (gt_mem_nhds (by simpa [hz] using hr))

/-- Uniform in the initial state and in the entire continuous coefficient
family. The physical time is the integral of the density. -/
theorem actual (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ z in 𝓝 (0:Coeff ι × State), Nonnegative z.1 →
      ∃ (w : Signal m) (q : ℝ → State), X.Solves w.val z.2 (duration z.1) q ∧
        (∀ t ∈ Icc 0 (duration z.1), ‖q t‖ ≤ X.region.r) ∧
        (∀ t : UnitTime, path hv X z t = q (Clock.time (density z.1) t.val)) ∧
        endpoint hv X z = q (duration z.1) := by
  let B := X.region
  let H := X.response
  obtain ⟨r,hr,hr'⟩ := (Metric.eventually_nhds_iff_ball (x := (0:Driver m × PathSpace))).mp H.recover
  obtain ⟨s,hs,hs'⟩ := (Metric.eventually_nhds_iff_ball (x := (0:PathSpace))).mp H.subst
  have ht : ContinuousAt (fun z : Coeff ι × State => budget z.1) 0 := by
    unfold budget
    fun_prop
  have hd : AnalyticAt ℝ (driver hv) 0 := ContinuousLinearMap.analyticAt (𝕜 := ℝ)
    (E := Coeff ι) (F := Driver m) (driver hv) (0 : Coeff ι)
  have hw : ContinuousAt (fun z : Coeff ι × State => driver hv z.1) 0 :=
    (hd.comp (f := Prod.fst) (x := (0:Coeff ι × State)) (analytic_fst _)).continuousAt
  have hw₁ : ∀ᶠ z in 𝓝 (0:Coeff ι × State), ‖driver hv z.1‖ < r := by
    exact small_norm (A := Coeff ι × State) (E := Driver m) (f := fun z => driver hv z.1) hw
      (by simp) hr
  have hb : ∀ᶠ z in 𝓝 (0:Coeff ι × State), budget z.1 < B.horizon ∧
      ‖z.2‖ ≤ B.r/2 ∧ ‖z.2‖ + B.M * budget z.1 < min r s ∧ ‖driver hv z.1‖ < r := by
    exact (ht.eventually (gt_mem_nhds (by simpa [budget] using B.horizon_pos))).and
      (continuousAt_snd.norm.tendsto.eventually_le_const
        (by simpa using half_pos B.rpos) |>.and
        (((continuousAt_snd.norm.add (continuousAt_const.mul ht)).eventually
          (gt_mem_nhds (by simpa [budget] using lt_min hr hs))).and
          hw₁))
  filter_upwards [hb] with z hz ha
  obtain ⟨w,hw⟩ := signal hv ha
  have ht' := (duration_le z.1).trans_lt hz.1
  have hu := w.admissible (duration z.1)
  obtain ⟨q,hq,hp,_⟩ := B.uniform_flow (duration_nonneg ha) ht' hu hz.2.1
  have hq' : ∀ t ∈ Icc 0 (duration z.1), ‖q t‖ ≤ B.r :=
    fun t hh => (hq.stays B hu (B.short ht' hz.2.1) t hh).le
  have hn := (pull_norm ha hq hp).trans_lt
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (duration_le _) B.Mpos.le)).trans_lt hz.2.2.1)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hn
  have hsub := hs' (pull ha hq) (by rwa [mem_ball,dist_zero_right])
  have hrec : path hv X z = pull ha hq :=
    hr' (driver hv z.1,pull ha hq) (System.Response.pair_mem_ball (E:=Driver m) (H:=PathSpace) (x:=driver hv z.1) (y:=pull ha hq) (r:=r) hz.2.2.2 h₁) z.2
      (pull_integral hv ha hw hq hq' hsub)
  refine ⟨w,q,hq,hq',fun t => ?_,?_⟩
  · rw [hrec]; rfl
  rw [endpoint,hrec]
  rfl

theorem route (hv : ∀ i, InCube (v i)) (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ) :
    ∀ᶠ z in 𝓝 (0:Coeff ι × State), Nonnegative z.1 →
      ∃ t ≤ budget z.1, X.Route L R z.2 (endpoint hv X z) t 0 0 := by
  filter_upwards [actual hv X] with z hz ha
  obtain ⟨w,q,hq,hb,_,he⟩ := hz ha
  exact ⟨_,duration_le _,System.Route.motion X.region (duration_nonneg ha)
    (w.admissible _) hq he.symm hb⟩

end Motion
end STLC3
