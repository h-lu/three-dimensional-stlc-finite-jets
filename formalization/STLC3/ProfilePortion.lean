/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
open Tame STLC3.System

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {v : ι → Input m} {X : System m} {p : E}
  {a b : Coeff ι} {x y : State} {l C A r : ℝ} {Z : Axis}

namespace Profile
open STLC3.System.Cut

variable {f g : ι → E × ℝ → ℝ} {s u : UnitTime} {b' t : ℝ}

namespace Formula

variable {D : Formula E ι} {hv : ∀ i, InCube (v i)} {w : E × ℝ × ℝ}
    {L : Axis} {μ : ℝ} {K : Kit X Z}

open Tame.Radius
variable {τ : ℝ → ℝ} {x' y' : ℝ → State}
    {Q : ℝ → ℝ → State} {w' : ℝ → E × ℝ × ℝ}

def Portions (D : Formula E ι) (hv : ∀ i, InCube (v i)) (X : System m) (t : ℝ)
    (q : ℝ → State) :=
  ∀ a ∈ UnitTime, ∀ b ∈ UnitTime, a ≤ b →
    D.freed.relation hv X (t,q a,q b) ∧ D.freed.relation hv X.opposite (t,q b,q a)

lemma portions (D : Formula E ι) (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ z in 𝓝 (0:ℝ × State), ∀ w ∈ D.capped.box, ∀ t : ℝ, 0 < t → z.1 ∈ Icc 0 t →
      D.Portions hv X t (D.curve hv X w z.1 z.2) := by
  filter_upwards [D.capped.small ((cut_path hv X).and (replay hv X)),
    (continuousAt_snd (p := (0:ℝ × State))).norm.tendsto.eventually_le_const
      (by simp : ‖(0:ℝ × State).2‖ < 1)] with z he hx w hw t ht hl a ha b hb hab
  let s : UnitTime := ⟨a,ha⟩
  let u : UnitTime := ⟨b,hb⟩
  let q := path hv X (D.capped.weight w z.1 z.2,z.2)
  have h : s.val ≤ u.val := hab
  have h₁ := cut_forward hv X hw hx ht hl h (q s)
  have h₂ := cut_backward hv X.opposite hw hx ht hl h (q u)
  unfold q at h₁ h₂
  obtain ⟨hf,hg⟩ := he _ hw
  rw [endpoint,hf s u,ContinuousMap.comp_apply,slice_finish] at h₁
  rw [endpoint,hg u s,ContinuousMap.comp_apply,slice_finish] at h₂
  simp only [curve,Average.extPath,projIcc_of_mem _ ha,projIcc_of_mem _ hb]
  exact ⟨h₁,h₂⟩

lemma slow (h : D.Slow X v) (hv : ∀ i, InCube (v i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:ℝ × State), 0 ≤ z.1 → ∀ w ∈ D.capped.box,
      SlowPiece (D.curve hv X w z.1 z.2) 0 1 (C*z.1) 0 := by
  obtain ⟨A,hA,ha⟩ := parts h
  obtain ⟨C,r,hC,hr,hb⟩ := mixed_bounds hv X hA
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff_ball.mp hb
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [ball_mem_nhds (0:ℝ × State) (lt_min hd hr)]
    with z hz ht w hw a _ b _
  rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_of_nonneg ht] at hz
  have hm : z.1*w.2.1 ∈ Icc 0 z.1 :=
    ⟨mul_nonneg ht hw.2.1.1,mul_le_of_le_one_right ht hw.2.1.2⟩
  have hu := he (z.1*w.2.1) (by
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg hm.1]
    exact hm.2.trans_lt ((le_max_left _ _).trans_lt
                                  (lt_of_lt_of_le hz (min_le_left _ _)))) (ha _ hw)
      (x := z.2) ((le_max_right _ _).trans_lt (lt_of_lt_of_le hz (min_le_right _ _)))
  simp only [curve,cap_trace,add_zero]
  apply (norm_sub_le_norm_sub_add_norm_sub _ z.2 _).trans
  rw [norm_sub_rev z.2]
  refine (add_le_add (hu.1.displacement b) (hu.1.displacement a)).trans ?_
  rw [abs_of_nonneg hm.1,← two_mul]
  calc
    _ ≤ 2 * (C*z.1 * (2*‖Average.extPath
        (trace hv X (square D.left w.1) (w.2.2^2 • square D.right w.1) (z.1*w.2.1) z.2) a‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hm.2 hC.le)
        (hu.1.comparable a) (norm_nonneg _) (mul_nonneg hC.le ht)) (by norm_num)
    _ = _ := by unfold trace; ring

lemma ends (D : Formula E ι) (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ z in 𝓝 (0:ℝ × State), ∀ w ∈ D.capped.box,
      D.curve hv X w z.1 z.2 0 = z.2 ∧ D.curve hv X w z.1 z.2 1 = D.capped.run hv X w z.1 z.2 := by
  filter_upwards [D.capped.small (start_eq hv X)] with z h w hw
  simp only [curve,Average.extPath,projIcc_of_mem _ (left_mem_Icc.mpr zero_le_one),
    projIcc_of_mem _ (right_mem_Icc.mpr zero_le_one)]
  exact ⟨h _ hw,rfl⟩

end Formula
end Profile
end Motion
end STLC3
