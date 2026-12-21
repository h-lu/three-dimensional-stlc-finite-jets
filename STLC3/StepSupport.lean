/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VertexSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


open Study
variable {A : Study} {H : Study.ContactSequence A} {n k : ℕ}

open Study.ContactSequence

variable {C R ε η δ b₀ : ℝ} {M : Move}

variable {γ c d σ : ℝ} {B : X.Region} {N : Axis}

def row (F : Frame) (a b c : ℝ) : Axis := normal F b + c • T F a

lemma row_apply (F : Frame) (a b c : ℝ) (v : State) :
    row F a b c v = normal F b v + c*T F a v := rfl

lemma row_graph (F : Frame) (a b c : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    row F a b c (graph F a f r) = f r-b*r := by
  rw [row_apply,normal_apply,graph,point_T,point_Y,point_Z,mul_zero,add_zero]

lemma row_near (F : Frame) (a : ℝ) (hb : |b| ≤ 2*η) (hc : |c| ≤ 2*η) :
    ‖row F a b c - F.Z‖ ≤ η*(2*‖Y F‖+2*‖T F a‖) := by
  rw [row,normal,show F.Z - b • Y F + c • T F a - F.Z =
    c • T F a - b • Y F by abel]
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg (Y F)),
    mul_le_mul_of_nonneg_right hc (norm_nonneg (T F a))]

structure Guard (X : System m) (F : Frame) (q : State) (R ε : ℝ) (P : Axis) : Prop where
  bounded : ‖P‖ ≤ ‖F.Z‖ + 1
  increments : ∀ w, 0 ≤ F.Z w → ‖w‖ ≤ R*F.Z w → 0 ≤ P w
  fields : ∀ i, -ε ≤ P (X.vertex i q)

lemma guard_of_near {P : Axis} (hR : 0 ≤ R) (hp : ‖P-F.Z‖ ≤ 1/(1+R))
    (hh : ∀ i, -ε ≤ P (X.vertex i q)) : Guard X F q R ε P := by
  have hn := (div_le_one (by positivity : 0 < 1+R)).mpr (by linarith : (1:ℝ) ≤ 1+R)
  refine ⟨(norm_le_norm_sub_add P F.Z).trans (by linarith only [hp,hn]),?_,hh⟩
  intro w hw he
  have h := (axis_bound (P-F.Z) he).trans (mul_le_mul_of_nonneg_right hp (mul_nonneg hR hw))
  change |P w-F.Z w| ≤ _ at h
  rw [div_mul_eq_mul_div,one_mul] at h
  have hh' := (div_le_iff₀ (by positivity : 0 < 1+R)).mpr
    (show R*F.Z w ≤ F.Z w*(1+R) by linarith only [hw])
  linarith only [(abs_le.mp (h.trans hh')).1]

def Supported (X : System m) (F : Frame) (a R γ C : ℝ) (d : ℕ)
    (f : ℝ → ℝ) (r : ℝ) :=
  ∃ c : ℝ, ∀ σ : ℝ, |σ| ≤ 1 →
    Guard X F (graph F a f r) R (C*(r^d*r)) (row F a (deriv f r+σ*γ*r^d) c)

lemma support_vertex (hg : Generic F X a) (hR : 0 ≤ R)
    (hη : 0 < η) (hη' : η*(2*‖Y F‖+2*‖T F a‖) ≤ 1/(1+R))
    (hr : 0 < r) (hγ : γ ∈ Ioc (0:ℝ) 1) (hd : 0 < ε) (he : ε ≤ η)
    (hf : |f r| ≤ r) (hf' : |deriv f r| ≤ η)
    (hb : ‖graph F a f r‖ ≤ B.r)
    (hs : CorrectSign X (T F a) (graph F a f r))
    (ht : TransverseBound X (T F a) (Y F) γ (graph F a f r))
    (hm : PairMargin X (normal F (deriv f r)) (T F a) (graph F a f r) ε)
    (hx : MixBound X (normal F (deriv f r)) (T F a) (graph F a f r) η (ε*r)) :
    ∃ c : ℝ, ∀ σ : ℝ, |σ| ≤ 1 →
      Guard X F (graph F a f r) R (slowLoss B F a*(ε*r)) (row F a (deriv f r+σ*γ*ε) c) := by
  obtain ⟨c,d,hc,hd',hv,hw⟩ := hx.fast hη (mul_pos hd hr).le hd hs hm
  refine ⟨c+d,?_⟩
  intro σ hσ
  have hc' := (abs_add_le c d).trans (show |c|+|d| ≤ 2*η by linarith only [hd',hc,he,hη])
  have h₁ : |σ*γ*ε| ≤ η := by
    rw [abs_mul,abs_mul,abs_of_pos hγ.1,abs_of_pos hd]
    exact (mul_le_of_le_one_left hd.le
      ((mul_le_of_le_one_left hγ.1.le hσ).trans hγ.2)).trans he
  have h₂ := (abs_add_le (deriv f r) (σ*γ*ε)).trans (by linarith only [hf',h₁] :
    |deriv f r|+|σ*γ*ε| ≤ 2*η)
  apply guard_of_near hR ((row_near F a h₂ hc').trans hη')
  intro i
  have h := fast_or_slow hg ht hγ hd hr (graph_bound F a hr hf) hb hd' hv hw i
  rw [normal_apply] at h
  rw [row_apply,normal_apply]
  have h₃ : σ*(Y F (X.vertex i (graph F a f r))) ≤ |Y F (X.vertex i (graph F a f r))| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hσ
  linarith only [h,mul_le_mul_of_nonneg_left h₃ (mul_pos hγ.1 hd).le]



theorem step_support (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hd : A.dir = direction a) (ho : A.frame.Oriented X)
    (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall) (hg : Generic A.frame X a)
    (hn : Distinct X (T A.frame a)) (hR : 0 ≤ R) :
    ∃ d : ℕ, ∃ γ C : ℝ, 1 < d ∧ γ ∈ Ioc (0:ℝ) 1 ∧ 0 < C ∧
      ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ), Supported X A.frame a R γ C d (H.U n) r := by
  obtain ⟨d,h₁,h₂⟩ := pair_gap H ha hc hd ho hX hfail hg hn
  let F := A.frame
  let B := X.region
  obtain ⟨γ,hγ,ht⟩ := transverse_bound X (T F a) (Y F)
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := hr.mul_const (2*‖Y F‖+2*‖T F a‖)
  rw [zero_mul] at hu
  obtain ⟨η,hη',hη⟩ := ((hu.eventually_le_const
    (show (0:ℝ) < 1/(1+R) by positivity)).and self_mem_nhdsWithin).exists
  have hp := (powers (zero_lt_one.trans h₁)).mono_right nhdsWithin_le_nhds
  refine ⟨d,γ,slowLoss B F a,h₁,hγ,slowLoss_pos ..,?_⟩
  filter_upwards [h₂,mix_bound H ha hc hd ho hX hfail hη (d+1)] with n hm hx
  have hl := graph_limit F a (H.puiseuxU n)
  have hs := (slope_U H n).abs
  rw [abs_zero] at hs
  filter_upwards [hm,hx,hp.eventually_le_const hη,small_U H n,hs.eventually_le_const hη,
    hl.eventually (closedBall_mem_nhds 0 B.rpos),hl.eventually (signs X (T F a)),
    hl.eventually ht,self_mem_nhdsWithin] with r hm hx he hf hf' hb hs ht hr
  rw [pow_succ] at hx
  exact support_vertex hg hR hη hη' hr hγ (pow_pos hr d) he hf hf'
    (B := B) (by simpa using hb) hs ht hm hx

end Cut
end System
end STLC3
