/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastMargin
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

variable {γ c d : ℝ} {B : X.Region} {N : Axis}

def TransverseBound (X : System m) (L N : Axis) (γ : ℝ) (q : State) :=
  ∀ i, X.speed L i ≠ 0 → γ * |N (X.vertex i q)| ≤ |L (X.vertex i q)|/4

lemma transverse_bound (X : System m) (L N : Axis) :
    ∃ γ ∈ Ioc (0:ℝ) 1, ∀ᶠ q in 𝓝 0, TransverseBound X L N γ q := by
  have he (i : Label m) : ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝 0,
      X.speed L i ≠ 0 → γ * |N (X.vertex i q)| ≤ |L (X.vertex i q)|/4 := by
    by_cases hi : X.speed L i ≠ 0
    · have hp : (0:ℝ)*|N (X.vertex i 0)| < |L (X.vertex i 0)|/4 := by
        rw [zero_mul]
        exact div_pos (abs_pos.mpr hi) (by norm_num)
      have ht := (continuousAt_id (x := (0:ℝ))).mul
        (continuousAt_const (y := |N (X.vertex i 0)|))
      filter_upwards [(ht.tendsto.eventually_lt_const hp).filter_mono nhdsWithin_le_nhds] with γ hγ
      have hv : ContinuousAt (X.vertex i) 0 := (X.velocity_analytic _).continuousAt
      have hl := ((L.continuous.continuousAt.comp hv).abs.div_const 4).tendsto
      have hn := (N.continuous.continuousAt.comp hv).abs.tendsto.const_mul γ
      exact (hn.eventually_lt hl hγ).mono fun _ h _ => h.le
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨γ,hγ,hh⟩ := ((eventually_all.mpr he).and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨γ,⟨hh.1,hh.2.le⟩,eventually_all.mpr hγ⟩

def rayBound (F : Frame) (a : ℝ) := F.invNorm*(‖direction a‖+1)

lemma rayBound_nonneg (F : Frame) (a : ℝ) : 0 ≤ rayBound F a :=
  mul_nonneg F.invNorm_nonneg (by positivity)

lemma graph_bound (F : Frame) (a : ℝ) (hr : 0 < r) (hf : |f r| ≤ r) :
    ‖graph F a f r‖ ≤ rayBound F a * r := by
  apply (F.norm_point _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,rayBound,mul_assoc,add_mul,one_mul,
    mul_comm r]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hf) F.invNorm_nonneg

lemma small_U (H : ContactSequence A) (n : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), |H.U n r| ≤ r := by
  have hh := (H.ratio_U n).abs
  rw [abs_zero] at hh
  filter_upwards [hh.eventually_le_const one_pos,self_mem_nhdsWithin] with r he hr
  rwa [abs_div,abs_of_pos hr,div_le_one hr] at he

def slowLoss (B : X.Region) (F : Frame) (a : ℝ) :=
  1 + (‖T F a‖+‖Y F‖)*(B.K*rayBound F a)

lemma slowLoss_pos (B : X.Region) (F : Frame) (a : ℝ) : 0 < slowLoss B F a := by
  have h := rayBound_nonneg F a
  have hk := B.Kpos
  unfold slowLoss
  positivity

lemma fast_or_slow (hg : Generic F X a) (ht : TransverseBound X (T F a) (Y F) γ q)
    (hγ : γ ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hr : 0 < r) (hq : ‖q‖ ≤ rayBound F a*r)
    (hb : ‖q‖ ≤ B.r) (hd : |d| = ε/4)
    (hs : ∀ i, -(ε*r) ≤ N (X.vertex i q)+c*T F a (X.vertex i q))
    (hf : ∀ i, X.speed (T F a) i ≠ 0 → ε/4*|T F a (X.vertex i q)| - ε*r ≤
      N (X.vertex i q)+(c+d)*T F a (X.vertex i q)) (i : Label m) :
    γ*ε*|Y F (X.vertex i q)| - slowLoss B F a*(ε*r) ≤
      N (X.vertex i q)+(c+d)*T F a (X.vertex i q) := by
  have hk := B.Kpos
  have hu := rayBound_nonneg F a
  have hw : ε*r ≤ slowLoss B F a*(ε*r) := by
    unfold slowLoss
    rw [add_mul,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  by_cases hi : X.speed (T F a) i = 0
  · have hv : ‖X.vertex i q‖ ≤ B.K*rayBound F a*r := by
      have h := B.lip (corner_cube i) hb (show ‖(0:State)‖ ≤ B.r by simpa using B.rpos.le)
      change ‖X.vertex i q-X.vertex i 0‖ ≤ _ at h
      rw [hg.transverse i hi,sub_zero,sub_zero] at h
      rw [mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left hq hk.le)
    have h₁ := axis_bound (T F a) hv
    have h₂ := axis_bound (Y F) hv
    have h₃ := neg_le_abs (d*T F a (X.vertex i q))
    rw [abs_mul,hd] at h₃
    have h₄ := (mul_le_of_le_one_left (abs_nonneg _) hγ.2).trans h₂
    unfold slowLoss
    linarith only [hs i,h₃,mul_le_mul_of_nonneg_left h₄ he.le,
      mul_le_mul_of_nonneg_left h₁ he.le,mul_nonneg he.le (abs_nonneg (T F a (X.vertex i q)))]
  exact le_trans (by linarith only [hw,mul_le_mul_of_nonneg_left (ht i hi) he.le]) (hf i hi)


end Cut
end System
end STLC3
