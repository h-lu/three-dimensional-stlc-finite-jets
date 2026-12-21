/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticSlope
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

lemma regular_floor (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hv : AnalyticAt ℝ V 0) (hne : V 0 ≠ 0) (ht : T F a (V 0) = 0) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ),
      r^k < |residue F a (H.U n) V r| := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  by_cases h : Y F (V 0) = 0
  · have hz : F.Z (V 0) ≠ 0 := fun hh => hne (eq_zero ht h hh)
    refine ⟨1,Eventually.of_forall fun n => ?_⟩
    simpa only [pow_one] using hr.eventually_lt
      (residue_limit F a (H.puiseuxU n) (slope_U H n) hv).abs (abs_pos.mpr hz)
  have h₀ : AnalyticAt ℝ V (point F a 0) := by rw [point_zero]; exact hv
  have hs := h₀.comp (point_analytic F a)
  have hy : Y F (V (point F a 0)) ≠ 0 := by rw [point_zero]; exact h
  let G := fun z => F.Z (V (point F a z)) / Y F (V (point F a z))
  have hg : AnalyticAt ℝ G 0 :=
    ((F.Z.analyticAt _).comp hs).fun_div (((Y F).analyticAt _).comp hs) hy
  obtain ⟨k,hk⟩ := slope_floor H ha hc hg
  refine ⟨k+1,?_⟩
  filter_upwards [hk] with n hn
  have he := (((Y F).analyticAt _).comp hv).continuousAt.tendsto.comp (graph_limit F a (H.puiseuxU n))
  filter_upwards [hn,hr.eventually_lt he.abs (abs_pos.mpr h),self_mem_nhdsWithin] with r hh hu hp
  change r < |Y F (V (graph F a (H.U n) r))| at hu
  have hne' := abs_pos.mp ((show 0 < r from hp).trans hu)
  rw [pow_succ]
  apply (mul_lt_mul_of_pos_right hh hp).trans_le
  apply (mul_le_mul_of_nonneg_left hu.le (abs_nonneg _)).trans
  rw [← abs_mul,residue,normal_apply]
  let p := V (graph F a (H.U n) r)
  change |(deriv (H.U n) r-F.Z p/Y F p)*Y F p| ≤ |F.Z p-deriv (H.U n) r*Y F p|
  rw [sub_mul,div_mul_cancel₀ _ hne',abs_sub_comm]

lemma same_line {B : Field} (he : area (Y F) F.Z (V q) (B q) = 0) (b : ℝ) :
    (normal F b (V q))^2 * magnitude F B q =
    (normal F b (B q))^2 * magnitude F V q := by
  have hy : normal F b (V q) * Y F (B q) = normal F b (B q) * Y F (V q) := by
    simp only [normal_apply]
    unfold area at he
    linarith only [he]
  have hz : normal F b (V q) * F.Z (B q) = normal F b (B q) * F.Z (V q) := by
    simp only [normal_apply]
    unfold area at he
    linarith only [congrArg (fun x => b*x) he]
  rw [magnitude,magnitude,mul_add,mul_add,← mul_pow,← mul_pow,← mul_pow,← mul_pow,hy,hz]

lemma same_line_bound {k d : ℕ} {U B C D : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) (hb : r^k < |B|) (hc : r^d < C) (hd : 0 ≤ D)
    (hd' : r*D ≤ 1) (he : U^2*D = B^2*C) : r^(k+d+1) < |U| := by
  by_contra! h
  have hu : U^2 ≤ (r^(k+d+1))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have hv : (r^k)^2 ≤ B^2 := by
    rw [← sq_abs B]
    exact pow_le_pow_left₀ (pow_pos hr.1 _).le hb.le _
  have h₁ : (r^k)^2 * r^d < B^2 * C :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hv hc (pow_pos hr.1 _).le ((sq_pos_of_pos (pow_pos hr.1 _)).trans_le hv)
  apply (not_le.mpr h₁)
  rw [← he]
  calc
    _ ≤ (r^(k+d+1))^2*D := mul_le_mul_of_nonneg_right hu hd
    _ = (r^k)^2*r^d*(r^(d+1)*(r*D)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by have := hr.1; positivity)
      ((mul_le_of_le_one_left (mul_nonneg hr.1.le hd) (pow_le_one₀ hr.1.le hr.2.le)).trans hd')


theorem parallel_floor (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    {B : Field} (hv : AnalyticAt ℝ V 0)
    (hp : Preserves F a (magnitude F V)) (hn : ¬∀ᶠ q in 𝓝 0, magnitude F V q = 0)
    (hb : AnalyticAt ℝ B 0) (hne : B 0 ≠ 0) (ht : T F a (B 0) = 0)
    (he : ∀ᶠ q in 𝓝 0, area (Y F) F.Z (V q) (B q) = 0) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ), r^k < |residue F a (H.U n) V r| := by
  obtain ⟨k,hk⟩ := regular_floor H ha hc hb hne ht
  obtain ⟨d,hd⟩ := floor H ha hc (magnitude_analytic F hv) hp hn
  refine ⟨k+d+1,?_⟩
  filter_upwards [hk,hd] with n h₁ h₂
  have ht' := graph_limit F a (H.puiseuxU n)
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := hr.mul ((magnitude_analytic F hb).continuousAt.tendsto.comp ht')
  rw [zero_mul] at hu
  have h₃ (W : Field) (p : State) : 0 ≤ magnitude F W p := add_nonneg (sq_nonneg _) (sq_nonneg _)
  filter_upwards [h₁,h₂,ht'.eventually he,hu.eventually_le_const one_pos,Ioo_mem_nhdsGT one_pos]
    with r h₁ h₂ he hu hr
  rw [abs_of_nonneg (h₃ _ _)] at h₂
  exact same_line_bound hr h₁ h₂ (h₃ _ _) hu (same_line he _)

end Cut
end System
end STLC3
