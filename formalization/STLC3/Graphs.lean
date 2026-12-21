/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GraphEstimate
public import STLC3.Reachable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {F : Frame}

/-- Conclusion of Proposition 3.1. The derivative inequalities are required only
almost everywhere at each fixed positive parameter, on the small-gap set. -/
structure Graphs (X : System m) (F : Frame) where
  b : ℝ≥0
  c : ℝ
  C : ℝ
  bpos : 0 < b
  cpos : 0 < c
  Cpos : 0 < C
  U : ℝ → Plane → ℝ
  D : ℝ → Plane → ℝ
  U_cont : ContinuousOn (Function.uncurry U) (Ioo 0 c ×ˢ ball 0 c)
  D_cont : ContinuousOn (Function.uncurry D) (Ioo 0 c ×ˢ ball 0 c)
  U_lip : ∀ l ∈ Ioo 0 c, LipschitzOnWith b (U l) (ball 0 c)
  D_lip : ∀ l ∈ Ioo 0 c, LipschitzOnWith b (D l) (ball 0 c)
  U_zero : ∀ l ∈ Ioo 0 c, U l 0 = 0
  D_zero : ∀ l ∈ Ioo 0 c, D l 0 = 0
  ordered : ∀ l ∈ Ioo 0 c, ∀ x ∈ ball 0 c, D l x ≤ U l x
  lower : ∀ l ∈ Ioo 0 c, ∀ᵐ x ∂volume,
    x ∈ ball 0 c → U l x - D l x < c*l →
      F.LowerAt X (U l) (C*l) x ∧ F.LowerAt X (D l) (C*l) x

namespace Graphs

variable (G : Graphs X F) {K : Set Plane} {l : ℝ}

def Close (K : Set Plane) (l : ℝ) := ∀ x ∈ K, G.U l x - G.D l x ≤ G.c*l / 2

lemma gap_cont (hl : l ∈ Ioo 0 G.c) {x : Plane} (hx : x ∈ ball 0 G.c) :
    ContinuousAt (fun p : ℝ × Plane => G.U p.1 p.2 - G.D p.1 p.2) (l,x) := by
  have hh : Ioo 0 G.c ×ˢ ball (0 : Plane) G.c ∈ 𝓝 (l,x) :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨hl, hx⟩
  exact (G.U_cont.continuousAt hh).sub (G.D_cont.continuousAt hh)

/-- A closed condition on a compact set, with strict improvement, propagates
to every positive parameter. No graph at parameter zero is used. -/
theorem all_close (hK : IsCompact K) (hsub : K ⊆ ball 0 G.c)
    (hstart : G.Close K (G.c/2))
    (hstrict : ∀ s ∈ Ioo 0 G.c, G.Close K s → ∀ x ∈ K, G.U s x - G.D s x < G.c*s / 2) :
    ∀ s ∈ Ioo 0 G.c, G.Close K s := by
  have hloc (s : ℝ) (hs : s ∈ Ioo 0 G.c) :
      ∀ᶠ r in 𝓝[Ioo 0 G.c] s, G.Close K s ↔ G.Close K r := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases h : G.Close K s
    · have he : ∀ᶠ r in 𝓝 s, ∀ x ∈ K, G.U r x - G.D r x < G.c*r / 2 := by
        apply hK.eventually_forall_of_forall_eventually
        intro x hx
        exact (G.gap_cont hs (hsub hx)).eventually_lt
          (show ContinuousAt (fun p : ℝ × Plane => G.c*p.1 / 2) (s,x) by fun_prop)
          (hstrict s hs h x hx)
      filter_upwards [he] with r hr
      exact iff_of_true h (fun x hx => (hr x hx).le)
    · have hn := h
      unfold Close at hn
      push Not at hn
      obtain ⟨x, hx, hx'⟩ := hn
      have he : ∀ᶠ r in 𝓝 s, G.c*r / 2 < G.U r x - G.D r x :=
        ContinuousAt.eventually_lt (by fun_prop)
          ((G.gap_cont hs (hsub hx)).comp (f := fun r => (r,x)) (by fun_prop)) hx'
      filter_upwards [he] with r hr
      exact iff_of_false h (fun h' => hr.not_ge (h' x hx))
  intro s hs
  have h₀ : G.c/2 ∈ Ioo 0 G.c := ⟨half_pos G.cpos, half_lt_self G.cpos⟩
  exact (isPreconnected_Ioo.induction₂ (fun r s => G.Close K r ↔ G.Close K s)
    hloc (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) h₀ hs).mp hstart

/-- Choose a disk where both graphs at all parameters lie in the working
region, and where the starting value c/2 satisfies the small-gap condition. -/
lemma disk (B : X.Region) :
    ∃ a : ℝ, 0 < a ∧ a ≤ G.c ∧ F.invNorm * (a + G.b * a) ≤ B.r ∧
      2 * G.b * a ≤ G.c * (G.c/2) / 2 := by
  have h₁ : ∀ᶠ a in 𝓝[>] (0:ℝ), F.invNorm * (a + G.b * a) ≤ B.r :=
    ((show ContinuousAt (fun a : ℝ => F.invNorm * (a + G.b * a)) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_le_const (by simpa using B.rpos)
  have h₂ : ∀ᶠ a in 𝓝[>] (0:ℝ), 2 * G.b * a ≤ G.c * (G.c/2) / 2 :=
    ((show ContinuousAt (fun a : ℝ => 2 * G.b * a) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_le_const
        (by simpa using half_pos (mul_pos G.cpos (half_pos G.cpos)))
  obtain ⟨a, ha, h₁', h₂'⟩ := (Eventually.and (show ∀ᶠ a in 𝓝[>] (0:ℝ),
    a ∈ Ioo 0 G.c from Ioo_mem_nhdsGT G.cpos) (h₁.and h₂)).exists
  exact ⟨a, ha.1, ha.2.le, h₁', h₂'⟩


def smallGap (l : ℝ) := {x : Plane | x ∈ ball 0 G.c ∧ G.U l x - G.D l x < G.c*l}

/-- Uniformly in time, small translates stay in the good region. -/
lemma shifted_mem {a : ℝ} (hac : a ≤ G.c) (hK : IsCompact K) (hsub : K ⊆ ball 0 a)
    (hl : l ∈ Ioo 0 G.c) (hclose : G.Close K l) :
    ∀ᶠ v in 𝓝 (0 : Plane), ∀ x ∈ K, x + v ∈ G.smallGap l ∧ x + v ∈ ball 0 a := by
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  have hx' := hsub hx
  have hxc := ball_subset_ball hac hx'
  have hadd : ContinuousAt (fun p : Plane × Plane => p.2+p.1) (0,x) := by fun_prop
  have hmem := hadd.eventually (isOpen_ball.mem_nhds (show x+0 ∈ ball 0 a by simpa using hx'))
  have hgap : ContinuousAt (fun p : Plane × Plane => G.U l (p.2+p.1) - G.D l (p.2+p.1))
      (0,x) := by
    have ha := G.gap_cont hl hxc
    rw [← add_zero x] at ha
    exact ha.comp (f := fun p : Plane × Plane => (l, p.2+p.1)) (by fun_prop)
  have hlt : ∀ᶠ p in 𝓝 ((0 : Plane), x), G.U l (p.2+p.1) - G.D l (p.2+p.1) < G.c*l :=
    hgap.eventually_lt continuousAt_const
      (by simpa using (hclose x hx).trans_lt (half_lt_self (mul_pos G.cpos hl.1)))
  filter_upwards [hmem, hlt] with p hp hp'
  exact ⟨⟨ball_subset_ball hac hp, hp'⟩, hp⟩

lemma initial_close {a : ℝ} (hac : a ≤ G.c) (hsub : K ⊆ ball 0 a)
    (hstart : 2 * G.b * a ≤ G.c * (G.c/2) / 2) : G.Close K (G.c/2) := by
  intro x hx
  have h₀ : G.c/2 ∈ Ioo 0 G.c := ⟨half_pos G.cpos, half_lt_self G.cpos⟩
  have hxc := ball_subset_ball hac (hsub hx)
  have hx' : ‖x‖ < a := by simpa using hsub hx
  have hu := (abs_le.mp (Frame.graph_bound (G.U_lip _ h₀) (G.U_zero _ h₀) hxc)).2
  have hd := (abs_le.mp (Frame.graph_bound (G.D_lip _ h₀) (G.D_zero _ h₀) hxc)).1
  linarith [mul_le_mul_of_nonneg_left hx'.le G.b.coe_nonneg]

lemma in_region (B : X.Region) {a : ℝ} (hac : a ≤ G.c)
    (hsize : F.invNorm * (a + G.b * a) ≤ B.r) {g : Plane → ℝ}
    (hgl : LipschitzOnWith G.b g (ball 0 G.c)) (hg₀ : g 0 = 0)
    {x : Plane} (hx : x ∈ ball 0 a) :
    x ∈ ball 0 G.c ∧ ‖F.point x (g x)‖ ≤ B.r := by
  have hxc := ball_subset_ball hac hx
  have hx' : ‖x‖ ≤ a := by simpa using (show ‖x‖ < a by simpa using hx).le
  refine ⟨hxc, (F.norm_point x _).trans (le_trans ?_ hsize)⟩
  apply mul_le_mul_of_nonneg_left _ F.invNorm_nonneg
  exact add_le_add hx' ((Frame.graph_bound hgl hg₀ hxc).trans
    (mul_le_mul_of_nonneg_left hx' G.b.coe_nonneg))

variable {u : Control m} {q : ℝ → State} {T a : ℝ}

/-- Both estimates in (3.3). This proves them simultaneously for every
positive parameter where the trajectory stays in the half-size gap. -/
theorem compare (B : X.Region) (hac : a ≤ G.c)
    (hsize : F.invNorm * (a + G.b * a) ≤ B.r)
    (hT : 0 ≤ T) (hu : Admissible u T) (hq : X.Solves u 0 T q)
    (hqb : ∀ t ∈ Icc 0 T, ‖q t‖ ≤ B.r) (hp : F.P (q T) = 0) (hz : F.Z (q T) ≤ 0)
    (ht : F.loss B G.b * T ≤ 1/2)
    (hsub : (fun t => F.P (q t)) '' Icc 0 T ⊆ ball 0 a)
    (hl : l ∈ Ioo 0 G.c) (hclose : G.Close ((fun t => F.P (q t)) '' Icc 0 T) l) :
    ∀ t ∈ Icc 0 T, G.U l (F.P (q t)) - 2 * (G.C*l*T) ≤ F.Z (q t) ∧
      F.Z (q t) ≤ G.D l (F.P (q t)) + 2 * (G.C*l*T) := by
  have hK := isCompact_Icc.image_of_continuousOn
    (show ContinuousOn (fun t => F.P (q t)) (Icc 0 T) from
      F.P.continuous.comp_continuousOn hq.continuousOn)
  have hshift := G.shifted_mem hac hK hsub hl hclose
  have hest (g : Plane → ℝ) (hgl : LipschitzOnWith G.b g (ball 0 G.c)) (hg₀ : g 0 = 0)
      (hd : ∀ᵐ x ∂volume, x ∈ G.smallGap l → F.LowerAt X g (G.C*l) x) :
      ∀ t ∈ Icc 0 T, |F.Z (q t) - g (F.P (q t))| ≤ 2 * (G.C*l*T) := by
    refine Frame.graph_estimate B hT hu hq hqb hp hz hgl hg₀ (mul_pos G.Cpos hl.1).le ht ?_ hd
    filter_upwards [hshift] with v hv
    intro t htt
    have hh := hv _ (mem_image_of_mem _ htt)
    exact ⟨hh.1, G.in_region B hac hsize hgl hg₀ hh.2⟩
  intro t htt
  have hU := hest _ (G.U_lip l hl) (G.U_zero l hl)
    ((G.lower l hl).mono (fun x hx h => (hx h.1 h.2).1)) t htt
  have hD := hest _ (G.D_lip l hl) (G.D_zero l hl)
    ((G.lower l hl).mono (fun x hx h => (hx h.1 h.2).2)) t htt
  constructor <;> linarith [(abs_le.mp hU).1, (abs_le.mp hD).2]


theorem axis_nonneg (B : X.Region) (hac : a ≤ G.c)
    (hsize : F.invNorm * (a + G.b * a) ≤ B.r)
    (hstart : 2 * G.b * a ≤ G.c * (G.c/2) / 2)
    (hT : 0 ≤ T) (hu : Admissible u T) (hq : X.Solves u 0 T q)
    (hqb : ∀ t ∈ Icc 0 T, ‖q t‖ ≤ B.r) (hp : F.P (q T) = 0)
    (ht : F.loss B G.b * T ≤ 1/2) (ht' : 4*G.C*T < G.c/2)
    (hsub : (fun t => F.P (q t)) '' Icc 0 T ⊆ ball 0 a) :
    0 ≤ F.Z (q T) := by
  by_contra! hz
  let K := (fun t => F.P (q t)) '' Icc 0 T
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn
    (F.P.continuous.comp_continuousOn hq.continuousOn)
  have hest {r : ℝ} (hr : r ∈ Ioo 0 G.c) := G.compare B hac hsize hT hu hq hqb hp hz.le ht hsub hr
  have hall : ∀ l ∈ Ioo 0 G.c, G.Close K l := by
    apply G.all_close hK (hsub.trans (ball_subset_ball hac)) (G.initial_close hac hsub hstart)
    rintro l hl hcl _ ⟨t, htt, rfl⟩
    obtain ⟨hu', hd'⟩ := hest hl hcl t htt
    dsimp
    linarith [mul_lt_mul_of_pos_right ht' hl.1]
  have he : ∀ᶠ l in 𝓝[>] (0 : ℝ), -(2 * (G.C*l*T)) ≤ F.Z (q T) := by
    filter_upwards [Ioo_mem_nhdsGT G.cpos] with l hl
    have h₁ := (hest hl (hall l hl) T (right_mem_Icc.mpr hT)).1
    rwa [hp, G.U_zero l hl, zero_sub] at h₁
  have hlim : Tendsto (fun l : ℝ => -(2 * (G.C*l*T))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun l : ℝ => -(2 * (G.C*l*T))) 0 by
      fun_prop).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact hz.not_ge (le_of_tendsto hlim he)

include G

/-- Lemma 3.2, uniformly for all actual endpoints at duration at most T. -/
theorem exclude_axis :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ x ∈ X.reachable T, F.P x = 0 → 0 ≤ F.Z x := by
  let B := X.region
  obtain ⟨a, ha, hac, hsize, hstart⟩ := G.disk B
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖F.P‖ * (B.M*t) < a :=
    ((show ContinuousAt (fun t => ‖F.P‖ * (B.M*t)) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using ha))
  have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), F.loss B G.b * t ≤ 1/2 :=
    ((show ContinuousAt (fun t => F.loss B G.b * t) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_le_const (by norm_num)
  have h₃ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 4*G.C*t < G.c/2 :=
    ((show ContinuousAt (fun t => 4*G.C*t) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using half_pos G.cpos))
  filter_upwards [h₁, h₂, h₃, Ioo_mem_nhdsGT B.horizon_pos] with t h₁t h₂t h₃t ht
  rintro _ ⟨T, hT, htT, u, q, hu, hq, rfl⟩ hp
  have hs : B.M*T < B.r :=
    (B.short_speed (htT.trans_lt ht.2)).trans (half_lt_self B.rpos)
  have hqb (s) (h : s ∈ Icc 0 T) : ‖q s‖ ≤ B.M*T :=
    (hq.from_zero B hu hs h).trans (mul_le_mul_of_nonneg_left h.2 B.Mpos.le)
  refine G.axis_nonneg B hac hsize hstart hT hu hq (fun s h => (hqb s h).trans hs.le) hp
    ((mul_le_mul_of_nonneg_left htT (F.loss_nonneg B G.b)).trans h₂t)
    ((mul_le_mul_of_nonneg_left htT (mul_pos (by norm_num) G.Cpos).le).trans_lt h₃t) ?_
  rintro _ ⟨s, h, rfl⟩
  rw [mem_ball, dist_zero_right]
  exact (F.P.le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_left
    ((hqb s h).trans (mul_le_mul_of_nonneg_left htT B.Mpos.le)) (norm_nonneg _)).trans_lt h₁t)

theorem not_stlc : ¬ X.STLC := by
  intro hx
  obtain ⟨T, hT, haxis⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin) G.exclude_axis).exists
  obtain ⟨r, hr, hball⟩ := hx.ball hT
  have hlim : ∀ᶠ z in 𝓝[<] (0 : ℝ), F.invNorm * (‖(0 : Plane)‖ + |z|) < r :=
    ((show ContinuousAt (fun z : ℝ => F.invNorm * (‖(0 : Plane)‖ + |z|)) 0 by
      fun_prop).tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using hr))
  obtain ⟨z, hz, hz'⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 from self_mem_nhdsWithin) hlim).exists
  have hh : F.point 0 z ∈ ball (0 : State) r := by
    rw [mem_ball, dist_zero_right]
    exact (F.norm_point _ _).trans_lt hz'
  have habs := haxis _ (hball hh) (F.P_point _ _)
  rw [F.Z_point] at habs
  exact (not_lt.mpr habs) hz

end Graphs
end STLC3
