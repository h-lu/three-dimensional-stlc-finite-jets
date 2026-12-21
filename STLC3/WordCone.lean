/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordAnalytic
public import STLC3.Leading
public import STLC3.Directions
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {k n : ℕ} {u w : Word m ℝ} {v z : State}
open Asymptotics

namespace Word

/-- An analytic family of admissible durations in one scalar parameter. -/
structure Arc (w : Word m ℝ) : Prop where
  based : w.Based 0
  positive : ∀ᶠ s in 𝓝[>] (0 : ℝ), w.Positive s

lemma Arc.nil (m : ℕ) : Arc ([] : Word m ℝ) :=
  ⟨by simp [Based], by simp [Positive]⟩

lemma Arc.single (j : Label m) {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (h₀ : g 0 = 0)
    (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ g t) : Arc [(j,g)] :=
  ⟨by simp [Based, hg, h₀], by simpa [Positive]⟩

lemma Arc.append (h : u.Arc) (g : w.Arc) : Arc (u ++ w) :=
  ⟨based_append.mpr ⟨h.based, g.based⟩, by simpa only [positive_append] using h.positive.and g.positive⟩

lemma Arc.pull (h : w.Arc) {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0)
    (hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f s) : (w.pull f).Arc := by
  have hlim := hf.continuousAt.tendsto
  rw [h₀] at hlim
  have ht : Tendsto f (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim.mono_left nhdsWithin_le_nhds, hp⟩
  exact ⟨Based.pull (by rw [h₀]; exact h.based) hf,
    by simpa only [positive_pull] using ht.eventually h.positive⟩

lemma Arc.linear_time (h : w.Arc) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), w.time s ≤ C*s := by
  obtain ⟨ht, ht₀⟩ := h.based.time
  obtain ⟨C, hC, he⟩ := (Leading.of_deriv ht ht₀ ht.differentiableAt.hasDerivAt).bound
  refine ⟨C, hC, ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs₀
  rw [abs_of_pos (show 0 < s from hs₀), pow_one, Real.norm_eq_abs] at hs
  exact (le_abs_self _).trans hs

end Word

namespace System

variable {X : System m}

def AtOrder (X : System m) (k : ℕ) (v : State) :=
  ∃ w : Word m ℝ, w.Arc ∧ Leading k (fun s => X.run w s 0) v

/-- Definition 2.1. The empty word realizes zero. -/
def WordCone (X : System m) (v : State) : Prop := ∃ k : ℕ, 0 < k ∧ X.AtOrder k v

theorem wordCone_iff :
    X.WordCone v ↔ ∃ k : ℕ, 0 < k ∧ ∃ w : Word m ℝ, w.Arc ∧
      (fun s => X.run w s 0 - s^k • v) =O[𝓝[>] (0 : ℝ)] (fun s => s^(k+1)) := by
  constructor
  · rintro ⟨k, hk, w, hw, he⟩
    exact ⟨k, hk, w, hw, he.remainder⟩
  · rintro ⟨k, hk, w, hw, he⟩
    exact ⟨k, hk, w, hw, (Leading.iff_remainder (X.run0_analytic hw.based)).mpr he⟩

lemma WordCone.direction (h : X.WordCone v) : X.Direction v := by
  obtain ⟨k, hk, w, hw, hh⟩ := h
  obtain ⟨C, hC, hbound⟩ := hw.linear_time
  obtain ⟨δ, hδ, hreach⟩ := X.run_reachable (E := ℝ)
  obtain ⟨ht, ht₀⟩ := hw.based.time
  have hsmall := ht.continuousAt.tendsto.eventually_le_const (show w.time 0 < δ by rwa [ht₀])
  apply direction_of_leading hk hC
  intro ε hε
  filter_upwards [hw.positive, hbound, hh.approx hε, hsmall.filter_mono nhdsWithin_le_nhds]
    with s hs hs' hh' hs''
  exact ⟨X.run w s 0, X.reachable_mono hs' (hreach hs hs''), hh'⟩

/-- Propagation of a leading difference through any fixed analytic word.
This includes signed words, in particular the inverse of a return leg. -/
lemma run_difference (hw : w.Based 0) {a b : ℝ → State}
    (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0) (ha₀ : a 0 = 0) (hb₀ : b 0 = 0)
    (h : Leading k (fun s => a s - b s) v) :
    Leading k (fun s => X.run w s (a s) - X.run w s (b s)) v := by
  obtain ⟨J, hJ, hJ₀, he⟩ := X.run_factor hw
  let f := fun s => (s, a s, b s)
  have hf : AnalyticAt ℝ f 0 := analyticAt_id.prod (ha.prod hb)
  have hf₀ : f 0 = 0 := by simp [f, ha₀, hb₀]
  have hh := h.clm ((show AnalyticAt ℝ J (f 0) by rw [hf₀]; exact hJ).comp hf)
  rw [Function.comp_apply, hf₀, hJ₀, ContinuousLinearMap.id_apply] at hh
  apply hh.congr
  have ht := hf.continuousAt.tendsto
  rw [hf₀] at ht
  filter_upwards [ht.eventually he] with s hs
  exact hs.symm

lemma AtOrder.add (hu : X.AtOrder k v) (hw : X.AtOrder k z) :
    X.AtOrder k (v+z) := by
  obtain ⟨u, hu, huv⟩ := hu
  obtain ⟨w, hw, hwz⟩ := hw
  have hd := run_difference (X := X) (a := fun s => X.run u s 0) (b := fun _ => 0)
    hw.based huv.analytic analyticAt_const (X.run_zero hu.based) rfl
    (k := k) (v := v) (by simpa using huv)
  refine ⟨u ++ w, hu.append hw, (hd.add hwz).congr ?_⟩
  exact Eventually.of_forall (fun s => by simp only [run_append, sub_add_cancel])

lemma AtOrder.rescale (h : X.AtOrder k v) {c : ℝ} (hc : 0 < c) (hn : 0 < n) :
    X.AtOrder (n*k) (c^k • v) := by
  obtain ⟨w, hw, he⟩ := h
  let f := fun s : ℝ => c*s^n
  have hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_pos hc (pow_pos (show 0 < s from hs) _)
  refine ⟨w.pull f, hw.pull (analyticAt_const.fun_mul (analyticAt_id.fun_pow n))
    (by simp [f, zero_pow hn.ne']) hp, (he.rescale c hn).congr ?_⟩
  exact Eventually.of_forall (fun s => (X.run_pull w f s 0).symm)

lemma AtOrder.mul (h : X.AtOrder k v) (hn : 0 < n) : X.AtOrder (n*k) v := by
  simpa using h.rescale one_pos hn

lemma atOrder_zero (X : System m) (k : ℕ) : X.AtOrder k 0 :=
  ⟨[], Word.Arc.nil m, Leading.zero k⟩

lemma wordCone_zero (X : System m) : X.WordCone 0 := ⟨1, one_pos, X.atOrder_zero 1⟩

lemma WordCone.add (h : X.WordCone v) (h' : X.WordCone z) : X.WordCone (v+z) := by
  obtain ⟨k, hk, hv⟩ := h
  obtain ⟨n, hn, hz⟩ := h'
  exact ⟨n*k, Nat.mul_pos hn hk, (hv.mul hn).add (by rw [Nat.mul_comm]; exact hz.mul hk)⟩

lemma WordCone.smul (h : X.WordCone v) {c : ℝ} (hc : 0 ≤ c) : X.WordCone (c • v) := by
  rcases hc.eq_or_lt with h₀|hpos
  · rw [← h₀, zero_smul]; exact X.wordCone_zero
  obtain ⟨k, hk, hv⟩ := h
  have hh := hv.rescale (Real.rpow_pos_of_pos hpos ((k:ℝ)⁻¹)) (n := 1) one_pos
  rw [one_mul, Real.rpow_inv_natCast_pow hpos.le hk.ne'] at hh
  exact ⟨k, hk, hh⟩


lemma WordCone.sum {ι : Type*} {s : Finset ι} (f : ι → State)
    (h : ∀ i ∈ s, X.WordCone (f i)) : X.WordCone (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact X.wordCone_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma WordCone.signed_smul (h : X.WordCone v) (g : X.WordCone (-v)) (r : ℝ) :
    X.WordCone (r • v) := by
  rcases le_total 0 r with hr|hr
  · exact h.smul hr
  · simpa using g.smul (neg_nonneg.mpr hr)

theorem order_one_vertex (X : System m) (i : Label m) :
    X.AtOrder 1 (X.vertex i 0) := by
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ id t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (show 0 < t from ht).le
  have hw := Word.Arc.single i analyticAt_id rfl hp
  refine ⟨_, hw, Leading.of_deriv (X.run0_analytic hw.based) (X.run_zero hw.based) ?_⟩
  exact (X.evolve_deriv_zero (corner_cube i)).self_of_nhds

lemma wordCone_vertex (X : System m) (i : Label m) : X.WordCone (X.vertex i 0) :=
  ⟨1, one_pos, X.order_one_vertex i⟩

lemma wordCone_velocity (X : System m) {r : Input m} (hr : InCube r) :
    X.WordCone (X.velocity r 0) := by
  rw [X.velocity_eq_vertices hr]
  exact WordCone.sum _ (fun i _ => (X.wordCone_vertex i).smul ((weight_simplex hr).nonneg i))

lemma wordCone_control (hX : X.drift 0 = 0) (j : Fin m) {r : ℝ} (hr : |r| ≤ 1) :
    X.WordCone (r • X.input j 0) := by
  have hu : InCube (Pi.single j r : Input m) := by
    intro i
    rw [Pi.single_apply]
    split
    · exact hr
    · simp
  simpa [velocity, Pi.single_apply, ite_smul, hX] using X.wordCone_velocity hu

theorem wordCone_of_mem_initialSpace (hX : X.drift 0 = 0) (hv : v ∈ X.initialSpace) :
    X.WordCone v := by
  suffices X.WordCone v ∧ X.WordCone (-v) from this.1
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨by simpa using wordCone_control hX j (r := 1) (by simp),
      by simpa using wordCone_control hX j (r := -1) (by simp)⟩
  | zero => exact ⟨X.wordCone_zero, by simpa using X.wordCone_zero⟩
  | add x y _ _ hx hy =>
    exact ⟨hx.1.add hy.1, by rw [neg_add]; exact hx.2.add hy.2⟩
  | smul r x _ hx =>
    exact ⟨hx.1.signed_smul hx.2 r, by rw [← neg_smul]; exact hx.1.signed_smul hx.2 (-r)⟩

end System
end STLC3
