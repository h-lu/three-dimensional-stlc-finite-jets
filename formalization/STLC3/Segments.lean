/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Reachable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

variable {m : ℕ} {u v : Control m} {s t T : ℝ}

/-- A convenient Borel representative of a control. The main statement only
requires Lebesgue measurability on the actual time interval. -/
structure Signal (m : ℕ) where
  val : Control m
  measurable : Measurable val
  cube : ∀ t, InCube (val t)

instance : CoeFun (Signal m) (fun _ => Control m) := ⟨Signal.val⟩

lemma Signal.admissible (w : Signal m) (T : ℝ) : Admissible w.val T :=
  ⟨w.measurable.aemeasurable, fun t _ => w.cube t⟩

def Signal.still (m : ℕ) : Signal m where
  val := 0
  measurable := measurable_const
  cube := fun _ _ => by simp

lemma measurableSet_cube : MeasurableSet {x : Input m | InCube x} := by
  have h : {x : Input m | InCube x} = ⋂ i : Fin m, {x : Input m | |x i| ≤ 1} :=
    Set.ext fun _ => by simp [InCube]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_le ((continuous_apply i : Continuous (fun x : Input m => x i)).abs.measurable) measurable_const

lemma normalize_control (h : AEMeasurable u (volume.restrict (Icc 0 T)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 T), InCube (u t)) :
    ∃ w : Signal m, u =ᵐ[volume.restrict (Icc 0 T)] w.val := by
  classical
  let f := h.mk u
  let v : Control m := fun t => if InCube (f t) then f t else 0
  have hv : Measurable v := Measurable.ite (h.measurable_mk measurableSet_cube)
    h.measurable_mk measurable_const
  have hb (t) : InCube (v t) := by
    unfold v
    split
    · assumption
    · intro i; simp
  refine ⟨⟨v, hv, hb⟩, ?_⟩
  filter_upwards [hc, h.ae_eq_mk] with t ht he
  change u t = f t at he
  simp [v, ← he, ht]

lemma Admissible.signal (h : Admissible u T) :
    ∃ w : Signal m, u =ᵐ[volume.restrict (Icc 0 T)] w.val := by
  apply normalize_control h.1
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact h.2 t ht

lemma ae_skip (b : ℝ) : ∀ᵐ t : ℝ, t ≠ b := by
  rw [ae_iff]
  simp

namespace System

variable {X : System m} {p q : ℝ → State} {a b : State}

lemma Solves.change_control (hq : X.Solves u a T q)
    (he : u =ᵐ[volume.restrict (Icc 0 T)] v) : X.Solves v a T q := by
  refine ⟨hq.initial, hq.ac, ?_⟩
  filter_upwards [hq.equation, he] with t ht heq
  rwa [← heq]

lemma Solves.replace (hq : X.Solves u a T q) (he : EqOn u v (Ioo 0 T)) :
    X.Solves v a T q := by
  apply hq.change_control
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (ae_skip 0),
    ae_restrict_of_ae (ae_skip T)] with r hr h₁ h₂
  exact he ⟨lt_of_le_of_ne hr.1 (Ne.symm h₁), lt_of_le_of_ne hr.2 h₂⟩

lemma still_solves (hX : X.drift 0 = 0) (T : ℝ) :
    X.Solves 0 0 T (fun _ => 0) := by
  refine ⟨rfl, (contDiff_const (n := 1) (𝕜 := ℝ)).contDiffOn.absolutelyContinuousOnInterval, ?_⟩
  exact Eventually.of_forall fun t => by simpa [velocity, hX] using hasDerivAt_const t (0 : State)

lemma Solves.lip (hq : X.Solves u a T q) (B : Region X) (hu : Admissible u T)
    (hb : ∀ r ∈ Icc 0 T, ‖q r‖ ≤ B.r) : LipschitzOnWith ⟨B.M, B.Mpos.le⟩ q (Icc 0 T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro r hr z hz
  rw [dist_eq_norm, Real.dist_eq]
  exact hq.step B hu hb hz hr

/-- Read a subinterval with its own time origin. The boundary values of the
control are free. -/
lemma Solves.segment (hq : X.Solves u a T q) (B : Region X) (hu : Admissible u T)
    (hb : ∀ r ∈ Icc 0 T, ‖q r‖ ≤ B.r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ T)
    (hv : ∀ r ∈ Ioo 0 t, u (r + s) = v r) :
    X.Solves v (q s) t (fun r => q (r + s)) := by
  have hm (r : ℝ) (hr : r ∈ Icc 0 t) : r + s ∈ Icc 0 T :=
    ⟨add_nonneg hr.1 hs, by linarith [hr.2]⟩
  refine ⟨by simp, ?_, ?_⟩
  · apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨B.M, B.Mpos.le⟩)
    rw [uIcc_of_le ht]
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr z hz
    simpa only [dist_add_right] using (hq.lip B hu hb).dist_le_mul _ (hm r hr) _ (hm z hz)
  · rw [ae_restrict_iff' measurableSet_Icc]
    have he := (measurePreserving_add_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Icc).mp hq.equation)
    filter_upwards [he, ae_skip 0, ae_skip t] with r hr h₁ h₂ hr'
    have hw := hv r ⟨lt_of_le_of_ne hr'.1 (Ne.symm h₁), lt_of_le_of_ne hr'.2 h₂⟩
    have hd := (hr (hm r hr')).scomp r ((hasDerivAt_id' r).add_const s)
    simpa only [one_smul, Function.comp_def, hw] using hd

lemma Solves.agree (hq : X.Solves u a T q) (hp : X.Solves u b T p)
    (B : Region X) (hu : Admissible u T) (hk : B.K * T ≤ 1 / 2)
    (hqB : ∀ r ∈ Icc 0 T, ‖q r‖ ≤ B.r) (hpB : ∀ r ∈ Icc 0 T, ‖p r‖ ≤ B.r)
    (hs : s ∈ Icc 0 T) (he : q s = p s) : EqOn q p (Icc 0 T) := by
  intro t ht
  simpa [he, sub_eq_zero] using hq.compare hp B hu hk hqB hpB (D := 0) le_rfl (by simp) hs ht


/-- Exact-time reachability on the common small horizon. The waiting takes
place at the equilibrium before the chosen trajectory starts. -/
theorem exact_time (B : Region X) (hX : X.drift 0 = 0) (ht : T < B.horizon)
    (hx : a ∈ X.reachable T) :
    ∃ (w : Signal m) (p : ℝ → State), X.Solves w.val 0 T p ∧ p T = a := by
  obtain ⟨τ, hτ, hT, u, q, hu, hq, he⟩ := hx
  obtain ⟨v, hv⟩ := hu.signal
  let d := T - τ
  have hd : 0 ≤ d := sub_nonneg.mpr hT
  have hdT : d ≤ T := sub_le_self T hτ
  have heq : d + τ = T := sub_add_cancel _ _
  let w : Signal m :=
    ⟨fun r => if r ≤ d then 0 else v (r - d),
      Measurable.ite measurableSet_Iic measurable_const
        (v.measurable.comp (measurable_id.sub_const d)), fun r => by
          split
          · intro i; simp
          · exact v.cube _⟩
  have ha : ‖(0 : State)‖ ≤ B.r / 2 := by rw [norm_zero]; exact (half_pos B.rpos).le
  obtain ⟨p, hp, hb⟩ := B.solve (hτ.trans hT) (w.admissible T)
    (B.short ht ha).le (B.short_lip ht)
  have hwait : X.Solves 0 0 d p := by
    apply (hp.restrict (show d ∈ Icc 0 T from ⟨hd, hdT⟩)).replace
    intro r hr
    exact ite_eq_left hr.2.le
  have hdt := hdT.trans_lt ht
  have hzero : p d = 0 := B.unique (admissible_zero m d)
    (B.short hdt ha) (B.short_lip hdt) hwait (still_solves hX d) (right_mem_Icc.mpr hd)
  have hseg : X.Solves v.val (p d) τ (fun r => p (r + d)) := by
    refine hp.segment B (w.admissible T) hb hd hτ heq.le ?_
    intro r hr
    change (if r + d ≤ d then 0 else v (r + d - d)) = v r
    rw [ite_eq_right (by linarith [hr.1]), add_sub_cancel_right]
  rw [hzero] at hseg
  have hτt := hT.trans_lt ht
  have hl := B.unique (v.admissible τ) (B.short hτt ha) (B.short_lip hτt)
    hseg (hq.change_control hv) (right_mem_Icc.mpr hτ)
  refine ⟨w, p, hp, ?_⟩
  change p (τ + d) = q τ at hl
  rwa [add_comm, heq, he] at hl

end System
end STLC3
