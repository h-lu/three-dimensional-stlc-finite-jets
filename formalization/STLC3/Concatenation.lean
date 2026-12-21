/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Segments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Finite concatenation on a common neighborhood

Solutions are restrictions of one actual trajectory, including the endpoints
of pieces of zero length. No assumption on pointwise derivatives at a switch.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

variable {m : ℕ} {X : System m} {a b : State} {p q : ℝ → State}
  {u v : Control m} {s t T : ℝ}

def Signal.join (u v : Signal m) (s : ℝ) : Signal m :=
  ⟨fun z => if z ≤ s then u z else v (z - s),
    Measurable.ite measurableSet_Iic u.measurable
      (v.measurable.comp (measurable_id.sub_const s)),
    fun z => by split; exact u.cube _; exact v.cube _⟩

def Signal.constant (v : Input m) (hv : InCube v) : Signal m :=
  ⟨fun _ => v, measurable_const, fun _ => hv⟩

namespace System

theorem Solves.join (B : Region X)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : Admissible u s) (hv : Admissible v t)
    (hp : X.Solves u a s p) (hq : X.Solves v (p s) t q)
    (hpB : ∀ z ∈ Icc 0 s, ‖p z‖ ≤ B.r) (hqB : ∀ z ∈ Icc 0 t, ‖q z‖ ≤ B.r)
    (ha : ‖a‖ + B.M * (s + t) ≤ B.r) (hk : B.K * (s + t) ≤ 1/2) :
    ∃ (w : Signal m) (f : ℝ → State), X.Solves w.val a (s+t) f ∧
      EqOn f p (Icc 0 s) ∧ (∀ z ∈ Icc 0 t, f (z+s) = q z) ∧
      ∀ z ∈ Icc 0 (s+t), ‖f z‖ ≤ B.r := by
  obtain ⟨u', hu'⟩ := hu.signal
  obtain ⟨v', hv'⟩ := hv.signal
  let w := u'.join v' s
  have hw := w.admissible (s+t)
  obtain ⟨f, hf, hfB⟩ := B.solve (add_nonneg hs ht) hw ha hk
  have hs' := le_add_of_nonneg_right (a := s) ht
  have ht' := le_add_of_nonneg_left (a := t) hs
  have h₁ : X.Solves u'.val a s f := by
    apply (hf.restrict (show s ∈ Icc 0 (s+t) from ⟨hs, hs'⟩)).replace
    intro r hr
    exact ite_eq_left hr.2.le
  have he := h₁.agree (hp.change_control hu') B (u'.admissible _)
    ((mul_le_mul_of_nonneg_left hs' B.Kpos.le).trans hk)
    (fun z hz => hfB z (Icc_subset_Icc_right hs' hz)) hpB
    (left_mem_Icc.mpr hs) (hf.initial.trans hp.initial.symm)
  have h₂ : X.Solves v'.val (f s) t (fun r => f (r+s)) := by
    apply hf.segment B hw hfB hs ht le_rfl
    intro r hr
    change (if r + s ≤ s then u' (r+s) else v' (r + s - s)) = v' r
    rw [ite_eq_right (by linarith [hr.1]), add_sub_cancel_right]
  refine ⟨w, f, hf, he, ?_, hfB⟩
  have hh : (fun r => f (r+s)) 0 = q 0 := by
    simp only [zero_add, hq.initial, he (right_mem_Icc.mpr hs)]
  exact fun _ hr => h₂.agree (hq.change_control hv') B (v'.admissible _)
    ((mul_le_mul_of_nonneg_left ht' B.Kpos.le).trans hk)
    (fun z hz => hfB _ ⟨add_nonneg hz.1 hs, by linarith [hz.2]⟩)
    hqB (left_mem_Icc.mpr ht) hh hr

lemma Region.zero_small (B : Region X) (ht : T < B.horizon) :
    ‖(0 : State)‖ + B.M * T < B.r :=
  B.short ht (by rw [norm_zero]; exact (half_pos B.rpos).le)

theorem follow (B : Region X) (ht : 0 ≤ t) (hT : s + t < B.horizon)
    (ha : a ∈ X.reachable s) (hu : Admissible u t)
    (hq : X.Solves u a t q) (hqb : ∀ r ∈ Icc 0 t, ‖q r‖ ≤ B.r) :
    q t ∈ X.reachable (s+t) := by
  obtain ⟨d, hd, hds, v, p, hv, hp, he⟩ := ha
  have hs := hds.trans_lt ((le_add_of_nonneg_right ht).trans_lt hT)
  have hdt := (add_le_add_left hds t).trans_lt hT
  subst a
  obtain ⟨w, f, hf, _, hg, _⟩ := Solves.join B hd ht hv hu hp hq
    (fun r hr => (hp.stays B hv (B.zero_small hs) r hr).le) hqb
    (B.zero_small hdt).le (B.short_lip hdt)
  exact ⟨d+t, add_nonneg hd ht, add_le_add_left hds _, w.val, f, w.admissible _, hf,
    by rw [add_comm]; exact hg t (right_mem_Icc.mpr ht)⟩


/-- Concatenation is additive to first order even when one displacement is
obtained by an arbitrary measurable signal of much longer duration. -/
theorem reachable_add (B : Region X) (hT : s + t < B.horizon)
    (ha : a ∈ X.reachable s) (hb : b ∈ X.reachable t) :
    ∃ c ∈ X.reachable (s + t), ‖c - (a + b)‖ ≤ B.K * (2 * ‖a‖) * t := by
  obtain ⟨d, hd, hdt, v, p, hv, hp, he⟩ := hb
  have ht := hd.trans hdt
  have hs : 0 ≤ s := by obtain ⟨_, h₁, h₂, _⟩ := ha; exact h₁.trans h₂
  have ht' := (le_add_of_nonneg_left hs).trans_lt hT
  have hs' := (le_add_of_nonneg_right ht).trans_lt hT
  have hma : ‖a‖ ≤ B.M * s := by
    have h := reachable_subset B (by simpa using B.zero_small hs') ha
    simpa using h
  have hshort := (add_le_add_right hdt s).trans_lt hT
  have hsmall : ‖a‖ + B.M * d ≤ B.r := by
    have h := B.zero_small hshort
    rw [norm_zero, zero_add, mul_add] at h
    exact (add_le_add hma le_rfl).trans h.le
  have hk := B.short_lip (hdt.trans_lt ht')
  obtain ⟨q, hq, hqB⟩ := B.solve hd hv hsmall hk
  have hqb := follow B hd hshort ha hv hq hqB
  refine ⟨q d, X.reachable_mono (add_le_add_right hdt _) hqb, ?_⟩
  have hi := hq.flow_increment hp B hv hk hqB
    (fun r hr => (hp.stays B hv (B.zero_small (hdt.trans_lt ht')) r hr).le)
    (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd)
  rw [hq.initial, hp.initial, sub_zero, he, sub_zero, abs_of_nonneg hd,
    sub_sub, add_comm b] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hdt (mul_nonneg B.Kpos.le (by positivity)))

/-- The first term of a constant-control word, uniformly on the entire cube. -/
theorem constant_step (B : Region X) (hT : 0 ≤ T) (ht : T < B.horizon)
    {v : Input m} (hv : InCube v) :
    ∃ q ∈ X.reachable T, ‖q - T • X.velocity v 0‖ ≤ B.K * B.M * T^2 := by
  let w := Signal.constant v hv
  have hu := w.admissible T
  obtain ⟨q, hq, hb⟩ := B.solve hT hu (B.zero_small ht).le (B.short_lip ht)
  refine ⟨q T, ⟨T, hT, le_rfl, w.val, q, hu, hq, rfl⟩, ?_⟩
  have eq := hq.integral B hu hb (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
  rw [hq.initial, sub_zero] at eq
  have he : T • X.velocity v 0 = ∫ _r in (0:ℝ)..T, X.velocity v 0 := by
    rw [intervalIntegral.integral_const, sub_zero]
  rw [eq, he, ← intervalIntegral.integral_sub
    (B.integrable hT hu hq.continuousOn hb) intervalIntegrable_const]
  have hbound (r : ℝ) (hr : r ∈ uIoc 0 T) :
      ‖X.velocity (w r) (q r) - X.velocity v 0‖ ≤ B.K * (B.M * T) := by
    have hr' : r ∈ Icc 0 T := by simpa [uIcc_of_le hT] using (uIoc_subset_uIcc hr)
    have h := B.lip hv (hb r hr') (p := 0) (by simpa using B.rpos.le)
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((hq.from_zero B hu
      (by simpa using B.zero_small ht) hr').trans (mul_le_mul_of_nonneg_left hr'.2 B.Mpos.le))
      B.Kpos.le)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  rw [sub_zero, abs_of_nonneg hT]
  exact le_of_eq (by ring)

end System
end STLC3
