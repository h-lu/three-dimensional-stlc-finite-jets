/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T U φ : ℝ → ℝ}

lemma displacement (h : y-x = d • p) (hd : 0 < d)
    (hp : a*‖F.P p‖ < F.Z p) : 0 < F.gain a x y := by
  rw [Frame.gain,← map_sub,norm_sub_rev,← map_sub,h,map_smul,map_smul,norm_smul,
    smul_eq_mul,Real.norm_of_nonneg hd.le,mul_left_comm a,← mul_sub]
  exact mul_pos hd (sub_pos.mpr hp)

/-- A strict height difference at fixed horizontal coordinates gives
positive gain in the original frame, even at arbitrarily small separation. -/
lemma Inverse.gain (h : Inverse Y I L) (hup : L (F.point 0 1) = (0,0,1)) (a : ℝ) :
    ∀ᶠ w in 𝓝 (0:Space × Space),
      w.1.1 = w.2.1 → w.1.2.1 = w.2.2.1 → w.2.2.2 < w.1.2.2 →
      0 < F.gain a (I w.2) (I w.1) := by
  obtain ⟨D,hD,hD₀,he⟩ := Average.factor h.regular
  let V := fun p => D p (0,0,1)
  have hv : AnalyticAt ℝ V 0 := analytic_eval hD analyticAt_const
  have h₀ : V 0 = F.point 0 1 := by
    rw [show V 0 = D 0 (0,0,1) from rfl,hD₀,h.differential.fderiv,← hup]
    exact L.symm_apply_apply _
  have ht := hv.continuousAt.tendsto
  rw [h₀] at ht
  have hp := ((tendsto_const_nhds (x := a)).mul
    (((F.P.continuous.tendsto _).comp ht).norm)).eventually_lt
    ((F.Z.continuous.tendsto _).comp ht) (by simp)
  filter_upwards [he,hp] with w hw hh ht ha hz
  refine displacement (p := V w) ?_ (sub_pos.mpr hz) hh
  have hs : w.1-w.2 = (w.1.2.2-w.2.2.2) • ((0,0,1):Space) := by
    ext <;> simp [ht,ha]
  rw [hw,hs,map_smul]

lemma within_strip (h : Dial T) (ha : ∀ᶠ s in 𝓝[>] (0:ℝ), A s ∈ Icc 0 (2*T s))
    {P : Space → Prop} (hp : ∀ᶠ w in 𝓝 (0:Space), P w) (C : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ C*T s → P (T s,A s,z) := by
  filter_upwards [h.tends.eventually (onStrip C hp),ha] with s hs ht
  exact hs _ ht

theorem DualBox.gains (B : DualBox X i j F) (hc : 1 < C) :
    ∃ P : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (a : ℝ) T A Z, Trial B.slope C T A Z →
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ P.sets τ, 0 < F.gain a x (B.I (T s,A s,Z s)) := by
  obtain ⟨P,hp⟩ := B.trials hc
  refine ⟨P,?_⟩
  filter_upwards [hp] with τ hh a T A Z h
  have ht := B.inv.gain B.up a
  rw [show (0:Space × Space) = (0,0) from rfl,nhds_prod_eq] at ht
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp ht
  have ha := h.side.mono fun _ h => h.1
  filter_upwards [hh _ _ _ h,h.side,within_strip h.time ha (eventually_mem_set.mpr hU) C,
    within_strip h.time ha (eventually_mem_set.mpr hV) C] with s hs ht hu hv
  obtain ⟨z,hz,hl,hx⟩ := hs
  exact ⟨_,hx,hUV (show ((T s,A s,Z s),(T s,A s,z)) ∈ U ×ˢ V from
    ⟨hu _ ht.2.1,hv z hz⟩) rfl rfl hl⟩

end MonotoneChart
end STLC3
