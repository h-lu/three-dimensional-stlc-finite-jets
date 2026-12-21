/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateGradient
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

variable {n : Axis} {N : ℝ → Axis}

lemma force_slope (L : Space →L[ℝ] ℝ) (hu : 0 < u) (hv : 0 < v)
    (ht : 0 < t) (ha : 0 ≤ a) (h₃ : 0 < L (0,0,1))
    (hn : L (t,a,z) = 0) (hE : L (0,u,0) < 0) (hW : L (v,0,r) < 0) :
    r/v*t < z := by
  rw [gradient_eval] at hn
  rw [gradient_eval,zero_mul,zero_add,zero_mul,add_zero] at hE
  rw [gradient_eval,zero_mul,add_zero] at hW
  have h₂ := neg_of_mul_neg_right hE hu.le
  have hm : L (1,0,0) + r/v * L (0,0,1) < 0 := by
    apply neg_of_mul_neg_right _ hv.le
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hv.ne']
    exact hW
  apply lt_of_mul_lt_mul_right _ h₃.le
  rw [mul_comm (r/v),mul_assoc]
  linarith [mul_neg_of_pos_of_neg ht hm,mul_nonpos_of_nonneg_of_nonpos ha h₂.le]

namespace DualBox
variable (B : DualBox X i j F)

lemma trial (h : Adverse F X i j Q N) (ht : Dial (B.Y.T ∘ Q)) (ha : Dial (B.Y.A ∘ Q))
    (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), B.Y.A (Q s) ≤ 2*B.Y.T (Q s) ∧
      |B.Y.Z (Q s)| ≤ C*B.Y.T (Q s)) :
    Trial B.slope C (B.Y.T ∘ Q) (B.Y.A ∘ Q) (B.Y.Z ∘ Q) := by
  have hq := h.pointed
  have hu := B.inv.upward B.up hq.zero h.normal h.unit
  have hm : Tendsto (B.Y.read ∘ Q) (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto B.Y.read (𝓝 0) (𝓝 0) by simpa using B.Y.analytic.continuousAt.tendsto).comp hq.zero
  refine ⟨ht,ha.analytic,B.Y.height.comp_of_eq h.arc h.zero,?_⟩
  filter_upwards [hu,hm.eventually B.bounds,hq.zero.eventually B.inv.reverse,
    hq.zero.eventually B.inv.pulls,h.negative,hb,ha.positive,ht.radial_pos,ha.radial_pos,
    hq.zero.eventually (B.hold_t.stationary B.Y.time),
    hq.zero.eventually (B.hold_z.stationary B.Y.height),
    hq.zero.eventually (B.hold_a.stationary B.Y.axis),
    radius_deriv hq.known hq.zero B.Y.time,radius_deriv hq.known hq.zero B.Y.axis,
    radius_deriv hq.known hq.zero B.Y.height] with s hup hbd hi hp hn hh hl hdt hda
      h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨⟨hl.le,hh.1⟩,hh.2,?_⟩
  simp only [Function.comp_apply,hi] at hbd
  have h₀ := hp (N s) (radial Q s)
  rw [h₄,h₅,h₆] at h₀
  have he := hp (N s) (X.vertex i (Q s))
  have hw := hp (N s) (X.vertex j (Q s))
  unfold rate at h₁ h₂ h₃
  rw [h₁,h₂] at he
  rw [h₃] at hw
  change B.slope (B.Y.read (Q s)) * _ < _
  rw [slope,hi]
  exact force_slope _ (lt_trans (by norm_num) hbd.1) (lt_trans (by norm_num) hbd.2)
    hdt hda.le hup (h₀.symm.trans hn.1) (he.symm.trans_lt hn.2.1) (hw.symm.trans_lt hn.2.2)

theorem advantages (hc : 1 < C) :
    ∃ P : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (a : ℝ) Q N, Adverse F X i j Q N →
      Dial (B.Y.T ∘ Q) → Dial (B.Y.A ∘ Q) →
      (∀ᶠ s in 𝓝[>] (0:ℝ), B.Y.A (Q s) ≤ 2*B.Y.T (Q s) ∧
        |B.Y.Z (Q s)| ≤ C*B.Y.T (Q s)) →
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ P.sets τ, 0 < F.gain a x (Q s) := by
  obtain ⟨P,hp⟩ := B.gains hc
  refine ⟨P,?_⟩
  filter_upwards [hp] with τ hs a Q N h ht ha hb
  filter_upwards [hs a _ _ _ (B.trial h ht ha hb),h.pointed.zero.eventually B.inv.reverse]
    with s hs he
  change ∃ x ∈ P.sets τ, 0 < F.gain a x (B.I (B.Y.read (Q s))) at hs
  rwa [he] at hs

end DualBox
end MonotoneChart
end STLC3
