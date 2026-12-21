/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ZeroLoops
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

variable {M : Move} {K L δ γ s : ℝ}

/-- A permitted displacement of the ray coordinates. -/
def Link (A : Study) (M : Move) (t r z q w : ℝ) :=
  M.upto (t,A.atRay r z,A.atRay q w)

lemma Link.mono (h : A.Link M s r z q w) (hs : s ≤ t) : A.Link M t r z q w :=
  Move.upto_mono hs h

/-- Two steps ending above the same horizontal point cannot lower the height. -/
def Safe (A : Study) (M : Move) (t r z : ℝ) :=
  ∀ q w v, A.Link M t r z q w → A.Link M t q w r v → z ≤ v

lemma ContactSequence.safe (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hm : M.Valid X A.frame.Z) :
    ∀ᶠ p in H.band, A.Safe M p.1.1 p.1.2 p.2 := by
  filter_upwards [H.band_no_gain ha hc ho hX hfail (hm.upto.seq hm.upto) one_pos,
    H.band_eps.eventually self_mem_nhdsWithin] with p hp ht q w v h₁ h₂
  have h := hp (A.atRay p.1.2 v)
    ⟨p.1.1,right_mem_Icc.mpr (le_of_lt ht),A.atRay q w,h₁,h₂⟩
  simpa only [Frame.gain,centre,A.height,A.plane,sub_self,norm_zero,mul_zero,sub_zero,
    sub_nonpos] using h

/-- The estimate in (looptaylor), formulated with endpoint existence.
All three variations of the initial radius, initial height and target
radius can be chosen simultaneously, with either sign. -/
structure Support (A : Study) (M : Move) (t r z a K δ : ℝ) : Prop where
  pos : 0 < K
  small : 0 < δ
  bound : |a| ≤ K
  step : ∀ u v h : ℝ, |u|+|v|+|h| ≤ δ →
    ∃ w, A.Link M t (r+u) (z+v) (r+u+h) w ∧
      r*|w-(z+v+a*h)| ≤ K*(|u|+|v|+|h|)^2

namespace Support

lemma mono (h : A.Support M s r z a K δ) (hs : s ≤ t) (hK : K ≤ L) :
    A.Support M t r z a L δ := by
  refine ⟨h.pos.trans_le hK,h.small,h.bound.trans hK,?_⟩
  intro u v d hd
  obtain ⟨w,hw,he⟩ := h.step u v d hd
  exact ⟨_,hw.mono hs,he.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))⟩

lemma move (hs : A.Support M t r z a K δ) (hh : |h| ≤ δ) :
    ∃ w, A.Link M t r z (r+h) w ∧ r*|w-(z+a*h)| ≤ K*|h|^2 := by
  simpa only [abs_zero,add_zero,zero_add] using hs.step 0 0 h (by simpa using hh)

lemma turn (h₁ : A.Support M t r z a K δ) (h₂ : A.Support M t r w b K γ)
    (hr : 0 < r) (hs : A.Safe M t r z) (hz : |z-w| ≤ |h|)
    (hk : K*|h| ≤ r) (hd : |h| ≤ δ) (hg : (K+4)*|h| ≤ γ) :
    0 ≤ r*(a-b)*h + K*(1+(K+4)^2)*|h|^2 := by
  obtain ⟨y,hy,he⟩ := h₁.move hd
  have hq : |y-(z+a*h)| ≤ |h| := by
    apply le_of_mul_le_mul_left _ hr
    rw [sq,← mul_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  have hv : |h|+|y-w|+|-h| ≤ (K+4)*|h| := by
    have : |y-w| ≤ |y-(z+a*h)| + (|z-w|+|a*h|) := by
      refine (abs_sub_le _ (z+a*h) _).trans (add_le_add_right ?_ _)
      rw [add_sub_right_comm]
      exact abs_add_le ..
    rw [abs_neg]
    rw [abs_mul] at this
    linarith only [this,hz,hq,mul_le_mul_of_nonneg_right h₁.bound (abs_nonneg h)]
  obtain ⟨x,hx,hh⟩ := h₂.step h (y-w) (-h) (hv.trans hg)
  rw [add_sub_cancel,add_neg_cancel_right] at hx
  have hh' := hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hv 2) h₁.pos.le)
  have h₃ := (mul_le_mul_of_nonneg_left (le_abs_self _) hr.le).trans he
  have h₄ := (mul_le_mul_of_nonneg_left (le_abs_self _) hr.le).trans hh'
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left (hs _ _ _ hy hx) hr.le]

lemma compare (h₁ : A.Support M t r z a K δ) (h₂ : A.Support M t r w b K γ)
    (hr : 0 < r) (hs : A.Safe M t r z) (hd : 0 < d) (hz : |z-w| ≤ d)
    (hk : K*d ≤ r) (hδ : d ≤ δ) (hγ : (K+4)*d ≤ γ) :
    r*|a-b| ≤ K*(1+(K+4)^2)*d := by
  have hh : ∀ h, |h| = d → 0 ≤ r*(a-b)*h + K*(1+(K+4)^2)*d^2 := by
    intro h he
    have ha := h₁.turn h₂ (h := h) hr hs (by rwa [he]) (by rwa [he]) (by rwa [he])
      (by rwa [he])
    rwa [he] at ha
  apply le_of_mul_le_mul_right _ hd
  rw [mul_assoc r,← abs_of_pos hd,← abs_mul,← abs_of_pos hr,← abs_mul]
  rw [abs_of_pos hd]
  exact abs_le.mpr ⟨by linarith only [hh d (abs_of_pos hd)],
    by linarith only [hh (-d) (by rw [abs_neg,abs_of_pos hd])]⟩


lemma unique (h₁ : A.Support M t r z a K δ) (h₂ : A.Support M t r z b L γ)
    (hr : 0 < r) (hs : A.Safe M t r z) : a = b := by
  let B := max K L
  have ht (C : ℝ) : Tendsto (fun d : ℝ => C*d) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto (fun d => C*d) (𝓝 (0:ℝ)) (𝓝 (C*0)) from
          (continuous_const.mul continuous_id).tendsto _))
  have he : r*|a-b| ≤ 0 := by
    apply ge_of_tendsto ((ht (B*(1+(B+4)^2))))
    filter_upwards [(ht B).eventually_lt_const hr,(ht (B+4)).eventually_lt_const h₂.small,
      Ioo_mem_nhdsGT h₁.small] with d hb hg hd
    exact (h₁.mono le_rfl (le_max_left ..)).compare (h₂.mono le_rfl (le_max_right ..))
      hr hs hd.1 (by simpa using hd.1.le) hb.le hd.2.le hg.le
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right he hr))

end Support

end Study
end System
end STLC3
