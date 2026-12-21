/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileLocal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation STLC3.System System.Cut Motion Motion.Profile

variable {n : ℕ} {X : System n} {M : Pattern} {x y e : State}
    {K B τ C η ε σ c b w ρ s t r m : ℝ} {f a k : ℝ → ℝ}

namespace Duo
variable {D : Duo X}

variable {h ζ θ δ : ℝ} {W : Row} {p q : Pair} {J : Space → State}
    {Y : ℝ → ℝ}

variable {S : Set Pair} {u v : ℝ}

structure Domain (D : Duo X) (J : Space → State) (W : Row) (e : State)
    (B σ h ζ r : ℝ) (S : Set Pair) : Prop where
  bound : 0 < B
  scale : 0 ≤ σ
  height : 0 < h
  near : ∀ p ∈ S, ‖J (point W p)‖ < r
  field : ∀ p ∈ S, ChartAt D J W e B σ h ζ p

lemma rescale_error (hc : ChartAt D J W e B σ h ζ (a (w*s),Y (w*s)))
    (he : ReferenceAt W η c b θ a Y (w*s)) (hk : 0 ≤ θ) (hw : 0 ≤ w) :
    ‖w • deriv (curve J W a Y) (w*s)-
      ((w*b) • X.velocity D.v (curve J W a Y (w*s))+
       (w*c*σ) • X.velocity D.u (curve J W a Y (w*s)))-
      (w*(h*θ)) • e‖ ≤ (ζ+η*B)*(w*(h*θ)) := by
  rw [mul_assoc w c σ,← smul_smul,← smul_smul w (c*σ),← smul_add,
    ← smul_smul w (h*θ),← smul_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_left (error hc he hk) hw).trans_eq (by ring)

theorem Domain.run (H : D.Domain J W e B σ h ζ r S)
    (hd : D.Enables M e ε (ζ+η*B) r τ) (hK : 1 ≤ K) (hB : C*B ≤ K) (ht : K*u ≤ τ)
    (P : Piece W M S η C u m p q w c b f a Y k) :
    Hit (D.test M) τ e ε (h*m) (J (point W p)) (J (point W q)) := by
  let Q := fun s => curve J W a Y (w*s)
  have hw := P.duration.1
  have hi : MapsTo (fun s => w*s) UnitTime (Icc 0 w) :=
    fun s hs => ⟨mul_nonneg hw.le hs.1,mul_le_of_le_one_right hw.le hs.2⟩
  have h₀ : Q 0 = J (point W p) := by simp [Q,curve,P.start]
  have h₁ : Q 1 = J (point W q) := by simp [Q,curve,P.finish]
  have hh (s : ℝ) (hs : s ∈ UnitTime) := H.field _ (P.inside _ (hi hs))
  have hc : c*σ ≤ K*D.capacity (Q 0) := by
    rw [h₀]
    have hP : p ∈ S := by rw [← P.start]; exact P.inside _ (left_mem_Icc.mpr hw.le)
    refine (mul_le_mul_of_nonneg_left (H.field _ hP).capacity P.scale.1).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right P.scale.2 H.bound.le).trans hB)
      (D.capacity_nn _)
  obtain ⟨z,hz,he⟩ := arrange P.pattern hw hK
    ((mul_le_mul_of_nonneg_left P.duration.2 (zero_le_one.trans hK)).trans ht)
    (mul_nonneg P.scale.1 H.scale) hc P.switch
  rw [← h₀,← h₁]
  refine hd.play (A := fun s => w • deriv (curve J W a Y) (w*s))
    (k := fun s => w*(h*k (w*s))) hz (fun s hs => H.near _ (P.inside _ (hi hs))) ?_ ?_ ?_ ?_
  · exact continuousOn_const.mul (continuousOn_const.mul (P.vertical.comp
      (continuous_const.mul continuous_id).continuousOn hi))
  · intro s hs
    obtain ⟨hk,hm⟩ := P.positive _ (hi hs)
    exact ⟨mul_nonneg hw.le (mul_nonneg H.height.le hk),
      (mul_le_mul_of_nonneg_left hm H.height.le).trans_eq (by ring)⟩
  · intro s hs
    have hy := (velocity (hh s hs) (P.equation _ (hi hs))).differentiableAt.hasDerivAt
    have hi' : HasDerivAt (fun t => w*t) w s := by simpa using (hasDerivAt_id' s).const_mul w
    exact (hy.scomp s hi').hasDerivWithinAt
  intro s hs
  rw [he s hs]
  exact rescale_error (hh s hs) (P.equation _ (hi hs)) (P.positive _ (hi hs)).1 hw.le


theorem Domain.step (H : D.Domain J W e B σ h ζ r S)
    (hd : D.Enables M e ε (ζ+η*B) r τ) (hK : 1 ≤ K) (hB : C*B ≤ K) (ht : K*u ≤ τ)
    (P : Step W M S η C u m p q) :
    Hit (D.test M) τ e ε (h*m) (J (point W p)) (J (point W q)) := by
  rcases P with ⟨rfl,hp,rfl⟩|⟨w,c,b,f,a,Y,k,hP⟩
  · rw [mul_zero]
    exact Hit.idle (hd.idle _ (H.near _ hp)) _ _
  exact H.run hd hK hB ht hP

end Duo
end Comparison
end STLC3
