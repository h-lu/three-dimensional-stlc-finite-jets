/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplayRadius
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

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


open Study Study.ContactSequence

lemma MarkedJoin.replay (h : MarkedJoin X F a B t δ (5*η) r p q)
    (hs : ReplayRadius X F B t δ) (hη : 33*η ≤ δ/2)
    (hp : ‖p‖ ≤ δ/2) (hx : ‖p₁-p‖ ≤ η) (hy : ‖q-p₁‖ ≤ η) :
    ∃ i, X.speed (T F a) i ≠ 0 ∧ ∃ e ∈ B.pieces, r^2 ≤ t*e.2.1 ∧
      ∃ z, OppositePoint F a δ z ∧
      ‖B.first X i ((t,e),0,p₁)-z‖ ≤ 33*η ∧
      ‖B.last ((t,e),0,B.first X i ((t,e),0,p₁))-p₁‖ ≤ 72*η := by
  obtain ⟨i,hi,d,hd,u,v,z,hu,hv,hz,⟨b,hb,he⟩,hleg,⟨c,hc,hc'⟩,⟨g,hg,hg'⟩⟩ := h
  have hn := (norm_nonneg _).trans hx
  have ht := hs.time
  have hθ : d/t ∈ Icc 0 1 :=
    ⟨div_nonneg ((sq_nonneg _).trans hd.1) ht.le,(div_le_one ht).mpr hd.2⟩
  let e : Pack.Pieces E := (b,d/t,c,g)
  have hθ' : t*(d/t) = d := mul_div_cancel₀ _ ht.ne'
  have hm : ‖B.eval ((t,b),p₁)-u‖ ≤ 7*η :=
    (hs.stable.follow hb hp (by linarith only [hη,hn]) hx he).trans_eq (by ring)
  have hl : ‖(Pack.vertex X i).eval ((t,d/t),u)-v‖ ≤ 0 := by
    change ‖leg X i (u,t*(d/t))-v‖ ≤ 0
    rw [hθ',hleg,sub_self,norm_zero]
  have hj : ‖B.mark X i ((t,e),0,p₁)-v‖ ≤ 14*η := by
    unfold Pack.mark Pack.duration
    rw [add_zero]
    exact ((hs.vertex i).follow hθ hu (by linarith only [hn,hη]) hm hl).trans_eq (by ring)
  have hk : ‖B.first X i ((t,e),0,p₁)-z‖ ≤ 33*η :=
    (hs.stable.follow hc hv (by linarith only [hn,hη]) hj hc').trans_eq (by ring)
  refine ⟨i,hi,e,⟨hb,hθ,hc,hg⟩,hd.1.trans_eq hθ'.symm,z,hz,hk,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ q _).trans
    ((add_le_add (hs.stable.follow hg hz.1 hη hk hg') hy).trans_eq (by ring))

def replayCost (F : Frame) := 33*‖F.P‖+72

lemma replayCost_pos (F : Frame) : 0 < replayCost F := by unfold replayCost; positivity

lemma MarkedJoin.cost {A : Study} (h : MarkedJoin X A.frame a B t δ (5*η) r p q)
    (ha : A.dir = direction a) (hs : ReplayRadius X A.frame B t δ) (hη : 33*η ≤ δ/2)
    (hp : ‖p‖ ≤ δ/2) (hx : ‖A.atRay r z-p‖ ≤ η) (hy : ‖q-A.atRay r z‖ ≤ η) :
    ∃ i, (∀ b : ℝ, A.frame.P (X.vertex i 0) ≠ b • A.dir) ∧
      ∃ e ∈ B.witnesses, B.cost A X i (((t,r),z),e) ≤ replayCost A.frame * η := by
  obtain ⟨i,hi,e,he,hd,w,hw,h₁,h₂⟩ := h.replay hs hη hp hx hy
  have hn := (norm_nonneg _).trans hx
  have hb : |Y A.frame w| ≤ 1 := by
    have hδ := hs.size
    exact ((Y A.frame).le_opNorm w).trans ((mul_le_mul_of_nonneg_left
      (hw.1.trans (half_le_self hδ.le)) (norm_nonneg _)).trans hs.axis)
  refine ⟨i,fun b hh => hi (move_x (by rw [ha] at hh; exact hh)),
      (e,Y A.frame w),⟨he,(abs_le.mp hb).1,hw.2.2.le⟩,?_⟩
  have hh : 72*η ≤ replayCost A.frame*η := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) hn
  refine max_le (max_le ?_ (h₂.trans hh)) ((sub_nonpos.mpr hd).trans
    ((mul_nonneg (by norm_num) hn).trans hh))
  let v := B.first X i ((t,e),0,A.atRay r z)
  change ‖A.frame.P v - Y A.frame w • A.dir‖ ≤ _
  rw [ha,← horizontal_iff.mp hw.2.1,← map_sub]
  refine (A.frame.P.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans ?_)
  unfold replayCost
  linarith only [hn]

end Cut
end System
end STLC3
