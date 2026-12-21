/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarkedJoin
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


lemma height_short (hr : 0 < r) (hy : Y F p = r) (hz : Y F q < 0)
    (hε : ‖Y F‖*(3*ε) ≤ 1) (hb : ‖q-p‖ ≤ 3*ε*r) : False := by
  have hu : Y F p - Y F q ≤ ‖Y F‖ * ‖q-p‖ := by
    rw [← map_sub,norm_sub_rev]
    exact (le_abs_self _).trans ((Y F).le_opNorm _)
  have hh := hu.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  rw [← mul_assoc,hy] at hh
  linarith only [hh,hz,mul_le_mul_of_nonneg_right hε hr.le]

def NearLeg (X : System m) (L : Axis) (t r C ε : ℝ) (N : ℕ) (p : ℝ → State) :=
  ∀ u v, Boundaries N u v → ‖p u‖ ≤ C*r → ShortOrMarked X L t r p u v ε

def EndVisit (F : Frame) (a r : ℝ) (N : ℕ) (p : ℝ → State) (s : ℝ) :=
  s ∈ Icc (0:ℝ) N ∧ Visit F a (p s) ∧ Y F (p s) = r

def Matched (F : Frame) (M N : ℕ) (p q : ℝ → State) (η : ℝ) :=
  ∀ u ∈ Icc (0:ℝ) M, ∀ v ∈ Icc (0:ℝ) N, F.P (p u) = F.P (q v) → ‖p u-q v‖ ≤ η

theorem Connects.mark (h : Connects F a M N q' p' r) (hr : 0 < r) (he : 0 < ε)
    (hε : ‖Y F‖*(3*ε) ≤ 1) (hh : η ≤ ε*r)
    (hp : Plays B t δ η N p') (hq : Plays B t δ η M q')
    (hm : Matched F M N q' p' η)
    (hc : ∀ s, EndVisit F a r M q' s → ‖q' s‖ ≤ C*r)
    (hq' : NearLeg X (T F a) t r C ε M q')
    (hp' : NearLeg X (T F a) t r (C+2*ε) ε N p') :
    ∃ u v, EndVisit F a r M q' u ∧ EndVisit F a r N p' v ∧
      MarkedJoin X F a (B.seq B) t δ (5*η) r (q' u) (p' v) := by
  obtain ⟨u,s,b,v,hu,hv,h₁,h₂,h₃,h₄,hm',hw⟩ := h
  have hx : EndVisit F a r M q' u := ⟨hu.head false,h₁,h₂⟩
  have hb := hc u hx
  have hj := hm _ (hu.tail false) _ (hv.head false) hm'
  refine ⟨_,_,hx,⟨hv.tail false,h₃,h₄⟩,?_⟩
  rcases hw with ⟨w,hw,hz,hy⟩|⟨w,hw,hz,hy⟩
  · apply MarkedJoin.first hq hp hu hv hj hw hz hy
    exact (hq' u w (hu.left hw) hb).resolve_left (fun hh =>
      height_short hr h₂ hy hε (hh.trans (by linarith only [mul_pos he hr])))
  rcases hq' _ _ hu hb with hq'' | hl
  · rw [norm_sub_rev] at hj
    have hd : ‖p' b-q' u‖ ≤ ε*r+ε*r :=
      (norm_sub_le_norm_sub_add_norm_sub _ (q' s) _).trans (add_le_add (hj.trans hh) hq'')
    have hc' : ‖p' b‖ ≤ (C+2*ε)*r :=
      (norm_le_norm_sub_add _ (q' u)).trans ((add_le_add hd hb).trans_eq (by ring))
    rw [norm_sub_rev] at hj
    apply MarkedJoin.last hq hp hu hv hj hw hz hy
    exact (hp' _ _ (hv.left hw) hc').resolve_left (fun hh =>
      height_short hr h₂ hy hε ((norm_sub_le_norm_sub_add_norm_sub _ (p' b) _).trans
        ((add_le_add hh hd).trans_eq (by ring))))
  exact MarkedJoin.middle hq hp hu hv hj hw hz hy hl

end Cut
end System
end STLC3
