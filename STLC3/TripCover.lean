/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TripOrder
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


variable {A' : Study} {U V' : Move} {d₁ : ℕ}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {B' : Pack H}
    {Z : Axis} {μ δ' : ℝ} {z₀ : ℕ → State}

open Study
variable {Z₀ : ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}

variable {e₀ : ℕ}

lemma Precise.transfer (he : Precise D d₁ k n e₀) (hr : r ∈ Ioo (0:ℝ) 1)
    (hl : r^(d₁+2) ≤ y) :
    r^e₀ ≤ y^2 ∧ r^(e₀+1) ≤ y^(n+2) ∧
      r^((d₁+2)*(n+2)) ≤ y^(n+2) := by
  have hh : r^((d₁+2)*(n+2)) ≤ y^(n+2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_pos hr.1 _).le hl _
  have he' := he.visit
  have hw : (d₁+2)*2 ≤ (d₁+2)*(n+2) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨(pow_le_pow_of_le_one hr.1.le hr.2.le (show (d₁+2)*2 ≤ e₀ by omega)).trans ?_,
    (pow_le_pow_of_le_one hr.1.le hr.2.le (by omega)).trans hh,hh⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_pos hr.1 _).le hl _

lemma Precise.replay (he : Precise D d₁ k n e₀) (N : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 3^N*r^e₀ ≤ r^((d₁+2)*(n+2)) := by
  filter_upwards [Ioo_mem_nhdsGT one_pos,next_power (3^N) ((d₁+2)*(n+2))]
    with r hr hh
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.1.le hr.2.le he.visit)
    (by positivity)).trans hh

lemma Trips.covered
    (h : Trips A' (U.many N) (V'.many N) f g t b N e₀ p₀)
    (hc : A'.Corridor (U.many N) (V'.many N) f g c d₁ t b δ)
    (ht : A'.TwoGap X (U.many N) (V'.many N) f g c k t b)
    (ha : A'.dir = direction a) (he : Precise D d₁ k n e₀)
    (hs : Confined N p₀) (hj : TinyJumps A'.frame.Z μ N e₀ p₀)
    (hu : ∀ᶠ r in 𝓝[>] (0:ℝ), Slices U V' A'.frame.Z μ B t N (p₀ r))
    (hd : 0 < δ') (hb : B.Power N B' t δ') :
    Covered X A'.frame a (A'.Touch (U.many N) (V'.many N) f g t b) B' t
      (remoteOrder d₁ k) n N p₀ (fun r => r^e₀) := by
  have hh := (powers (Nat.zero_lt_of_lt he.high)).mono_right nhdsWithin_le_nhds
  filter_upwards [h,hj,hu,hs _ (half_pos hc.size),hs _ hd,hs.limits A' c hc.rad,
    limited A' c hc.rad,Ioo_mem_nhdsGT one_pos,hc.remote_power ht (d₁+2),he.replay N,
    hh.eventually_le_const hd] with r hr hj hu hs hs' hlim hl hm ht hrp hrδ s h₁ h₂
  obtain ⟨u,v,hr⟩ := hr
  have hs₀ (w) (hw : w ∈ Icc (0:ℝ) N) := (hs w hw).trans (half_le_self hc.size.le)
  have hε := pow_le_pow_of_le_one hm.1.le hm.2.le (he.outer.trans (Nat.le_succ _))
  have hp := hr.compare hc hl hs₀ hε
    (pow_le_pow_of_le_one hm.1.le hm.2.le (he.both.trans (Nat.le_succ _))) h₁
    (by rw [ha]; exact horizontal_iff.mp h₂.1 : A'.frame.P (p₀ r s) = Y A'.frame (p₀ r s) • A'.dir)
    (hlim _ h₁ h₂.2)
  obtain ⟨h₃,h₄,h₅⟩ := he.transfer hm hp.1
  obtain ⟨h₆,h₇⟩ := hr.ends hc hl hs₀ hε
  refine ⟨h₃,?_,?_⟩
  · intro w hw
    have hv := ht u hr.first v hr.last h₆ h₇ _ (hs _ hw)
      ((hr.through _ hw).enlarge (pow_le_pow_of_le_one hm.1.le hm.2.le
        (he.far.trans (Nat.le_succ _))))
    refine ⟨(hr.touch hw).enlarge h₄,?_⟩
    intro q hq
    unfold remoteOrder
    rw [pow_mul]
    exact (pow_le_pow_left₀ (pow_pos h₂.2 _).le hp.2 _).trans (hv _ hq)
  exact fun u v hv => (hu.replay hv hb ⟨(pow_pos hm.1 _).le,hrδ⟩ hs' hj).enlarge
    (hrp.trans h₅)

end Cut
end System
end STLC3
