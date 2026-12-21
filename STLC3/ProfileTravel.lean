/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfilePiece
public import STLC3.WindowLaw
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

variable {R : Move} {r' : ℝ}

def arc (J : Space → State) (W : Row) (s : ℝ) := J (point W (W.onArc s))

theorem Domain.travel (H : D.Domain J W e B σ h ζ r (W.zone δ))
    (hl : D.Enables plain e (ε/4) (ζ+η*B) r τ) (hm : D.Enables M e (ε/4) (ζ+η*B) r τ)
    (hj : Combines (D.test plain) (D.test M) R τ e ε r') (hr : r ≤ r')
    (hK : 1 ≤ K) (hB : max 1 C*B ≤ K) (ht : K*u ≤ τ)
    (P : Travel W M (W.zone δ) η C u m) :
    ∃ s t : ℝ, |s| < δ ∧ |t| < δ ∧
      Hit (R.many 3) τ e ε (h*m) (arc J W s) (arc J W t) := by
  obtain ⟨s,t,p,q,h₁,h₂,h₃⟩ := P
  have hh := (mul_le_mul_of_nonneg_right (le_max_left 1 C) H.bound.le).trans hB
  have ha := H.step hl hK hh ht h₁
  have hb := H.step hm hK ((mul_le_mul_of_nonneg_right (le_max_right 1 C)
    H.bound.le).trans hB) ht h₂
  have hc := H.step hl hK hh ht h₃
  rw [mul_zero] at ha hc
  have hd {p : Pair} (hp : p ∈ W.zone δ) := (H.near _ hp).le.trans hr
  exact ⟨s,t,h₁.ends.1.1,h₃.ends.2.1,hj (hd h₁.ends.1) (hd h₂.ends.1) (hd h₃.ends.1) ha hb hc⟩

/-- The size of the chart can be chosen before invoking the
window theorem. The uniform bound B can depend on this size. -/
def Embeds {ι : Type} (V : Ultrafilter ι) (D : Duo X)
    (J : ι → Space → State) (W : ι → Row) (e : State) (σ h : ι → ℝ) :=
  ∀ r ζ : ℝ, 0 < r → 0 < ζ →
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ i in V, D.Domain (J i) (W i) e B (σ i) (h i) ζ r
      ((W i).zone δ)

lemma Domain.restrict {δ' : ℝ} (H : D.Domain J W e B σ h ζ r (W.zone δ)) (hδ : δ' ≤ δ) :
    D.Domain J W e B σ h ζ r (W.zone δ') := by
  have hs : W.zone δ' ⊆ W.zone δ := fun _ hp =>
    ⟨hp.1.trans_le hδ,hp.2.trans_le hδ⟩
  exact { H with near := fun p hp => H.near p (hs hp)
                 field := fun p hp => H.field p (hs hp) }

end Duo
end Comparison
end STLC3
