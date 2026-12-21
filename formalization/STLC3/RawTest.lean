/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Itinerary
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

def TestEnds (A : Study) (f g : ℝ → ℝ) (rev : Bool) (r G : ℝ) (N : ℕ) (z : ℝ → State) :=
  ∃ u ∈ Ioc 0 r, ∃ v ∈ Ioc 0 r, (u = r ∨ v = r) ∧ G ≤ turn rev v - turn rev u ∧
    ∃ x y, Between f g u v x y ∧ z 0 = A.atRay u x ∧ z N = A.atRay v y

structure RawTest (A : Study) (X : System m) (a : ℝ) (U V : Move) (B : Pack E)
    (μ : ℝ) (N : ℕ) (f g : ℝ → ℝ) (rev : Bool) (D : ℕ)
    (p : ℝ → ℝ → State) (τ G : ℝ → ℝ) : Prop where
  path : Itinerary X (T A.frame a) A.frame.Z μ U V B N p τ
  law : TimeLaw τ G D
  ends : ∀ᶠ r in 𝓝[>] (0:ℝ), TestEnds A f g rev r (G r) N (p r)

lemma visit_ray (ha : A'.dir = direction a) (hu : 0 < u) (z : ℝ) :
    Visit A'.frame a (A'.atRay u z) ∧ Y A'.frame (A'.atRay u z) = u := by
  rw [show A'.atRay u z = point A'.frame a (u,z) by rw [point,Study.atRay,ha]]
  simp [Visit,hu]

lemma TestEnds.visits (h : TestEnds A' f g rev r s N p') (ha : A'.dir = direction a) :
    Visit A'.frame a (p' 0) ∧ Visit A'.frame a (p' N) ∧
      s ≤ capped A'.frame r rev (p' N)-capped A'.frame r rev (p' 0) := by
  obtain ⟨u,hu,v,hv,_,hs,x,y,_,hx,hy⟩ := h
  rw [hx,hy]
  have hh := visit_ray ha hu.1 x
  have he := visit_ray ha hv.1 y
  refine ⟨hh.1,he.1,?_⟩
  rwa [capped,capped,hh.2,he.2,min_eq_right hu.2,min_eq_right hv.2]

def GapAt (f g : ℝ → ℝ) (e : ℕ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ Ioc 0 r, |f u-g u| ≤ r^e

lemma gap_at (H : ContactSequence A') (ha : A'.Valid X) (hc : A'.Divided) (n : ℕ) :
    ∀ᶠ i in atTop, GapAt (H.U i) (H.D i) n := by
  filter_upwards [H.gap_small ha hc n] with i hi
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hi
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr s hs
  have he : H.U i s-H.D i s < s^n := h ⟨hs.1,hs.2.trans_lt hr.2⟩
  rw [abs_of_nonneg (show 0 ≤ H.U i s-H.D i s from by
    rw [H.gap]; exact mul_nonneg zero_le_two (Real.rpow_nonneg hs.1.le _))]
  exact he.le.trans (pow_le_pow_left₀ hs.1.le hs.2 _)

namespace RawTest
variable (h : RawTest A' X a U V' B μ N f g rev D p₀ τ G)
include h

lemma trips (hc : A'.Corridor (U.many N) (V'.many N) f g c d₁ t b δ)
    (hu : ∀ᶠ r in 𝓝[>] (0:ℝ), Slices U V' A'.frame.Z μ B t N (p₀ r))
    (hg : GapAt f g (e₀+2)) :
    Trips A' (U.many N) (V'.many N) f g t b N e₀ p₀ := by
  filter_upwards [hu,hg,h.ends,next_power (2*A'.frame.invNorm) (e₀+1),Ioo_mem_nhdsGT hc.rad]
    with r hu hg he hh hr
  obtain ⟨u,h₁,v,h₂,h₃,_,x,y,h₄,h₅,h₆⟩ := he
  exact ⟨u,v,hu.trip hc ⟨h₁.1,h₁.2.trans hr.2.le⟩ ⟨h₂.1,h₂.2.trans hr.2.le⟩
    h₃ h₄ h₅ h₆ (hg _ h₁) (hg _ h₂) hh⟩

theorem track (ha : A'.dir = direction a)
    (hc : A'.Corridor (U.many N) (V'.many N) f g c d₁ t b δ)
    (ht : A'.TwoGap X (U.many N) (V'.many N) f g c k t b)
    (hμ : 0 ≤ μ) (hα : c*‖A'.frame.P‖*μ ≤ 1/2) (he : Precise D d₁ k n e₀)
    (hu : ∀ᶠ r in 𝓝[>] (0:ℝ), Slices U V' A'.frame.Z μ B t N (p₀ r))
    (hg : GapAt f g (e₀+2)) (hd : 0 < δ') (hb : B.Power N B' t δ') :
    HasTrack X A'.frame a rev (A'.Touch (U.many N) (V'.many N) f g t b)
      B' t D (remoteOrder d₁ k) n := by
  have hh := h.trips hc hu hg
  have hj := hh.tiny hc hμ hα
  obtain ⟨C,hC,hp⟩ := h.path.parts hj h.law.nonneg
  have hz := hh.not_zero hc he.outer h.path.small
  refine ⟨N,p₀,_,_,G,⟨h.path.known,h.path.small,hp,h.law.pace hC he.high he.step,
    hh.size hc ha he.high,h.law.known,?_⟩,hh.covered hc ht ha he h.path.small hj hu hd hb⟩
  filter_upwards [h.law.lower,h.path.cont,hz,h.ends] with r hl hc hz he
  exact ⟨hl,hc,hz,he.visits ha⟩

end RawTest

end Cut
end System
end STLC3
