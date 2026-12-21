/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Agreement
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

/-- Uniform evidence for replay and separation, on every subinterval
and with every visited radius as a reference scale. -/
def Covered (X : System m) (F : Frame) (a : ℝ) (P : State → ℝ → Prop)
    (B : Pack E) (t : ℝ) (k n N : ℕ) (p : ℝ → ℝ → State) (ξ : ℝ → ℝ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) N, Visit F a (p r s) →
    let y := Y F (p r s)
    ξ r ≤ y^2 ∧ (∀ w ∈ Icc (0:ℝ) N, Seen X P t k (n+2) y (p r w)) ∧
    ∀ u v, Boundaries N u v → B.Pass t (p r u) (p r v) (y^(n+2))

lemma Covered.visits (h : Covered X A'.frame a P B t k n N p₀ ξ)
    (ha : A'.dir = direction a) (he : Agreement A' f P n) (hs : Confined N p₀) :
    AtVisits X A'.frame a P t k (n+2) N p₀ ξ := by
  refine ⟨h.mono fun _ h s hs hv => ⟨(h s hs hv).1,(h s hs hv).2.1⟩,?_⟩
  intro s hv
  have ht := (Y A'.frame).continuous.continuousAt.tendsto.comp
    (hs.small (f := s) (hv.mono fun _ e => e.1))
  rw [map_zero] at ht
  apply he.tangent ha (tendsto_nhdsWithin_iff.mpr ⟨ht,hv.mono fun _ e => e.2.2⟩)
  filter_upwards [hv,h] with r hv h
  exact ⟨((h _ hv.1 hv.2).2.1 _ hv.1).1,by rw [ha]; exact horizontal_iff.mp hv.2.1⟩

def Ready (X : System m) (L : Axis) (P : State → ℝ → Prop)
    (B : Pack E) (t δ : ℝ) (n N : ℕ) (p : ℝ → ℝ → State) :=
  (∀ᶠ y in 𝓝[>] (0:ℝ), Plays B t δ (y^(n+1)) N (p y) ∧
    ∀ w ∈ Icc (0:ℝ) N, P (p y w) (y^(n+2))) ∧
  ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[>] (0:ℝ), NearLeg X L t y C ε N (p y)

lemma Track.ready (h : Track X F a rev N D p₀ τ ξ G)
    (hb : Covered X F a P B t k n N p₀ ξ) (ht : 0 < t) (hd : 0 < δ) (hs : B.Stable t δ)
    (hz : Zoom σ) (he : ∀ᶠ y in 𝓝[>] (0:ℝ), ∃ s, EndVisit F a y N (p₀ (σ y)) s) :
    Ready X (T F a) P B t δ n N (fun y => p₀ (σ y)) := by
  have hh : ∀ᶠ y in 𝓝[>] (0:ℝ), ξ (σ y) ≤ y^2 ∧
      (∀ w ∈ Icc (0:ℝ) N, Seen X P t k (n+2) y (p₀ (σ y) w)) ∧
      ∀ u v, Boundaries N u v → B.Pass t (p₀ (σ y) u) (p₀ (σ y) v) (y^(n+2)) := by
    filter_upwards [hz.tends.eventually hb,he] with y hb he
    obtain ⟨s,h₁,h₂,h₃⟩ := he
    have h₄ := hb s h₁ h₂
    dsimp only at h₄
    rwa [h₃] at h₄
  have hn := hz.tends.eventually h.pace.nonneg
  have hc := h.small.reparam hz
  constructor
  · have ht := ((powers (Nat.succ_pos n)).mono_right nhdsWithin_le_nhds)
    have h₂ := ht.add ht
    rw [zero_add] at h₂
    filter_upwards [hh,hc _ (half_pos hd),h₂.eventually_le_const (half_pos hd),
      Ioo_mem_nhdsGT one_pos] with y hh hc h₂ hy
    refine ⟨⟨hs,(pow_pos hy.1 _).le,h₂,hc,?_⟩,fun w hw => (hh.2.1 w hw).1⟩
    exact fun u v h => (hh.2.2 u v h).enlarge
      (pow_le_pow_of_le_one hy.1.le hy.2.le (Nat.le_succ _))
  have hf : Brief X (T F a) N (fun y => p₀ (σ y)) (fun y => τ (σ y)) (fun y => ξ (σ y)) := by
    refine ⟨hc,h.parts.reparam hz,hn.mono fun _ e => e.1,h.pace.small.comp hz.tends,?_⟩
    apply squeeze_zero' _ _ (show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0)
      from tendsto_id'.mpr nhdsWithin_le_nhds)
    · exact (hn.and eventually_mem_nhdsWithin).mono fun _ e => div_nonneg e.1.2 (le_of_lt e.2)
    filter_upwards [hh,self_mem_nhdsWithin] with y hh hy
    rw [div_le_iff₀ hy,← sq]
    exact hh.1
  exact fun _ hC _ hε => hf.interval ht hC hε

end Cut
end System
end STLC3
