/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TameReturn
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform finite-dimensional description for small positive budgets. -/
def Fibres (S : ℝ → Set E) := ∃ P : ℝ × E → Prop, Rel P ∧
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a, a ∈ S t ↔ P (t,a)

lemma Fibres.union {S U : ℝ → Set E} (h : Fibres S) (hu : Fibres U) :
    Fibres (fun t => S t ∪ U t) := by
  obtain ⟨P,hp,he⟩ := h
  obtain ⟨Q,hq,hf⟩ := hu
  refine ⟨_,hp.or hq,?_⟩
  filter_upwards [he,hf] with t ht ht' a
  exact (ht a).or (ht' a)

end Tame

namespace System
open Tame
variable {m : ℕ} {X : System m} {L : State →L[ℝ] ℝ} {R : ℝ}
    {S U : ℝ → Set State}

/-- Real reachable sources from Definition 5.1, sorted by a time budget. -/
structure Sources (X : System m) (S : ℝ → Set State) : Prop where
  tame : Fibres S
  actual : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), S t ⊆ X.reachable (C*t)

/-- Endpoint families closed under concatenation with controlled flows
and jumps. Allowing arbitrary positive error permits finite truncations
of chains converging to the origin. -/
structure Front (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ) (S : ℝ → Set State) : Prop where
  tame : Fibres S
  budget : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ S t,
    ‖a‖ ≤ C*t ∧ ∀ ε : ℝ, 0 < ε → ∃ τ d, X.Route L R 0 a τ d ε ∧ τ+d ≤ C*t

lemma reachable_le {q : State} {T : ℝ} (ht : T < X.region.horizon)
    (hq : q ∈ X.reachable T) : ‖q‖ ≤ X.region.M * T := by
  obtain ⟨t,ht₀,ht',u,p,hu,hp,rfl⟩ := hq
  have hd := hp.displacement X.region hu (X.region.zero_small (ht'.trans_lt ht))
    (right_mem_Icc.mpr ht₀)
  rw [sub_zero] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left ht' X.region.Mpos.le)

lemma Route.enlarge {a b : State} {t d ε δ : ℝ} (h : X.Route L R a b t d ε)
    (he : ε ≤ δ) : X.Route L R a b t d δ := by
  obtain ⟨u,p,w,h⟩ := h
  exact ⟨u,p,w,h.duration,h.mass,h.error.trans he,h.int,h.height,h.cone,h.finish.trans he,
    fun s hs => (h.before s hs).trans (add_le_add le_rfl he),
    fun s hs => (h.after s hs).trans (add_le_add le_rfl he)⟩

theorem Sources.front (h : X.Sources S) (L : State →L[ℝ] ℝ) (R : ℝ) : X.Front L R S := by
  obtain ⟨C,hc,he⟩ := h.actual
  have hm := X.region.Mpos
  have ht : Tendsto (fun t => C*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t => C*t) (0:ℝ) by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨h.tame,(X.region.M+1)*C,by positivity,?_⟩
  filter_upwards [he,ht.eventually_lt_const X.region.horizon_pos,
    self_mem_nhdsWithin] with t hs ht' hp a ha
  change 0 < t at hp
  have hh := hs ha
  have hd := reachable_le ht' hh
  refine ⟨by linarith [mul_pos hc hp],?_⟩
  intro ε hε
  obtain ⟨τ,hτ,hr⟩ := Route.reachable (L := L) (R := R) ht' hh
  exact ⟨τ,0,hr.enlarge hε.le,by linarith [mul_pos hm (mul_pos hc hp)]⟩

lemma Front.union (h : X.Front L R S) (h' : X.Front L R U) :
    X.Front L R (fun t => S t ∪ U t) := by
  obtain ⟨C,hc,he⟩ := h.budget
  obtain ⟨D,hd,hf⟩ := h'.budget
  refine ⟨h.tame.union h'.tame,C+D,by positivity,?_⟩
  filter_upwards [he,hf,self_mem_nhdsWithin] with t ht hu hp a ha
  change 0 < t at hp
  rcases ha with ha|ha
  · obtain ⟨hb,hr⟩ := ht a ha
    refine ⟨by linarith [mul_pos hd hp],?_⟩
    intro ε hε
    obtain ⟨τ,d,hh,hb'⟩ := hr ε hε
    exact ⟨τ,d,hh,by linarith [mul_pos hd hp]⟩
  obtain ⟨hb,hr⟩ := hu a ha
  refine ⟨by linarith [mul_pos hc hp],?_⟩
  intro ε hε
  obtain ⟨τ,d,hh,hb'⟩ := hr ε hε
  exact ⟨τ,d,hh,by linarith [mul_pos hc hp]⟩

end System
end STLC3
