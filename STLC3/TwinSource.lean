/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinTrial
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
  {a t r z b d u v C M : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}

namespace Twin

variable {c e : ℝ}

lemma Contact.ordered (H : Contact D V k c e) (C : ℝ) :
    ∃ S : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (a : ℝ) Q N, Ordered D V C Q N →
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ S.sets τ, 0 < F.gain a x (Q s) := by
  obtain ⟨M,hM⟩ := exists_gt (max |e/c| C)
  obtain ⟨B⟩ := H.branch
  obtain ⟨G,hy,hi,hc⟩ := B.chart H (max_lt_iff.mp hM).1
  obtain ⟨S,hs⟩ := G.sources
  have hl : C ≤ G.C := hc.symm ▸ (max_lt_iff.mp hM).2.le
  refine ⟨S,?_⟩
  filter_upwards [G.answers hs,supply_fibres S] with τ ha ht a Q N w
  obtain ⟨p,hp,he⟩ := ha _ _ _ (w.trial G H B hy hi hl)
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < D.Y.T (p s) ∧ D.Y.A (p s) = D.Y.A (Q s) ∧
      V.Y.A (p s) = V.Y.A (Q s) ∧ D.Y.Z (p s) < D.Y.Z (Q s) := by
    filter_upwards [he,w.inside hl,w.left.tends.eventually (B.sections G.C)] with s hs hr hb
    obtain ⟨z,hz,hz',hps⟩ := hs.2
    obtain ⟨hx,hy⟩ := hb _ hr.1 _ hz
    have h₁ := congrArg Prod.fst hy.hit
    have h₂ := congrArg (fun w : Space => w.2.1) hy.hit
    have h₃ := congrArg (fun w : Space => w.2.2) hy.hit
    rw [hps,hi]
    exact ⟨hx,h₁,h₂,h₃.trans_lt hz'⟩
  obtain ⟨g,hg,hg'⟩ := D.inv.match_arc D.up V.Y.axis H.twin.cancel a
    (zero_le_one.trans w.positive.le) w.adverse.arc w.adverse.zero w.long w.left w.right w.first hp hu
  apply gains_fixed ht w.adverse.pointed.known hg
  filter_upwards [he,hg'] with s hs hh
  exact ⟨p s,hs.1,hh⟩

theorem sources (h : Twin D V) (C : ℝ) :
    ∃ S : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (a : ℝ) Q N, Adverse F X i j Q N →
      (∃ b, Nonempty (Offset F X i Q b)) → (∃ b, Nonempty (Offset F X j Q b)) →
      Witness D V C Q → ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ S.sets τ, 0 < F.gain a x (Q s) := by
  by_cases he : ∃ Q, Witness D V C Q
  · obtain ⟨Q,w⟩ := he
    obtain ⟨k,c,e,H⟩ := w.contact h
    obtain ⟨S,hs⟩ := H.ordered C
    obtain ⟨U,hu⟩ := H.swap.ordered C
    refine ⟨S.union U,?_⟩
    filter_upwards [hs,hu] with τ hs hu a Q N hn ho ho' w
    rcases one.dichotomy (from_analytic w.right.analytic).known
      (from_analytic w.left.analytic).known with h₁|h₁
    · filter_upwards [hs a Q N ⟨w,hn,ho',h₁⟩] with s hh
      obtain ⟨x,hx,hr⟩ := hh
      exact ⟨x,Or.inl hx,hr⟩
    filter_upwards [hu a Q N ⟨w.swap h,hn.swap,ho,h₁.mono fun _ hx => hx.le⟩] with s hh
    obtain ⟨x,hx,hr⟩ := hh
    exact ⟨x,Or.inr hx,hr⟩
  exact ⟨System.Supply.zero X,Eventually.of_forall fun _ _ Q _ _ _ _ w =>
    (he ⟨Q,w⟩).elim⟩

end Twin
end MonotoneChart
end STLC3
