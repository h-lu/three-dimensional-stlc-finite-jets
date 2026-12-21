/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinRecover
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
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T U φ : ℝ → ℝ}

namespace Chart
def slope (w : Space) := Position.row G.k w.1 (w.2.2/w.1) w.2.1

lemma answers {P : X.Supply} (hp : G.Covers P) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ T A Z, Trial G.slope G.C T A Z →
    ∃ p : ℝ → State, Tendsto p (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), p s ∈ P.sets τ ∧
        ∃ z : ℝ, |z| ≤ G.C*T s ∧ z < Z s ∧ p s = G.I (T s,A s,z) := by
  filter_upwards [hp] with τ hh T A Z h
  obtain ⟨U,H,hu,hH,he,hr⟩ := h.reparam
  have ht : G.Test U H := by
    refine ⟨hu.known,hH,?_⟩
    filter_upwards [hu.inside,he,self_mem_nhdsWithin] with t ha hh ht
    refine ⟨ha,abs_le.mp hh.1,?_⟩
    have hs := hh.2
    simp only [slope,height,mul_div_cancel_left₀ _ (ne_of_gt ht)] at hs
    exact hs
  have hv : ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ z, |z| ≤ G.C*T s ∧ z < Z s ∧
      G.I (T s,A s,z) ∈ P.sets τ := by
    filter_upwards [h.time.tends.eventually (hh _ _ ht),hr] with s hh he
    rwa [Reaches,he.1,he.2] at hh
  obtain ⟨z,hz,hz'⟩ := eventually_iff_exists_mem.mp hv
  choose! f hf using hz'
  have hf' : ∀ᶠ s in 𝓝[>] (0:ℝ), |f s| ≤ G.C*T s ∧ f s < Z s ∧
      G.I (T s,A s,f s) ∈ P.sets τ := by
    filter_upwards [hz] with s hs
    exact hf _ hs
  refine ⟨fun s => G.I (T s,A s,f s),Metric.tendsto_nhds.mpr ?_,hf'.mono
    fun _ h => ⟨h.2.2,_,h.1,h.2.1,rfl⟩⟩
  intro ε hε
  filter_upwards [h.time.tends.eventually (G.small ε hε),h.side,hf'] with s hs hh hf
  rw [dist_zero_right]
  exact hs _ hh.1 _ hf.1

end Chart

lemma gains_fixed {S : Set State} (hs : Rel (· ∈ S))
    (hq : one.Tuple Q) (hg : Tendsto φ (𝓝[>] 0) (𝓝[>] 0))
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ S, 0 < F.gain a x (Q (φ s))) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ S, 0 < F.gain a x (Q s) := by
  have hp := ((hs.comp Func.snd).and ((Func.const 0).lt
    ((F.gain_func a).comp (Func.snd.prod Func.fst)))).ex
  obtain ⟨b,hb⟩ := hp one hq
  obtain ⟨s,hs,hh⟩ := (he.and (hg.eventually hb)).exists
  exact hb.mono fun _ h => h.mpr (hh.mp hs)

lemma supply_fibres (P : X.Supply) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), Rel (· ∈ P.sets τ) := by
  obtain ⟨H,hH,hp⟩ := P.sources.tame
  filter_upwards [hp] with τ ht
  exact (hH.comp ((Func.const τ).prod Func.id)).congr fun x => (ht x).symm

end MonotoneChart
end STLC3
