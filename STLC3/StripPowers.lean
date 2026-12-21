/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StripOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
open Tame.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ × ℝ → E} {k n : ℕ} {M : Value tiny} {u : ℝ → ℝ} {v : ℝ}

/-- The scale is bounded below by a power of the parameter. -/
def Solid (M : Value tiny) := ∃ k : ℕ, grain^k ≲ₐ M

lemma solid_one : Solid 1 := ⟨0,by simp [same]⟩

lemma Solid.trans (h : Solid M) {N : Value tiny} (g : M ≲ₐ N) : Solid N := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.trans g⟩

lemma Solid.mul (h : Solid M) {N : Value tiny} (g : Solid N) : Solid (M*N) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := g
  exact ⟨k+l,by rw [pow_add]; exact hk.mul hl⟩

lemma Solid.ne (h : Solid M) : M ≠ 0 := by
  obtain ⟨k,hk⟩ := h
  rintro rfl
  exact (pow_pos grain_pos k).ne' hk.zero

omit [CompleteSpace E] in
lemma solid_mag {a : ℝ → E} (ha : AnalyticAt ℝ a 0) (hz : mag tiny a ≠ 0) :
    Solid (mag tiny a) := by
  obtain ⟨k,_,hk⟩ := bounded_order ha hz
  exact ⟨k,hk⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma fraction_limit (h : ∀ᶠ s in tiny, u s ∈ Icc (0:ℝ) 1) :
    ∃ v ∈ Icc (0:ℝ) 1, Tendsto u (tiny : Filter ℝ) (𝓝 v) :=
  isCompact_Icc.ultrafilter_le_nhds' (tiny.map u) h

lemma strip_power (h : ∀ w ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (0,w))
    (h₀ : ∀ w ∈ Icc (0:ℝ) 1, mag tiny (fun s => f (s,w)) ≲ₐ grain^k)
    (hu : ∀ᶠ s in tiny, u s ∈ Icc (0:ℝ) 1) :
    mag tiny (fun s => f (s,u s)) ≲ₐ grain^k := by
  obtain ⟨v,hv,ht⟩ := fraction_limit hu
  exact strip_power_at (h v hv) (Eventually.of_forall h₀) hu ht

lemma strip_estimate {P : Value tiny → Prop}
    (h : ∀ w ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (0,w))
    (hm : ∃ k : ℕ, P (grain^k))
    (hp : ∀ a b, a ≲ₐ b → P b → P a)
    (h₀ : ∀ w ∈ Icc (0:ℝ) 1, P (mag tiny (fun s => f (s,w))))
    (hu : ∀ᶠ s in tiny, u s ∈ Icc (0:ℝ) 1) :
    P (mag tiny (fun s => f (s,u s))) := by
  classical
  apply hp _ _ _ (Nat.find_spec hm)
  apply strip_power h _ hu
  intro w hw
  have ha := strip_slice (h w hw)
  by_cases hz : mag tiny (fun s => f (s,w)) = 0
  · rw [hz]; exact no_size _
  obtain ⟨k,hk,he⟩ := bounded_order ha hz
  exact hk.trans (grain_below (Nat.find_min' hm (hp _ _ he (h₀ w hw))))

lemma strip_bound (h : ∀ w ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (0,w)) (hm : Solid M)
    (h₀ : ∀ w ∈ Icc (0:ℝ) 1, mag tiny (fun s => f (s,w)) ≲ₐ M)
    (hu : ∀ᶠ s in tiny, u s ∈ Icc (0:ℝ) 1) :
    mag tiny (fun s => f (s,u s)) ≲ₐ M :=
  strip_estimate (P := fun a => a ≲ₐ M) h hm (fun _ _ => Dominated.trans) h₀ hu

lemma strip_small (h : ∀ w ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (0,w)) (hm : Solid M)
    (h₀ : ∀ w ∈ Icc (0:ℝ) 1, mag tiny (fun s => f (s,w)) ≪ₐ M)
    (hu : ∀ᶠ s in tiny, u s ∈ Icc (0:ℝ) 1) :
    mag tiny (fun s => f (s,u s)) ≪ₐ M := by
  obtain ⟨k,hk⟩ := hm
  exact strip_estimate (P := fun a => a ≪ₐ M) h
    ⟨k+1,(grain_later (Nat.lt_succ_self _)).trans hk⟩ (fun _ _ => Dominated.faint) h₀ hu

end Scale
end STLC3
