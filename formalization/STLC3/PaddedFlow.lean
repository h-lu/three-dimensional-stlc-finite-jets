/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Times
variable {m n : ℕ} {i : Fin n → Label m} {X : System m} {j j' x y z : Fin n}
    {t u v : Times n} {a b c : State} {s r : ℝ}

def padded (x z : Fin n) (a : ℝ) (u : Times n) (b : ℝ) :=
  a • unit x + u + b • unit z

lemma padded_left (he : x < z) (hu : Supported x z u) (a b : ℝ) {k : Fin n} (hk : k < x) :
    padded x z a u b k = 0 := by
  simp [padded,unit_apply,hk.ne,(hk.trans he).ne,hu k (fun h => hk.not_gt h.1)]

lemma padded_right (he : x < z) (hu : Supported x z u) (a b : ℝ) {k : Fin n} (hk : z < k) :
    padded x z a u b k = 0 := by
  simp [padded,unit_apply,hk.ne',(he.trans hk).ne',hu k (fun h => hk.not_gt h.2)]

lemma padded_flow {ι : Type} {l : Filter ι} {u : ι → Times n} {a b : ι → ℝ} {q : ι → State}
    (i : Fin n → Label m) (X : System m)
    (he : x < z) (hu : Tendsto u l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hb : Tendsto b l (𝓝 0)) (hq : Tendsto q l (𝓝 0)) :
    ∀ᶠ p in l, Supported x z (u p) →
      endpoint i X (q p) (padded x z (a p) (u p) (b p)) =
        X.evolve (corner_cube (i z)) (b p) (endpoint i X
          (X.evolve (corner_cube (i x)) (a p) (q p)) (u p)) := by
  have hl := ha.smul_const (unit x)
  have hr := hb.smul_const (unit z)
  rw [zero_smul] at hl hr
  have hw := hl.add hu
  rw [zero_add] at hw
  filter_upwards [(ha.prodMk_nhds hq).eventually (isolated i X x),
    (hl.prodMk_nhds (hu.prodMk_nhds hq)).eventually (divided_flow i X x),
    (hw.prodMk_nhds (hr.prodMk_nhds hq)).eventually (divided_flow i X z),
    (hb.prodMk_nhds ((flow_limit i X).comp (hw.prodMk_nhds hq))).eventually (isolated i X z)]
    with p h₁ h₂ h₃ h₄ h
  simp only [Function.comp_apply,flow] at h₁ h₂ h₃ h₄
  rw [padded,← h₃, h₄, ← h₂,h₁]
  · exact ⟨fun k hk => by simp [unit_apply,hk.ne'],fun k hk => h k fun hh => hk.not_gt hh.1⟩
  exact ⟨fun k hk => by simp [unit_apply,(he.trans hk).ne',h k fun hh => hk.not_gt hh.2],
    fun k hk => by simp [unit_apply,hk.ne]⟩

end Times

end STLC3
