/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonomialPool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {f g : ℝ × ℝ → ℝ} {a b : ℕ × ℕ} {c : ℝ}

variable {ι : Type} {Ω : Set ι} {δ : ι → ℕ × ℕ} {A : ι → ℝ × ℝ → ℝ}
    {j₀ : ι} {e : ℕ × ℕ}

lemma Basic.pool_absent (h : S.Basic) (ha : AnalyticAt ℝ (A j₀) 0)
    (he : ¬ (pool Ω δ A).Nonempty) (hj : j₀ ∈ Ω) :
    A j₀ =ᶠ[𝓝 0] 0 ∧ S.atPlane (A j₀) = 0 := by
  have ht := flat ha (fun hh => he ⟨_,j₀,hj,hh.choose,hh.choose_spec,rfl⟩)
  exact ⟨ht,h.at_zero ht⟩

lemma Basic.present (h : S.Basic) (ha : AnalyticAt ℝ (A j₀) 0)
    (he : First (pool Ω δ A) e S.x S.y) (hj : j₀ ∈ Ω)
    (hc : coeff (A j₀) (δ j₀) e ≠ 0) :
    ∃ a, δ j₀ + a = e ∧ S.Shows (A j₀) a (coeff (A j₀) (δ j₀) e) := by
  obtain ⟨a,hm,ha'⟩ := coeff_ne hc
  have hh := he.member hj h.xp h.yp hm ha'
  refine ⟨a,ha',?_⟩
  rw [← ha',coeff_add]
  exact h.shows ha hh

lemma Basic.pool_small (h : S.Basic) (ha : AnalyticAt ℝ (A j₀) 0)
    (he : First (pool Ω δ A) e S.x S.y) (hj : j₀ ∈ Ω)
    (hc : coeff (A j₀) (δ j₀) e = 0)
    (hs : (support (A j₀)).Nonempty → ∃ a, First (support (A j₀)) a S.x S.y) :
    val (δ j₀) S.x S.y * S.atPlane (A j₀) ≪ₐ val e S.x S.y := by
  by_cases hn : (support (A j₀)).Nonempty
  · obtain ⟨a,hh⟩ := hs hn
    have ht := he.2 _ ⟨j₀,hj,a,hh.1,rfl⟩ (fun hh' =>
      (coeff_iff.mpr ⟨a,hh.1,hh'⟩) hc)
    rw [val_add] at ht
    exact ((h.shows ha hh).bound h |>.mul_left _).faint ht
  rw [h.at_zero (flat ha hn),mul_zero]
  exact no_cost _

lemma Basic.pool_read (h : S.Basic) (ha : AnalyticAt ℝ (A j₀) 0)
    (he : First (pool Ω δ A) e S.x S.y) (hj : j₀ ∈ Ω)
    (hs : (support (A j₀)).Nonempty → ∃ a, First (support (A j₀)) a S.x S.y) :
    val (δ j₀) S.x S.y * S.atPlane (A j₀) -
      scalar tiny (coeff (A j₀) (δ j₀) e) * val e S.x S.y ≪ₐ val e S.x S.y := by
  by_cases hc : coeff (A j₀) (δ j₀) e = 0
  · rw [hc,show scalar tiny 0 = 0 from rfl,zero_mul,sub_zero]
    exact h.pool_small ha he hj hc hs
  obtain ⟨a,hh,hg⟩ := h.present ha he hj hc
  have ht := (hg.read h).mul_left (val (δ j₀) S.x S.y)
  rw [mul_sub,mul_left_comm (val _ _ _) (scalar _ _),← val_add,hh] at ht
  exact ht

end Spot
end FastSector

end STLC3
