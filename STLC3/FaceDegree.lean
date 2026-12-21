/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector.PlaneWeight
open Taylor Polynomial
variable {w : PlaneWeight} {δ L k l : ℕ} {f : ℝ × ℝ → ℝ} {p q : ℝ[X]} {a b : ℝ}

/-- A single nonzero term bounds all transverse degrees for weights with y ≥ x. -/
lemma Face.degree_of_cell (hp : w.Face δ L f p) (hw : w.Allows δ L f)
    (hc : cell f k l ≠ 0) : p.natDegree ≤ k+l := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra he
  obtain ⟨i,hi⟩ := hp.used _ he
  have hh := hw _ _ hc
  have ht := Nat.mul_lt_mul_of_pos_left hn w.ypos
  rw [Nat.mul_add] at ht
  have := Nat.mul_le_mul_right k w.sorted
  unfold level at hh hi
  omega

def degree (f : Plane → ℝ) : ℕ := by
  classical
  exact if h : ∃ n, ∃ k l, k+l = n ∧ cell f k l ≠ 0 then Nat.find h else 0

lemma Face.degree_le (hp : w.Face δ L f p) (hw : w.Allows δ L f) :
    p.natDegree ≤ degree f := by
  classical
  unfold degree
  split
  next h =>
    obtain ⟨k,l,he,hc⟩ := Nat.find_spec h
    exact he ▸ hp.degree_of_cell hw hc
  next h =>
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro l _
    by_contra he
    obtain ⟨k,hk⟩ := hp.used _ he
    rw [hp.read _ _ hk] at he
    exact h ⟨_,k,l,rfl,he⟩

lemma Face.no_resonance (hp : w.Face δ L f p) (he : ∀ᶠ y in 𝓝 0, row f k y = 0)
    (hk : δ + w.x*k = w.y) (l : ℕ)
    (hr : w.ratio L = w.ratio w.y * (l+1)) : p.coeff l = 0 := by
  apply hp.zero_row he
  have hx : (w.x:ℝ) ≠ 0 := by exact_mod_cast w.positive.ne'
  unfold ratio at hr
  field_simp at hr
  unfold level
  rw [hk]
  exact_mod_cast (show (w.y:ℝ) + w.y*l = L by linarith)

lemma Face.ref_zero (hp : w.Face δ L f p) (he : ∀ᶠ v in 𝓝 0, f v = 0) :
    p = 0 := by
  ext l
  rw [coeff_zero]
  by_contra hn
  obtain ⟨k,hk⟩ := hp.used _ hn
  refine hn (hp.zero_row (k := k) ?_ hk)
  have ht : Tendsto (fun y : ℝ => ((0:ℝ),y)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually he.eventually_nhds] with y hy
  have hu : Tendsto (fun x : ℝ => (x,y)) (𝓝 0) (𝓝 (0,y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (term_congr (f := fun x => f (x,y)) (g := fun _ => 0)
    (hu.eventually hy) k).trans (leading_term (Leading.zero _))

end FastSector.PlaneWeight

end STLC3
