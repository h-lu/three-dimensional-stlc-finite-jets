/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FootEstimate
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

structure Flat (f : ℝ → ℝ) : Prop where
  curve : Puiseux f
  ratio : Tendsto (fun y => f y/y) (𝓝[>] (0:ℝ)) (𝓝 0)

lemma Flat.slope (h : Flat f) : Tendsto (deriv f) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨S⟩ := shape_exists h.curve h.ratio
  exact shape_limit S

lemma Flat.small (h : Flat f) : ∀ᶠ y in 𝓝[>] (0:ℝ), |f y| ≤ y := by
  have ht := h.ratio.abs
  rw [abs_zero] at ht
  filter_upwards [ht.eventually_le_const one_pos,self_mem_nhdsWithin] with y he hy
  rwa [abs_div,abs_of_pos hy,div_le_one hy] at he

lemma Flat.jet (h : Flat f) :
    Tendsto (fun y => ((y,f y),deriv f y)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  ((show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0)
    from nhdsWithin_le_nhds).prodMk_nhds h.curve.limit).prodMk_nhds h.slope

lemma jet_box (δ : ℝ) :
    Rel (fun p : (ℝ × ℝ) × ℝ => p ∈ closedBall 0 δ) := by
  have u := Func.fst (E := ℝ × ℝ) (F := ℝ)
  have h : Rel (fun r : ℝ => r ∈ closedBall 0 δ) := Rel.closedBall _ _
  exact (((h.comp (Func.fst.comp u)).and (h.comp (Func.snd.comp u))).and
    (h.comp Func.snd)).congr fun _ => by simp [mem_closedBall,Prod.norm_def]

namespace Transit
variable (D : Transit X (T F a) i) (W : Transit X (T F a) j)

def IntervalError (θ : ℝ) (f : ℝ → ℝ) (l k : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ y in 𝓝[>] (0:ℝ),
    ∃ u ∈ Icc (-δ) δ, ∃ v ∈ Icc (-δ) δ, y^l ≤ v-u ∧
      ∀ s ∈ Ioo u v, |D.crossingError W θ f y s| ≤ y^k

theorem spread (θ : ℝ) (l k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ f, Flat f →
      D.IntervalError W θ f l n → D.LocalError W θ f k := by
  obtain ⟨δ,hδ,hh⟩ := nhds_basis_closedBall.mem_iff.mp
    (D.pairing_analytic W θ).eventually_analyticAt
  have ha (p) (hp : p ∈ closedBall (0 : (ℝ × ℝ) × ℝ) δ) (s) (hs : s ∈ Icc (-δ) δ) :=
    hh (show (p,s) ∈ closedBall 0 δ by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
      exact max_le (by simpa [mem_closedBall] using hp) (abs_le.mpr hs))
  obtain ⟨m,hm,he⟩ := Extrapolate.power_test (isCompact_closedBall _ _) (jet_box δ) δ ha
  let j := l+k+1
  have hj : 0 < j := Nat.succ_pos _
  refine ⟨j*m,Nat.mul_pos hj hm,?_⟩
  intro f hf hl
  refine ⟨δ,hδ,?_⟩
  filter_upwards [(powers hj).eventually he,hl δ hδ,
    hf.jet.eventually (closedBall_mem_nhds 0 hδ),Ioo_mem_nhdsGT one_pos] with y he hl hy hp
  obtain ⟨u,hu,v,hv,hb,hg⟩ := hl
  have hle (m : ℕ) (hm : m ≤ j) := pow_le_pow_of_le_one hp.1.le hp.2.le hm
  have hu' := he _ hy _ hu _ hv ((hle l (by unfold j; omega)).trans hb)
    (fun s hs => by rw [← pow_mul]; exact hg s hs)
  exact fun s hs => (hu' s hs).le.trans (hle k (by unfold j; omega))

/-- Uniform in the graph f. The two powers are chosen before any
cut or any parameterization of the projected arcs. -/
theorem spread_axis (hr : D.Rises W (ordinate F θ)) (l k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ f, Flat f → D.IntervalError W θ f l n →
      ∀ᶠ s in 𝓝[>] (0:ℝ), |D.difference W θ f s| ≤ (D.across W (ordinate F θ) s)^k := by
  obtain ⟨j,_,hj⟩ := Study.floor_power hr.known hr.pos hr.small
  obtain ⟨n,hn,he⟩ := D.spread W θ l (j*k+1)
  refine ⟨n,hn,?_⟩
  intro f hf hl
  obtain ⟨S⟩ := shape_exists hf.curve hf.ratio
  filter_upwards [D.difference_estimate W hr hf.curve S (he f hf hl),hj,
    self_mem_nhdsWithin] with s hh he hs
  rw [pow_mul] at hh
  exact hh.trans (pow_le_pow_left₀ (pow_pos hs _).le he _)

end Transit

end Cut
end System
end STLC3
