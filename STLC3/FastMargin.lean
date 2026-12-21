/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MixedSupport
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

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


open Study
variable {A : Study} {H : Study.ContactSequence A} {n k : ℕ}

open Study.ContactSequence

variable {C R ε η δ b₀ : ℝ} {M : Move}

variable {N : Axis}

def CorrectSign (X : System m) (L : Axis) (q : State) :=
  ∀ i, (0 < X.speed L i → 0 < L (X.vertex i q)) ∧
    (X.speed L i < 0 → L (X.vertex i q) < 0)

lemma signs (X : System m) (L : Axis) : ∀ᶠ q in 𝓝 0, CorrectSign X L q := by
  apply eventually_all.mpr
  intro i
  have h : ContinuousAt (fun q => L (X.vertex i q)) 0 :=
    L.continuous.continuousAt.comp (X.velocity_analytic (corner i)).continuousAt
  apply Eventually.and
  · by_cases hi : 0 < X.speed L i
    · exact (h.eventually_const_lt hi).mono fun _ ht _ => ht
    exact Eventually.of_forall fun _ ht => (hi ht).elim
  by_cases hi : X.speed L i < 0
  · exact (h.tendsto.eventually_lt_const hi).mono fun _ ht _ => ht
  exact Eventually.of_forall fun _ ht => (hi ht).elim

def PairMargin (X : System m) (N L : Axis) (p : State) (b : ℝ) :=
  ∀ i j, 0 < X.speed L i → X.speed L j < 0 → b < N (joined X L i j p)

lemma PairMargin.side (h : PairMargin X N L p b) (hs : CorrectSign X L p) (c : ℝ) :
    (∀ i, 0 < X.speed L i → b/2*L (X.vertex i p) ≤ N (X.vertex i p)+c*L (X.vertex i p)) ∨
    (∀ j, X.speed L j < 0 → b/2*(-L (X.vertex j p)) ≤ N (X.vertex j p)+c*L (X.vertex j p)) := by
  by_contra! hh
  obtain ⟨⟨i,hi,h₁⟩,j,hj,h₂⟩ := hh
  have hh := h i j hi hj
  have hu := (hs i).1 hi
  have hv := (hs j).2 hj
  have h₃ := (div_lt_iff₀ hu).mpr h₁
  have h₄ := (div_lt_iff₀ (neg_pos.mpr hv)).mpr h₂
  rw [add_div,mul_div_cancel_right₀ _ hu.ne'] at h₃
  rw [div_neg,add_div,mul_div_cancel_right₀ _ hv.ne] at h₄
  change b < N (unit L (X.vertex i) p + -unit L (X.vertex j) p) at hh
  simp only [unit,map_add,map_neg,map_smul,smul_eq_mul,← div_eq_inv_mul] at hh
  linarith only [hh,h₃,h₄]

lemma MixBound.fast (h : MixBound X N L p η ε) (hη : 0 < η)
    (he : 0 ≤ ε) (hb : 0 < b) (hs : CorrectSign X L p)
    (hm : PairMargin X N L p b) :
    ∃ c d : ℝ, |c| ≤ η ∧ |d| = b/4 ∧
      (∀ i, -ε ≤ N (X.vertex i p)+c*L (X.vertex i p)) ∧
      ∀ i, X.speed L i ≠ 0 → b/4*|L (X.vertex i p)|-ε ≤
        N (X.vertex i p)+(c+d)*L (X.vertex i p) := by
  obtain ⟨c,hc,hu⟩ := h.support hη
  rcases hm.side hs c with hh|hh
  · refine ⟨c,-(b/4),hc,by rw [abs_neg,abs_of_pos (by positivity)],hu,?_⟩
    intro i hi
    rcases lt_or_gt_of_ne hi with hi|hi
    · rw [abs_of_neg ((hs i).2 hi)]
      linarith only [hu i]
    rw [abs_of_pos ((hs i).1 hi)]
    linarith only [hh i hi,he]
  refine ⟨c,b/4,hc,abs_of_pos (by positivity),hu,?_⟩
  intro i hi
  rcases lt_or_gt_of_ne hi with hi|hi
  · rw [abs_of_neg ((hs i).2 hi)]
    linarith only [hh i hi,he]
  rw [abs_of_pos ((hs i).1 hi)]
  linarith only [hu i]


end Cut
end System
end STLC3
