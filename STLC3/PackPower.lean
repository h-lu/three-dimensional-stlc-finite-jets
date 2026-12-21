/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NoTracks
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

variable {m : ℕ} {X : System m} {M N : Move}
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Pack
variable {P : Pack E} {j : Label m}

variable {B : Pack H} {x y z x' y' z' : State} {ε η δ t r w : ℝ}

variable {n k : ℕ}

def empty : Pack ℝ where
  box := {0}
  compact := isCompact_singleton
  tame := Func.id.eq (Func.const 0)
  eval := Prod.snd
  analytic := fun _ _ => analytic_snd _
  base := fun _ _ => Eventually.of_forall fun _ => rfl

lemma Uses.right (h : P.Uses (M.many n)) (h' : B.Uses M) :
    (P.seq B).Uses (M.many (n+1)) := by
  filter_upwards [h.seq h'] with z hh ht p hp
  obtain ⟨y,hy,hz⟩ := hh ht _ hp
  exact Move.many_add hy (n := n) (k := 1) ⟨_,hz,rfl⟩

/-- All subwords of length n, including zero times and deleted
increments, are evaluated in one fixed compact family. -/
def Power (P : Pack E) (n : ℕ) (B : Pack H) (t δ : ℝ) :=
  ∀ z : ℕ → State, (∀ j ≤ n, ‖z j‖ ≤ δ) → ∀ ε ∈ Icc 0 δ,
    (∀ j < n, P.Pass t (z j) (z (j+1)) ε) →
    B.Pass t (z 0) (z n) (3^n*ε)

lemma power_zero (P : Pack E) (t δ : ℝ) : P.Power 0 empty t δ := by
  intro z _ ε he _
  exact ⟨0,rfl,by simpa [empty] using he.1⟩

lemma Power.succ (h : P.Power n B t δ) (hd : 0 < δ) (hr : 0 < r) (hs : P.Stable t r) :
    ∃ d : ℝ, 0 < d ∧ P.Power (n+1) (B.seq P) t d := by
  let d := min δ (r/2/3^n)
  have h₁ : (1:ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
  have d₀ : 0 < d := lt_min hd (by positivity)
  have d₁ : d ≤ δ := min_le_left _ _
  have d₂ : 3^n*d ≤ r/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have d₃ := (le_mul_of_one_le_left d₀.le h₁).trans d₂
  refine ⟨d,d₀,?_⟩
  intro z hz ε he hp
  have ht := h z (fun j hj => (hz j (by omega)).trans d₁)
    ε ⟨he.1,he.2.trans d₁⟩ (fun j hj => hp j (by omega))
  have hh := ht.seq (hp n (Nat.lt_succ_self _)) hs ((hz n (by omega)).trans d₃)
    ((mul_le_mul_of_nonneg_left he.2 (by positivity)).trans d₂)
  apply hh.enlarge
  rw [pow_succ]
  linarith only [le_mul_of_one_le_left he.1 h₁]

theorem power [FiniteDimensional ℝ E] (h : P.Uses M) (n : ℕ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H)
      (_ : FiniteDimensional ℝ H) (B : Pack H),
      B.Uses (M.many n) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ δ, 0 < δ ∧ P.Power n B t δ := by
  induction n with
  | zero =>
    exact ⟨ℝ,inferInstance,inferInstance,inferInstance,empty,
      Eventually.of_forall fun _ _ _ _ => rfl,
      Eventually.of_forall fun _ => ⟨1,one_pos,P.power_zero _ _⟩⟩
  | succ n ih =>
    obtain ⟨K,hK,hK',hK'',B,hB,hb⟩ := ih
    obtain ⟨r,hr,hs⟩ := P.stable
    refine ⟨K × E,inferInstance,inferInstance,inferInstance,B.seq P,hB.right h,?_⟩
    filter_upwards [hb,hs] with t hh hl
    obtain ⟨δ,hd,hp⟩ := hh
    exact hp.succ hd hr hl

end Pack
end System
end STLC3
