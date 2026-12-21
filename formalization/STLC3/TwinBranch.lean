/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinRoot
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

variable {Y : Coordinates} {I : Space → State} {h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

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

open Scale
namespace Branch
variable (B : Branch D V k)

def coords (D : Channel F X i) (V : Channel F X j) : Coordinates where
  T := D.Y.A
  A := V.Y.A
  Z := D.Y.Z
  base := ⟨D.Y.base.2.1,V.Y.base.2.1,D.Y.base.2.2⟩
  time := D.Y.axis
  axis := V.Y.axis
  height := D.Y.height

def decode (w : Space) := state D k (B.ψ (enter k w))

lemma definable : Func B.decode :=
  (state_tame D k).comp (B.tame.comp (enter_tame k))

lemma back : ∀ᶠ p in 𝓝 (0:Space), 0 < p.1 →
    B.decode ((coords D V).read (state D k p)) = state D k p := by
  filter_upwards [B.root,B.change.left,state_coords D k,
    B.change.factor.continuousAt.eventually_const_lt B.change.positive] with p he hi hc hg hp
  let w := (coords D V).read (state D k p)
  have hr : radius k w = p.1*B.g p := by
    have hh : w.1 + w.2.1 = (p.1*B.g p)^(k+1) := he
    rw [Scale.radius,hh,abs_of_pos (pow_pos (mul_pos hp hg) _),pow_root (Nat.succ_pos k) (mul_pos hp hg).le]
  have hh : enter k w = Scale.change k B.g p := by
    have h₁ : w.1 = p.1^k*p.2.1 := hc.2.1
    have h₂ : w.2.2 = p.1^k*p.2.2 := hc.2.2
    rw [enter,hr,h₁,h₂,mul_pow]
    unfold Scale.change
    congr 2 <;> simp only [smul_eq_mul] <;> field_simp
  change B.decode w = _
  rw [decode,hh,hi]

lemma local_back : ∀ᶠ p in 𝓝 (0:Space), 0 < p.1 →
    ∀ᶠ x in 𝓝 (state D k p), B.decode ((coords D V).read x) = x := by
  filter_upwards [B.back.eventually_nhds,(pack_near k).eventually D.inv.hit,
    (state_near D k).eventually D.inv.reverse.eventually_nhds,
    (state_near D k).eventually D.Y.analytic.eventually_analyticAt] with p hh hi hr hy hp
  have he : D.Y.read (state D k p) = pack k p := hi
  have hpos : 0 < (pack k p).1 := hp
  have ha := (unpack_regular k hpos).continuousAt.tendsto
  rw [unpack_pack k hp] at ha
  have hv := hy.continuousAt.tendsto
  rw [he] at hv
  filter_upwards [hr,hv.eventually (continuousAt_fst.eventually_const_lt hpos),
    (ha.comp hv).eventually hh] with x hi hx hb
  have hs := hb hx
  simp only [Function.comp_apply,state,pack_unpack k hx,hi] at hs
  exact hs

end Branch
end Twin
end MonotoneChart
end STLC3
