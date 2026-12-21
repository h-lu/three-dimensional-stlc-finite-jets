/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastSegment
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

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}


def Seen (X : System m) (P : State → ℝ → Prop) (t : ℝ) (k n : ℕ) (r : ℝ) (p : State) :=
  P p (r^n) ∧ Transit.Remote X t k r p

/-- A true segment of one vertex flow whose intermediate states stay
in the comparison set and away from the two-letter endpoints. -/
structure Flight (X : System m) (i : Label m) (P : State → ℝ → Prop)
    (t : ℝ) (k n : ℕ) (r : ℝ) (p q : State) (u : ℝ) : Prop where
  pos : 0 ≤ u
  end_eq : leg X i (p,u) = q
  seen : ∀ s ∈ Icc 0 u, Seen X P t k n r (leg X i (p,s))

lemma Transit.flight (D : Transit X L i) (P : State → ℝ → Prop) (t : ℝ) (k n : ℕ) :
    ∀ᶠ z in 𝓝 (0:Transit.Param), ∀ r q w,
      Flight X i P t k n r z.1 q z.2 → (w = z.1 ∨ w = q) →
      ∀ x ∈ uIcc (L z.1) (L q), Seen X P t k n r (D.flow (D.foot w,x)) := by
  filter_upwards [D.cover,D.foot_invariant] with z hc he r q w h hw x hx
  rw [← h.end_eq] at hx
  obtain ⟨u,hu,hv⟩ := hc h.pos x hx
  have hh : D.foot w = D.foot z.1 := by
    rcases hw with rfl|rfl
    · rfl
    rwa [← h.end_eq]
  rw [hh,hv]
  exact h.seen u hu

def Extent (L : Axis) (p q : ℝ → State) (β A B : ℝ) :=
  ∀ u v : ℝ, A < u → v < B →
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ x : ℝ, Inside β u v y x → x ∈ uIcc (L (p y)) (L (q y))

lemma extent_of_limits (hp : Tendsto (fun y => L (p' y)/y^β) (𝓝[>] (0:ℝ)) (𝓝 A))
    (hq : Tendsto (fun y => L (q' y)/y^β) (𝓝[>] (0:ℝ)) (𝓝 B')) :
    Extent L p' q' β (min A B') (max A B') := by
  intro u v hu hv
  have hm := hp.min hq
  have hM := hp.max hq
  filter_upwards [hm.eventually_lt_const hu,hM.eventually_const_lt hv,
    self_mem_nhdsWithin] with y hh hh' hy x hx
  have hb := Real.rpow_pos_of_pos (show 0 < y from hy) β
  rw [min_div_div_right hb.le,div_lt_iff₀ hb] at hh
  rw [max_div_div_right hb.le,lt_div_iff₀ hb] at hh'
  exact ⟨(hh.trans hx.1).le,(hx.2.trans hh').le⟩

theorem sweep_of_leg {w : ℝ → State}
    (hp : Tendsto p' (𝓝[>] 0) (𝓝 0)) (hu : Tendsto u' (𝓝[>] 0) (𝓝 0))
    (hw : Tangent F a id w) (hk : one.Tuple w)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), Flight X i P t k n y (p' y) (q' y) (u' y) ∧
      (w y = p' y ∨ w y = q' y))
    (hc : Extent (T F a) p' q' β A B') : Sweep X F a i P t k n β A B' := by
  intro D
  refine ⟨_,hw.anchor hk D,?_⟩
  intro u v h₁ h₂
  filter_upwards [(hp.prodMk_nhds hu).eventually (D.flight P t k n),he,hc u v h₁ h₂]
    with y hh he hc x hx
  exact hh _ _ _ he.1 he.2 x (hc x hx)

theorem sweep_of_limits {w : ℝ → State}
    (hp : Tendsto p' (𝓝[>] 0) (𝓝 0)) (hu : Tendsto u' (𝓝[>] 0) (𝓝 0))
    (hw : Tangent F a id w) (hk : one.Tuple w)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), Flight X i P t k n y (p' y) (q' y) (u' y) ∧
      (w y = p' y ∨ w y = q' y))
    (ha : Tendsto (fun y => T F a (p' y)/y^β) (𝓝[>] (0:ℝ)) (𝓝 A))
    (hb : Tendsto (fun y => T F a (q' y)/y^β) (𝓝[>] (0:ℝ)) (𝓝 B')) :
    Sweep X F a i P t k n β (min A B') (max A B') :=
  sweep_of_leg hp hu hw hk he (extent_of_limits ha hb)


end Cut
end System
end STLC3
