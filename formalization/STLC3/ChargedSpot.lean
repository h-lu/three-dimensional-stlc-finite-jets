/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FirstVariation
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

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}


structure Charged (S : Spot) (P₀ : Pattern C) (i : Label m) (τ : Bool) (T : Value tiny) :
    Prop extends S.Report P₀ where
  valid : P₀.Valid
  member : (i,τ) ∈ P₀.roles
  pos : 0 < T
  pay : S.pay (C.vector i) = -T
  budget : S.budget ≪ₐ T

end Spot
end FastSector
namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

variable {τ : Bool}

namespace Charged
variable (h : S.Charged P₀ i τ T)
include h


lemma small_unit : C.unit (i,τ) S ≪ₐ 1 := h.unit h.valid h.member
lemma positive : 0 < C.unit (i,τ) S := h.weight h.valid h.member

lemma z_err (hm : S.mass ≲ₐ R) (ht : T*C.unit (i,τ) S ≲ₐ R) :
    C.unit (i,τ) S*S.z ≪ₐ R :=
  h.toBasic.z_error ((h.small_unit.bounded _).trans hm) ((h.budget.mul_right _).trans ht).swap

lemma height_bound : P₀.G S ≲ₐ S.y := h.bound h.valid

end Charged
end Spot
end FastSector
namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

variable {τ : Bool}
namespace Charged
variable (h : S.Charged P₀ i true T) (hv : S.Charged P₀ j false M)


include h in
lemma radial (hm : S.mass ≲ₐ R) (hg : P₀.G S ≲ₐ R) (ht : T*C.d₀ i S ≲ₐ R) :
    S.P C - (scalar tiny (P₀.A i)*P₀.G S + T*C.d₀ i S) ≪ₐ R := by
  have hz := h.z_err hm ht
  have he := h.d_residual h.valid h.member ((S.p_small C).trans hm) hg
    (h.h_minor h.valid h.member ((S.q_small C).trans hm) hz) hz
  rw [h.pay] at he
  convert he using 1
  ring

include hv in
lemma transverse (hm : S.mass ≲ₐ R) (hg : P₀.G S ≲ₐ R) (ht : M*C.l₀ j S ≲ₐ R) :
    S.Q C - (scalar tiny (P₀.B j)*P₀.G S + M*C.l₀ j S) ≪ₐ R := by
  have he := hv.l_residual hv.valid hv.member ((S.q_small C).trans hm) hg (hv.z_err hm ht)
  have hf := hv.v_minor hv.valid hv.member ((S.p_small C).trans hm)
  rw [hv.pay] at he
  convert he.add hf using 1
  ring

include h in
lemma p_size (hq : S.Q C ≲ₐ R) (hg : P₀.G S ≲ₐ R) (ht : T*C.d₀ i S ≲ₐ R) :
    S.P C ≲ₐ R := by
  by_contra hn
  have hp := smaller hn
  have he := h.radial (mass_bound (same _) (hq.trans hp.weak))
    (hg.trans hp.weak) (ht.trans hp.weak)
  exact hn (he.reverse.close.2.trans ((((scalar_size _ _).bounded _).trans hg).add ht))

include hv in
lemma q_size (hp : S.P C ≲ₐ R) (hg : P₀.G S ≲ₐ R) (ht : M*C.l₀ j S ≲ₐ R) :
    S.Q C ≲ₐ R := by
  by_contra hn
  have hq := smaller hn
  have he := hv.transverse (mass_bound (hp.trans hq.weak) (same _))
    (hg.trans hq.weak) (ht.trans hq.weak)
  exact hn (he.reverse.close.2.trans ((((scalar_size _ _).bounded _).trans hg).add ht))

end Charged
end Spot
end FastSector

end STLC3
