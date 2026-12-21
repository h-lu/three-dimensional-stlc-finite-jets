/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotCalibration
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

variable {e : FastLabel F X}

open Monom
namespace Spot
variable {f : Space → ℝ} {u₀ : ℝ × ℝ → ℝ}

variable {Q : Pattern (C.pivot e)} {d : Label m × Bool}
namespace Matched
variable (h : S.Matched P e Q)
include h

lemma new_key (hp : P.key ≠ 0) : Q.key ≠ 0 := by
  intro he
  have ht := h.profile.1
  rw [show Q.G (S.slide C e) = 0 by simp [Pattern.G,he]] at ht
  exact (P.positive hp h.toBasic).ne' ht.zero

lemma powers (hp : P.key ≠ 0) : P.a = Q.a ∧ P.b = Q.b :=
  h.indices hp (h.new_key hp) h.profile

lemma main (hd : d ∈ P.roles) : scalar tiny (Q.main d)*Q.G (S.slide C e) -
    scalar tiny (P.main d)*P.G S ≪ₐ P.G S := by
  have hs := h.next.scaled (d := d) (h.roles.symm ▸ hd)
  unfold Pattern.Scaled at hs
  exact (hs.reverse.trans h.profile.2).step (h.principal hd)

lemma quiet_new : Q.Quiet := by
  intro i hi
  by_cases he : Q.key = 0
  · by_contra hn
    have ht := Q.A_pos hn
    simp only [Pattern.a,he,↓reduceIte,lt_self_iff_false] at ht
  rw [h.roles] at hi
  have hu := h.main hi
  have hh : P.main (i,true) = 0 := h.quiet _ hi
  rw [hh,show scalar tiny 0 = 0 by rfl,zero_mul,sub_zero] at hu
  by_contra hn
  exact (hu.trans h.profile.1).not_ge (Q.positive he h.plane).ne' (scalar_factor hn _).2

lemma changed_main (hd : d ∈ P.roles) (hx : D.x ∼ₐ (S.slide C e).x)
    (hy : D.y ∼ₐ (S.slide C e).y) :
    scalar tiny (Q.main d)*Q.G D - scalar tiny (P.main d)*P.G S ≪ₐ P.G S :=
  (((Q.compare hx hy).error.trans h.profile.2).scaled_sub (scalar_size _ _)).step (h.main hd)

lemma same_time (hd : d ∈ P.roles) (hx : D.x ∼ₐ (S.slide C e).x)
    (hy : D.y ∼ₐ (S.slide C e).y) : (C.pivot e).unit d D ∼ₐ C.unit d S := by
  apply Equivalent.trans _ (h.time hd)
  apply Equivalent.div _ (equivalent_self _)
  unfold Lens.timeScale
  split
  · exact hx
  exact hy.div (hx.pow _)

end Matched
end Spot
end FastSector

end STLC3
