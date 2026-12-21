/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ZeroSingle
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
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N : Value tiny}

namespace VBound
variable (h : S.VBound P i T N)
include h

lemma fee_bound (hg : P.G S ≲ₐ R) (hr : N*S.x ≲ₐ R) (hq : S.Q C ≲ₐ R) :
    T*C.l₀ i S ≲ₐ R := by
  by_contra hn
  have hs := smaller hn
  exact hn ((h.isolated (hg.faint hs) (hr.trans hs.weak)).lower.trans hq)

lemma fee_main (hg : P.G S ≪ₐ R) (hr : N*S.x ≲ₐ R) (hq : S.Q C ∼ₐ R) :
    T*C.l₀ i S ∼ₐ R := by
  have ht := h.fee_bound hg.weak hr hq.upper
  have he := h.q_formula hg.weak hr ht
  rw [add_comm,← sub_sub] at he
  exact (he.resume (Faint.unit_mul (scalar_size _ _) hg)).reverse.step hq.error

end VBound

lemma HPath.amount (J : S.HPath D P N) (h : S.VBound P i T N) (k : D.VBound P j M N)
    (hg : P.G S ≪ₐ T*C.l₀ i S) (hr : N*S.x ≲ₐ T*C.l₀ i S)
    (hg' : P.G D ≪ₐ T*C.l₀ i S) (hr' : N*D.x ≲ₐ T*C.l₀ i S) :
    T*C.l₀ i S ∼ₐ M*C.l₀ j D := by
  have hq := h.isolated hg hr
  have hp := J.travel _ ⟨hg.weak,.inl hg,(h.toBasic.thin.bounded _).trans hr⟩
    ⟨hg'.weak,.inl hg',(k.toBasic.thin.bounded _).trans hr'⟩ hq.upper
  exact (k.fee_main hg' hr' (hp.reverse.step hq.error)).symm

lemma HPath.drop {K : ℝ} (J : S.HPath D P N)
    (h : S.VBound P i T N) (k : D.VBound P j M N)
    (hn : C.ε < 0) (hk : C.Room K 2) (he : scalar tiny K*T < M)
    (hg : P.G S ≪ₐ T*C.l₀ i S) (hr : N*S.x ≲ₐ T*C.l₀ i S)
    (hg' : P.G D ≪ₐ T*C.l₀ i S) : V.height j < V.height i :=
  h.height_drop k.toCharged hk he (J.falling hn) J.level
    (J.amount h k hg hr hg' (((J.falling hn).weak.mul_left _).trans hr))

end Spot
end FastSector

end STLC3
