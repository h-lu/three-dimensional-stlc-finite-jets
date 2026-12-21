/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EventFree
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

variable {N a b : Value tiny} {E : Spot}


def Reads (S : Spot) (P : Pattern C) (R : Value tiny) (c : ℝ) :=
  S.Q C - scalar tiny c*P.G S ≪ₐ R

lemma Reads.unique {c d : ℝ} (hc : S.Reads P R c) (hd : S.Reads P R d)
    (hg : R ≲ₐ P.G S) (hp : P.key ≠ 0) (h : S.Basic) : c = d := by
  by_contra he
  have hu := hc.reverse.step hd
  rw [← sub_mul] at hu
  have hh := (scalar_factor (sub_ne_zero.mpr he) (P.G S)).2.faint hu
  exact unit_of_ne (P.positive hp h).ne' (hh.trans hg)

structure Steady (S D : Spot) (P : Pattern C) (R : Value tiny) : Prop where
  balance : S.balance P - D.balance P ≪ₐ R
  carry : ∀ c, S.Reads P R c → D.Reads P R c

lemma Steady.trans (h : S.Steady D P R) (k : D.Steady E P R) : S.Steady E P R :=
  ⟨h.balance.step k.balance,fun c hc => k.carry c (h.carry c hc)⟩

lemma Close.steady (h : S.Close D 0) (P : Pattern C) (hd : D.mass ≲ₐ R)
    (hg : P.G D ≲ₐ R) : S.Steady D P R := by
  refine ⟨h.balance P hd,?_⟩
  intro c hc
  exact (((h.signed C (no_size _) hd).2.reverse.step hc).step
    (((h.profile P).sub_small hg).scaled_sub (scalar_size _ _)))

lemma read_steady (hs : S.Reads P R r) (hd : D.Reads P R r) (hg : P.G D ≲ₐ P.G S)
    (hb : S.balance P - D.balance P ≪ₐ R) : S.Steady D P R := by
  refine ⟨hb,?_⟩
  intro c hc
  have he := hs.reverse.step hc
  rw [← sub_mul] at he
  have hu := (hg.mul_left _).faint he
  rw [sub_mul] at hu
  exact hd.step hu

lemma read_of_small (hq : S.Q C - (scalar tiny (P.B i)*P.G S + T*C.l₀ i S) ≪ₐ R)
    (hl : T*C.l₀ i S ≪ₐ R) : S.Reads P R (P.B i) := by
  rw [← sub_sub] at hq
  exact hq.resume hl

lemma profile_under (h : S.Basic) (hd : D.Basic) (hx : D.x ∼ₐ S.x) (hy : Under D.y S.y)
    (P : Pattern C) : Under (P.G D) (P.G S) := by
  rw [Pattern.G,Pattern.G]
  split
  · exact Under.of_le le_rfl le_rfl
  exact (((Under.of_equiv hd.xp.le hx).pow _).mul (hy.pow _)).div
    ((Under.of_equiv h.xp.le hx.symm).pow _) (pow_pos h.xp _)

end Spot
end FastSector

end STLC3
