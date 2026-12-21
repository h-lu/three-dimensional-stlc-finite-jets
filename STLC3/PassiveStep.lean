/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PassiveRates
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


structure Close (S D : Spot) (T : Value tiny) : Prop where
  radial : S.x ∼ₐ D.x
  lateral : S.y ∼ₐ D.y
  row : ∀ R, T ≲ₐ R → D.mass ≲ₐ R → S.Xp-D.Xp ≪ₐ R ∧ S.Yp-D.Yp ≪ₐ R

namespace Close
variable (h : S.Close D T) {E : Spot}
include h

lemma mass (ht : T ≲ₐ R) (hd : D.mass ≲ₐ R) : S.mass ≲ₐ R := by
  obtain ⟨hx,hy⟩ := h.row _ ht hd
  exact abs_sum (add_diff hx.weak (D.xp_size.trans hd)) (add_diff hy.weak (D.yp_size.trans hd))

lemma scale (ht : T ≲ₐ R) : S.Close D R :=
  ⟨h.radial,h.lateral,fun _ he => h.row _ (ht.trans he)⟩

lemma trans (g : D.Close E T) : S.Close E T := by
  refine ⟨h.radial.trans g.radial,h.lateral.trans g.lateral,fun _ ht he => ?_⟩
  obtain ⟨hx,hy⟩ := h.row _ ht (g.mass ht he)
  obtain ⟨ha,hb⟩ := g.row _ ht he
  exact ⟨hx.step ha,hy.step hb⟩

lemma signed (C : Lens V) (ht : T ≲ₐ R) (hd : D.mass ≲ₐ R) :
    S.P C - D.P C ≪ₐ R ∧ S.Q C - D.Q C ≪ₐ R := by
  obtain ⟨hx,hy⟩ := h.row _ ht hd
  rw [P,P,Q,Q,← mul_sub,← mul_sub]
  exact ⟨Faint.unit_mul (Dominated.neg_left.mpr (scalar_size _ _)) hx,
    Faint.unit_mul (scalar_size _ _) hy⟩

omit h in
lemma refl (S : Spot) (T : Value tiny) : S.Close S T :=
  ⟨equivalent_self _,equivalent_self _,fun _ _ _ => by simp only [sub_self]; exact ⟨no_cost _,no_cost _⟩⟩

end Close
end Spot
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}


lemma Passive.step (h : D.Passive C i M T) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) : (D.spot u).Close (D.spot v) T := by
  obtain ⟨_,_,hx,hy,_⟩ := h.toActive.passive h.kind hv (h.level _ hv) hu
  refine ⟨hx,hy,fun R ht hd => ?_⟩
  have hh := (h.toAdjoint.horizontal h.toMotion).coupled (M := R) (u := u) (v := v)
    (h.toAdjoint.transverse h.toMotion)
  simp only [arc_Xp,arc_Yp] at hh
  refine hh ?_ hu hv ((D.spot v).xp_size.trans hd) ((D.spot v).yp_size.trans hd)
  intro r hr
  obtain ⟨ha,hb⟩ := h.rates hr (last (abs_nonneg R) (D.spot r).mass_nn)
    (ht.trans (Dominated.abs_left.mp (first (abs_nonneg R) (D.spot r).mass_nn)))
  exact ⟨(h.short.bounded _).trans ha,(h.short.bounded _).trans hb⟩

end Leg
end FastSector

end STLC3
