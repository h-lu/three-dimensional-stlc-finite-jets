/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PassiveValue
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

namespace Active
variable (h : S.Active C i M T)
include h


lemma passive_rates (hs : S.Passive V i) (hl : S.Low M) (hm : S.mass ≲ₐ R)
    (ht : T ≲ₐ R) (hb : S.budget ≲ₐ R) (hg : S.Regular (C.G i)) :
    S.Xrate (C.vector i) ≲ₐ R ∧ S.Yrate (C.vector i) ≲ₐ R := by
  obtain ⟨hx,hy,hf⟩ := h.passive_plane hs hl hm
  obtain ⟨ha,hb⟩ := h.passive_gradient hs hl hm ht hb hg
  have hu (v : Space) := h.toBasic.majorant (grad_an (C.u_an i) v)
  have hv := h.toBasic.majorant (grad_an (C.f_an i) eY)
  have hz := h.toBasic.unit.upper
  have h₁ := S.xp_size.trans hm
  have h₂ := S.yp_size.trans hm
  constructor
  · rw [Xrate,h.toBasic.push_pay,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
    exact hx.sub ((((same S.x).mul_bound (hu eX) |>.mul_right _).trans h₁).add hf |>.add
      (ha.mul_bound hz))
  rw [Yrate,h.toBasic.push_pay,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
  exact hy.sub ((((h.narrow.weak.mul_bound (hu eY)).mul_right _).trans h₁).add
    (((same S.y).mul_bound hv |>.mul_right _).trans h₂) |>.add (hb.mul_bound hz))

end Active
end Spot
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}


structure Passive (D : Leg) (C : Lens V) (i : Label m) (M T : Value tiny) : Prop
    extends D.Active C i M T, D.Adjoint (C.vector i) where
  kind : D.SClass V i
  level : ∀ r ∈ Icc (0:ℝ) 1, (D.spot r).Low M
  budget : ∀ r ∈ Icc (0:ℝ) 1, (D.spot r).budget ≪ₐ T
  regular : ∀ r ∈ Icc (0:ℝ) 1, (D.spot r).Regular (C.G i)

namespace Passive
variable (h : D.Passive C i M T)
include h

lemma kind_at (hu : u ∈ Icc (0:ℝ) 1) : (D.spot u).Passive V i :=
  ⟨h.kind.1,h.kind.2 _ hu⟩

lemma rates (hu : u ∈ Icc (0:ℝ) 1) (hm : (D.spot u).mass ≲ₐ R) (ht : T ≲ₐ R) :
    (D.spot u).Xrate (C.vector i) ≲ₐ R ∧ (D.spot u).Yrate (C.vector i) ≲ₐ R :=
  (h.point _ hu).passive_rates (h.kind_at hu) (h.level _ hu) hm ht
    ((h.budget _ hu).weak.trans ht) (h.regular _ hu)

end Passive
end Leg
end FastSector

end STLC3
