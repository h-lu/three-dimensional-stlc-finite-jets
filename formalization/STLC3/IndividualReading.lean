/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IndividualTerm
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

open Monom
variable {d : Label m × Bool}

lemma Monom.First.unique {E : Set (ℕ × ℕ)} {u v : ℕ × ℕ}
    (hu : First E u S.x S.y) (hv : First E v S.x S.y) (hb : S.Basic) : u = v := by
  by_contra hn
  exact (hu.2 _ hv.1 (Ne.symm hn)).not_ge (val_pos u hb.xp hb.yp).ne' (hv.2 _ hu.1 hn).weak

namespace Individual
variable {J : Individual C i}
namespace Leads
variable (h : J.Leads S)
include h

lemma compare (hx : S.x ≍ₐ D.x) (hy : S.y ≍ₐ D.y) : J.Leads D :=
  Or.imp (fun hh => hh.congr hx hy) id h

lemma read (hb : S.Basic) : S.atPlane (C.G i) ∼ₐ J.raw S := by
  rcases h with he|he
  · exact (hb.shows (C.G_an i) he).leading hb he.1
  rw [hb.at_zero (flat (C.G_an i) he),raw,(J.constant he).1,
    show scalar tiny 0 = 0 from rfl,zero_mul]

lemma amount (hb : S.Basic) : C.l₀ i S*S.atPlane (C.G i) ∼ₐ J.amount S :=
  (h.read hb).mul_left _

lemma derivative (hb : S.Basic) :
    S.atPlane (Monom.dx (C.G i)) - scalar tiny J.key.1*J.raw S ≪ₐ J.raw S ∧
    S.atPlane (Monom.dy (C.G i)) - scalar tiny J.key.2*J.raw S ≪ₐ J.raw S := by
  rcases h with he|he
  · have hs := hb.shows (C.G_an i) he
    have hn : J.coeff ≠ 0 := he.1
    rw [raw,← mul_assoc,← mul_assoc]
    exact ⟨(hs.radial.read hb).trans (scalar_factor hn _).2,
      (hs.transverse.read hb).trans (scalar_factor hn _).2⟩
  have hz := hb.flat_control (flat (C.G_an i) he) 0
  simp only [hz.2.1.zero,hz.2.2.zero,raw,(J.constant he).1,show scalar tiny 0 = 0 from rfl,
    zero_mul,mul_zero,sub_zero]
  exact ⟨no_cost _,no_cost _⟩

lemma common (hs : S.Report P) (hi : (i,false) ∈ P.roles) :
    J.amount S - scalar tiny (P.B i)*P.G S ≪ₐ P.G S := by
  have hh := (h.amount hs.toBasic).symm
  exact (hh.error.trans (hs.scaled hi).bound).step (hs.scaled hi)

lemma bound (hs : S.Report P) (hi : (i,false) ∈ P.roles) : J.amount S ≲ₐ P.G S :=
  (h.amount hs.toBasic).lower.trans (hs.scaled hi).bound

lemma index (hs : S.Report P) (hi : (i,false) ∈ P.roles) (hc : P.B i ≠ 0) :
    V.shift (i,false) + J.key = P.key := by
  obtain ⟨u,hu,he⟩ := coeff_ne (P.main_ne hc)
  have ht := (P.nonempty hs.lead (P.main_key hi hc)).member hi hs.xp hs.yp hu he
  have hh := h.resolve_right (fun hn => hn ⟨u,hu⟩)
  rw [hh.unique ht hs.toBasic,he]

lemma powers (hs : S.Report P) (hi : (i,false) ∈ P.roles) (hc : P.B i ≠ 0) :
    J.a = P.a ∧ J.b = P.b := by
  have ht := h.index hs hi hc
  have hu := congrArg Prod.fst ht
  have hv := congrArg Prod.snd ht
  simp only [View.shift_v,Prod.fst_add,Prod.snd_add] at hu hv
  have he := V.height_le i
  rw [Individual.a,Individual.b,Pattern.a,ite_eq_right (P.main_key hi hc),Pattern.b]
  constructor <;> omega

end Leads
end Individual
end FastSector

end STLC3
