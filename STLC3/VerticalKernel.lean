/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalCramer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {P : FastSector.Pattern C} {y : Fin n}

lemma Column.lateral (h : f.Column C j y (C.l₀ (i y) (f.spot C j 1)))
    (hs : (f.spot C j 1).Report P) (hv : P.Valid) (hi : (i y,false) ∈ P.roles)
    (hn : C.ε < 0)
    (hz : C.l₀ (i y) (f.spot C j 1)*(f.spot C j 1).z ≪ₐ (f.spot C j 1).y) :
    C.l₀ (i y) (f.spot C j 1)*f.colX C j y ≪ₐ (f.spot C j 1).x ∧
    C.l₀ (i y) (f.spot C j 1)*f.colY C j y ∼ₐ (f.spot C j 1).y := by
  have hh := hs.l_speed hv hi hz
  rw [C.sign_neg hn,neg_neg,one_mul] at hh
  exact ⟨h.x.resume (hs.l_drift hv hi),h.y'.step hh.error⟩

theorem solve_joint (A : f.Scene b α μ R k) (hj : f.Live j) (hj' : f.Live j')
    (hs : (f.spot C j 1).Report P) (hv : P.Valid) (hn : C.ε < 0)
    (hp : f.bill j ≲ₐ (f.spot C j 1).y)
    (hi : (i j,false) ∈ P.roles) (hi' : (i j',false) ∈ P.roles)
    (hd : f.Column C j j (C.l₀ (i j) (f.spot C j 1)))
    (hl : f.Column C j j' (C.l₀ (i j') (f.spot C j 1)))
    (hz : C.l₀ (i j) (f.spot C j 1)*(f.spot C j 1).z ≪ₐ (f.spot C j 1).y)
    (hz' : C.l₀ (i j') (f.spot C j 1)*(f.spot C j 1).z ≪ₐ (f.spot C j 1).y) :
    ∃ σ t, σ ≪ₐ 1 ∧ t ∼ₐ -1 ∧ f.Tests j j' σ (C.l₀ (i j) (f.spot C j 1))
      (t*C.l₀ (i j') (f.spot C j 1)) := by
  obtain ⟨ha,hb⟩ := ray_equiv hs.toBasic hp
  obtain ⟨hc,he⟩ := hd.lateral hs hv hi hn hz
  obtain ⟨hf,hg⟩ := hl.lateral hs hv hi' hn hz'
  obtain ⟨σ,t,hu,ht,hx,hy⟩ := cramer_vertical
    (ha.size.trans (scalar_factor hs.toBasic.xr.1.ne' _))
    (hb.upper.trans (scalar_factor hs.toBasic.yr.1.ne' _).1) hf hg hc he hs.xp.ne' hs.yp.ne'
  rw [← mul_assoc t] at hx hy
  exact ⟨σ,t,hu,ht,A.actual.eliminate hj hj' hx hy⟩

end Hierarchy.Family

end STLC3
