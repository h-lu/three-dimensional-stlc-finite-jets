/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalDensity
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

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

variable {M : Value tiny} 
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : 0 < C.ε)
include D₀ ha hk hn

omit D₀ in
lemma end_upper (hj : h.Centered P g l r false j)
    (hg : P.G (f.spot C j 1) ≲ₐ M)
    (hr : h.groupCharge g*(f.spot C j 1).x ≲ₐ M) :
    f.slotCharge j*C.l₀ (i j) (f.spot C j 1) ≲ₐ M := by
  obtain ⟨x,hx,he⟩ := hj.later
  obtain ⟨y,_,hy,hyj,hh⟩ := hj.toPlay.next hx he
  rcases hy with hy|hy
  · exact (W.joinL A hk hj hy hyj hh hg hr).1
  exact W.exit_upper A ha hn hj.toPlay hy hyj hh hg hr

theorem outward (hj : h.Centered P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hg : P.G (f.spot C j ρ) ≲ₐ M)
    (hr : h.groupCharge g*(f.spot C j ρ).x ≲ₐ M) :
    f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) ≲ₐ M := by
  by_contra hm
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have L := W.phase A hj.cell hj.mem
  have hd := W.point hj.cell h₁
  have hb := W.big_all D₀ hj.toPlay hρ (hr.trans (smaller hm).weak)
  have hu := (W.charge hj.cell).2.mul_faint (hb _ (hj.cell.present W.bound) _ h₁)
  have hv := Pattern.decrease ha W.zone.valid hd.toBasic (W.point hj.cell hρ).toBasic
    (L.fix_x h₁ hρ) (below hd.yp.le (L.y_falls hn hρ).1) (hg.faint (smaller hm))
  have he := W.end_upper A ha hk hn hj (left_abs _ _) (right_abs _ _)
  exact unit_of_ne (mul_pos (f.slotCharge_pos _) (hd.weight W.zone.valid hj.mem)).ne'
    (he.faint (hv.sum_small hu))

theorem outbound (hj : h.Centered P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hg : P.G (f.spot C j ρ) ≲ₐ M)
    (hr : h.groupCharge g*(f.spot C j ρ).x ≲ₐ M) :
    (f.spot C j ρ).mass ≲ₐ M ∧ (f.spot C j ρ).Q C -
      (scalar tiny (P.B (i j))*P.G (f.spot C j ρ) +
        f.slotCharge j*C.l₀ (i j) (f.spot C j ρ)) ≪ₐ M :=
  W.portion A hj hρ hg hr (W.outward A D₀ ha hk hn hj hρ hg hr)

end Clear
end Node
end Hierarchy.Family

end STLC3
