/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PoolReading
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

open Monom
variable {Ω : Set (Label m × Bool)} {d : Label m × Bool} {e : ℕ × ℕ} {S : Spot}


namespace View
variable (V : View H)
def height (i : Label m) := (V.order i).getD 0
def cap := Finset.univ.sup V.height

lemma height_le (i : Label m) : V.height i ≤ V.cap :=
  Finset.le_sup (Finset.mem_univ _)

lemma height_eq (ho : V.order i = some k) : V.height i = k := by simp [height,ho]

/-- The horizontal entry has tag true, and the transverse entry has tag false. -/
def shift (d : Label m × Bool) : ℕ × ℕ :=
  if d.2 then (V.cap+1,0) else (V.cap - V.height d.1,1)

@[simp] lemma shift_h (i : Label m) : V.shift (i,true) = (V.cap+1,0) := rfl
@[simp] lemma shift_v (i : Label m) : V.shift (i,false) = (V.cap-V.height i,1) := rfl

lemma coeff_h (f : ℝ × ℝ → ℝ) (a : ℕ × ℕ) (i : Label m)
    (hc : coeff f (V.shift (i,true)) a ≠ 0) : V.cap < a.1 := by
  obtain ⟨b,_,rfl⟩ := coeff_ne hc
  simp only [shift_h,Prod.fst_add]
  omega

lemma coeff_v (f : ℝ × ℝ → ℝ) (a : ℕ × ℕ) (i : Label m)
    (hc : coeff f (V.shift (i,false)) a ≠ 0) :
    0 < a.2 ∧ V.cap ≤ a.1 + V.height i := by
  obtain ⟨b,_,rfl⟩ := coeff_ne hc
  rw [shift_v,Prod.fst_add,Prod.snd_add]
  dsimp; omega

end View

namespace Lens
variable (C : Lens V)

def series (d : Label m × Bool) := C.G d.1
def joint (Ω : Set (Label m × Bool)) := pool Ω V.shift C.series
def gain (e : ℕ × ℕ) (d : Label m × Bool) := coeff (C.series d) (V.shift d) e

lemma gain_carrier (hr : AxisChoice.Ready F X) (ho : V.order C.carrier = some k)
    (he : e.1 = V.cap) : C.gain e (C.carrier,false) = 0 := by
  by_contra hn
  obtain ⟨b,hb,h⟩ := coeff_ne hn
  have ha := V.height_le C.carrier
  rw [View.shift_v,V.height_eq ho] at h
  rw [V.height_eq ho] at ha
  have hx := congrArg Prod.fst h
  simp only [Prod.fst_add,he] at hx
  have he' : b.1 = k := by omega
  apply hb
  rw [he']
  exact Taylor.row_zero (C.removed hr ho) _

lemma gain_reference (e : ℕ × ℕ) : C.gain e (V.ref.val,true) = 0 := by
  by_contra hn
  obtain ⟨b,hb,_⟩ := coeff_ne hn
  have ht : ∀ᶠ y in 𝓝 (0:ℝ), Taylor.row (C.G V.ref.val) b.1 y = 0 := by
    have hl : Tendsto (fun y : ℝ => ((0:ℝ),y)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hl.eventually C.G_ref.eventually_nhds] with y hy
    have hu : Tendsto (fun x : ℝ => (x,y)) (𝓝 0) (𝓝 (0,y)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (Taylor.term_congr (f := fun x => C.G V.ref.val (x,y)) (g := fun _ => 0)
      (hu.eventually hy) b.1).trans (Taylor.leading_term (Leading.zero _))
  exact hb (Taylor.row_zero ht _)

end Lens
end FastSector

end STLC3
