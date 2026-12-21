/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BuildLocalPair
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

open PlaneWeight Visit Sheet 
variable {w : PlaneWeight} {L : ℕ} {M : Value tiny} {y : Fin n}

open Hinge
variable {Y : System m} {P : Depot X} {Q : Depot Y} {c : ℝ}
variable {σ x z d₁ d₂ : Value tiny}


structure Transported (f : Family B D F i X univ K) (C : Lens V) (j j' : Fin n)
    (d e M : Value tiny) : Prop where
  x : e * (f.pullX C j j' - (f.spot C j 1).vx (C.vector (i j'))) ≪ₐ (f.spot C j 1).x
  y : e * (f.pullY C j j' - (f.spot C j 1).vy (C.vector (i j'))) ≪ₐ (f.spot C j 1).y
  twist : d*e*(f.twist j j' -
    (f.spot C j 1).bracket (C.vector (i j)) (C.vector (i j'))) ≪ₐ M
  gap : e*f.interim j j' ≪ₐ M

lemma Adjoins.transported (h : f.Adjoins j j') (C : Lens V) (d e M : Value tiny) :
    f.Transported C j j' d e M := by
  have hh := f.pull_exact C j j' ((h.both.filter_mono tiny_le).mono fun _ h => h.2)
  have he : f.interim j j' = 0 := along_eq.mpr (h.no_gap.filter_mono tiny_le)
  have hs : f.twist j j' = _ := Record.skew C h
  constructor <;> simp [hh.1,hh.2,he,hs,no_cost]

theorem transport_of_gap {P₀ : FastSector.Pattern C}
    (hs : (f.spot C j 1).Report P₀) (hv : P₀.Valid)
    (he : j < j') (hj : f.Live j) (hj' : f.Live j')
    (hw : (f.spot C j 1).Fits w)
    (hd₁ : d₁ ≲ₐ V.factor w (i j)) (hd₂ : d₂ ≲ₐ V.factor w (i j'))
    (hm : (f.spot C j 1).mass ≲ₐ M) (hy : M ≲ₐ (f.spot C j 1).y)
    (hz : (f.spot C j 1).z ≲ₐ M) (ht : Solid M)
    (ha : ∀ y ∈ Icc j j', f.Live y →
      V.factor w (i y) * (f.spot C j 1).atPlane (C.G (i y)) ≲ₐ M)
    (ho : ∀ y ∈ Ioo j j', f.Live y → V.δ w (i y) = 0) :
    f.Transported C j j' d₁ d₂ M := by
  obtain ⟨L,hc⟩ := ht.cutoff
  have hl := grain_index (l := w.y) (hc.1.trans (hy.trans hw.2.1))
  obtain ⟨A,hA⟩ := hs.toBasic.focus C hw hl (hc.bound hs.toBasic.z_an hz)
  obtain ⟨E,hE⟩ := LocalPair.build A hl he hA hv.ready
    (fun y hy hh => hs.admits hw hc (ha y hy hh)) ho
  have hu := E.change hw
  have hh := E.twist hs.toBasic hw hc hm
  rw [← hE j (left_mem_Icc.mpr he.le) hj] at hd₁
  rw [← hE j' (right_mem_Icc.mpr he.le) hj'] at hd₂
  exact ⟨(hd₂.mul_right _).faint hu.1,(hd₂.mul_right _).faint hu.2,
    ((hd₁.mul hd₂).mul_right _).faint hh.1,(hd₂.mul_right _).faint hh.2⟩
end Hierarchy.Family

end STLC3
