/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualTangent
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

variable {d e : Value tiny} 


def Cancel (S : Spot) (Y W : Space → Space) (σ a b : Value tiny) :=
  (σ*S.dx+a*S.vx Y+b*S.vx W = 0) ∧ (σ*S.dy+a*S.vy Y+b*S.vy W = 0)

end Spot
end FastSector

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open Visit
namespace Adjoins
variable (h : f.Adjoins j j') {σ l₀ h₀ : Value tiny} {T : Value tiny}
include h


def vary (σ a b : Value tiny) : Switch ℝ n :=
  ⟨j,j',Scale.repr σ,Scale.repr a,Scale.repr b,h.lt⟩

omit h in
lemma normal_ne (f : Family B D F i X univ K) (C : Lens V) :
    f.covector 0 (C.normal 0) ≠ 0 := by
  rw [C.normal_zero]
  simp [Frame.ez,covector,Frame.normal]

lemma cancel (he : (f.spot C j 1).Cancel (C.vector (i j)) (C.vector (i j')) σ l₀ h₀) :
    ∀ᶠ s in tiny, (h.vary σ l₀ h₀).Aligns f id C.normal s := by
  apply h.aligns rfl rfl C.normal_an (normal_ne _ _)
  let p := h.vary σ l₀ h₀
  let w := after f j
  let u (s : ℝ) := p.σ s • radial w.q s + p.l s • X.vertex (i j) (w.q s) +
    p.h s • X.vertex (i j') (w.q s)
  let v (s : ℝ) := fderiv ℝ C.read (w.q s) (u s)
  have hx : along tiny (fun s => (v s).1) = 0 := by
    simp only [v,u,p,vary,w,map_add,map_smul,Prod.fst_add,Prod.smul_fst,
      smul_eq_mul,along_add,along_mul,along_repr]
    simpa only [Record.dx,Record.vx] using! he.1
  have hy : along tiny (fun s => (v s).2.1) = 0 := by
    simp only [v,u,p,vary,w,map_add,map_smul,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
      smul_eq_mul,along_add,along_mul,along_repr]
    simpa only [Record.dy,Record.vy] using! he.2
  filter_upwards [along_eq.mp hx,along_eq.mp hy,(w.q_limit.mono_left tiny_le).eventually C.write_read]
    with s h₁ h₂ hc
  have ht : v s = (v s).2.2 • eZ := by
    change (v s).1 = 0 at h₁
    change (v s).2.1 = 0 at h₂
    ext <;> simp [eZ,h₁,h₂]
  use (v s).2.2
  change u s = (v s).2.2 • C.normal (w.q s)
  have hh : fderiv ℝ C.write (C.read (w.q s)) (v s) = u s := hc _
  rw [ht,map_smul] at hh
  exact hh.symm

end Adjoins
end Hierarchy.Family

end STLC3
