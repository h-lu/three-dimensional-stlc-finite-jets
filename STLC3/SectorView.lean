/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NodeSectors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

variable {S : Set State}

variable {H : Fan F X} {M : Set (FastLabel F X)}


structure View (H : Fan F X) where
  side : Bool
  ref : FastLabel F X
  sx : Bool
  sy : Bool

instance (H : Fan F X) : Finite (View H) :=
  Finite.of_injective (fun V : View H => (V.side,V.ref,V.sx,V.sy))
    (by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩; simp)


namespace View
variable (V : View H)
open Fan

def box := H.box V.side V.ref
def X₁ := H.x V.side V.ref
def Y₁ := H.y V.side V.ref
def Z₁ := H.z V.side V.ref
def x (q : State) := Fan.sign V.sx * V.X₁ q
def y (q : State) := Fan.sign V.sy * V.Y₁ q

lemma x_abs (q : State) : |V.x q| = |V.X₁ q| := by rw [x,abs_mul,sign_abs,one_mul]
lemma y_abs (q : State) : |V.y q| = |V.Y₁ q| := by rw [y,abs_mul,sign_abs,one_mul]

structure Fits (M : Set (FastLabel F X)) (S : Set State) : Prop where
  region : H.Dominates S V.side
  nearest : H.Nearest S M V.side V.ref
  pos : ∀ q ∈ S, 0 < V.x q ∧ 0 < V.y q

lemma exists_of (h : H.Good S) (hc : IsPreconnected S) (hs : S.Nonempty) (hm : M.Nonempty) :
    ∃ V : View H, V.Fits M S := by
  obtain ⟨u,hu⟩ := h.sector hc hs
  obtain ⟨a,ha⟩ := h.nearest hc hs u hm
  obtain ⟨σ,hσ⟩ := fixed hc hs (fun _ => h.time u a)
  obtain ⟨τ,hτ⟩ := fixed hc hs (fun _ => h.transverse u a)
  exact ⟨⟨u,a,σ,τ⟩,hu,ha,fun q hq => ⟨hσ q hq,hτ q hq⟩⟩

lemma scale_level (hp : Level F p) (s : ℝ) : Level F (fun x => s*p x) := by
  refine ⟨analyticAt_const.fun_mul hp.analytic,by simp [hp.zero],?_⟩
  have hd : HasFDerivAt (fun x => s*p x) (s • fderiv ℝ p 0) 0 :=
    hp.analytic.differentiableAt.hasFDerivAt.const_smul s
  rw [hd.fderiv]
  simp [hp.flat]

lemma scale_row (hp : Level F p) (s : ℝ) (w : Plane) :
    row F (fun x => s*p x) w = s * row F p w := by
  have hd : HasFDerivAt (fun x => s*p x) (s • fderiv ℝ p 0) 0 :=
    hp.analytic.differentiableAt.hasFDerivAt.const_smul s
  rw [row,hd.fderiv]
  rfl

lemma first : Level F V.x := scale_level V.box.first _
lemma second : Level F V.y := scale_level V.box.second _

lemma oriented : wedge F V.x V.y ≠ 0 := by
  have hh : wedge F V.x V.y =
      Fan.sign V.sx * Fan.sign V.sy * wedge F V.box.D.Y.T V.box.D.Y.A := by
    change wedge F (fun q => Fan.sign V.sx * V.box.D.Y.T q) (fun q => Fan.sign V.sy * V.box.D.Y.A q) = _
    simp only [wedge,scale_row V.box.first,scale_row V.box.second]
    ring
  rw [hh]
  exact mul_ne_zero (mul_ne_zero (sign_ne _) (sign_ne _)) V.box.wedge_ne

end View
end FastSector
end STLC3
