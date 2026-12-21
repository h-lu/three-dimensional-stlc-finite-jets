/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SignedSweep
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
open MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ}

def rotation (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) (ρ : ℝ) :=
  along tiny ((f.record C j).spin F (C.field (i j)) ρ)

namespace GroupWord
variable (G : GroupWord f κ N) (C : Lens V) (x : Fin N)

lemma rotation_eq (hρ : ρ ∈ Icc (0:ℝ) 1) :
    f.rotation C (G.idx x) ρ =
      scalar tiny (C.ε*C.η) * G.area V x (fun _ => ρ) := by
  apply along_eq.mpr
  let q := G.raw.q x (fun _ => ρ)
  have ht := G.raw_limit x (fixed_inside hρ)
  filter_upwards [ht.eventually C.coordinates.near,ht.eventually (C.relates (i (G.idx x))).eq,
    ht.eventually (V.box.relates (i (G.idx x))).eq,ht.eventually C.orientation,
    G.box_tangent V x (fixed_inside hρ),
    (f.segment_solves _ (G.live x)).filter_mono tiny_le] with s hc hr hv ha hb hs
  change Transport.area F (fderiv ℝ ((G.raw.A x).convertSheet C.χ C.ψ 1 1).q
    (s,ρ) (s,0)) (C.field (i (G.idx x)) (C.χ (q s))) = C.ε*C.η *
    Transport.area F ((G.inBox V).J x (fun _ => ρ) s)
      (V.box.field (G.letter (G.l x)) (V.box.χ (q s)))
  unfold q
  rw [Sheet.state_deriv hc (hs ρ hρ).state,← G.tag,hb,← hr,← hv]
  exact ha (G.raw.J x (fun _ => ρ) s) _

lemma rotation_bound (hρ : ρ ∈ Icc (0:ℝ) 1) :
    G.area V x (fun _ => ρ) ≲ₐ f.rotation C (G.idx x) ρ := by
  rw [G.rotation_eq C x hρ]
  have ht : 1 ≲ₐ scalar tiny (C.ε*C.η) := by
    rw [← Dominated.abs_right,← along_const,← along_abs]
    simp only [abs_mul,show |C.ε| = 1 from Fan.sign_abs _,show |C.η| = 1 from Fan.sign_abs _,one_mul]
    exact same _
  simpa only [one_mul] using ht.mul_right (G.area V x (fun _ => ρ))

end GroupWord

end Hierarchy.Family

end STLC3
