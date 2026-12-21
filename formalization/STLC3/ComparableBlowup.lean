/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FocusDual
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
variable {A : f.Scene b α μ R k} {j' y : Fin n}

structure Blowup (h : f.Node a I) (_A : f.Scene b α μ R k) (C : Lens V)
    (w : PlaneWeight) (l r t L : ℕ) (p : Fin B) where
  ν : Power
  cost : ℕ
  ready : AxisChoice.Ready F X
  common : f.Common
  positive : h.Positive C l r
  member : C.carrier ∈ I
  carrier : V.Carrier C.carrier ν
  window : h.Weighted V ν l r w
  fare : h.Fare V w l r t cost p
  magnitude : h.Magnitude C w l r cost L
  model : ∀ d ∈ I, C.Model w t L d

lemma Comparable.blowup (P : h.Comparable V ν l r) (W : h.Window V l r)
    (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X) (hp : l < r) :
    ∃ C : Lens V, ∃ w t L p, Nonempty (h.Blowup A C w l r t L p) := by
  obtain ⟨d,hd,he⟩ := P.carrier
  obtain ⟨C,hC,hu⟩ := W.positive_lens A hc d
  obtain ⟨w,hW⟩ := W.weights A hc hr P hp
  obtain ⟨t,K,p,hP⟩ := hW.fare A hc hr hp
  obtain ⟨L,hM⟩ := hP.normalize hW A hc hr C
  exact ⟨C,w,t,L,p,⟨ν,K,hr,hc,hu,hC ▸ hd,hC ▸ he,hW,hP,hM,
    fun _ hx => Classical.choice (hM.model hP hr hx)⟩⟩

lemma Present.enlarge {R : ℕ} (hj : h.Present l r j) (he : r ≤ R) : h.Present l R j :=
  ⟨⟨hj.1.1,hj.1.2.trans_le (edge_mono f a (Nat.mul_le_mul_right _ he))⟩,hj.2⟩

namespace Blowup
variable (Z : h.Blowup A C w l r t L p)

def piece (_ : h.Blowup A C w l r t L p) (j : Fin n) := limiting f C w t L j

def chosen (hj : h.InWindow l r j) := Z.model (i j) (hj.mem Z.window.bound)

include Z
lemma whole (hj : h.Present l p.val j) : h.Present l r j :=
  hj.enlarge (by rw [Z.fare.last]; omega)

lemma normalized (hj : h.Present l r j) : (f.record C j).Normalized F w t L :=
  Z.magnitude.normalized Z.fare Z.window A hj

lemma laws (hj : h.Present l r j) :
    (Z.piece j).Laws t (Z.chosen hj.1).limit :=
  Z.magnitude.laws Z.fare Z.window A Z.common Z.ready hj _

lemma paid (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (Z.piece j).pay (Z.chosen hj.1).limit ρ = 0 ↔
      V.factor w (i j) * f.slotCharge j ≪ₐ grain^L :=
  Z.magnitude.pay_iff Z.fare Z.window A hj _ hρ

lemma free (hj : h.Present l p.val j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (Z.piece j).pay (Z.chosen (Z.whole hj).1).limit ρ = 0 :=
  Z.magnitude.unpriced Z.fare Z.window A hj _ hρ

lemma wind (hj : h.Present l r j) (ht : 0 < (Z.piece j).τ) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    0 < FastSector.wind (w.ratio w.y) ((Z.piece j).q ρ)
      ((Z.chosen hj.1).limit ((Z.piece j).q ρ)) :=
  Z.magnitude.wind_pos Z.fare Z.window A Z.common Z.ready Z.positive hj _
    (Z.window.moving A Z.common Z.ready hj.1 ht).2 hρ

end Blowup
end Node
end Hierarchy.Family

end STLC3
