/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlatAdjoint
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

namespace Blowup
variable {Z : h.Blowup A C w l r t L p}
variable {c e c' e' : ℕ} {z : Fin n}

variable {ι : Type} {T : Set ℝ} {x : ℝ}
open Mode



def Null (Z : h.Blowup A C w l r t L p) (j : Fin n) := (Z.piece j).p 0 = (0,0,1)

namespace Flat
variable (hZ : Z.Flat)
include hZ

lemma at_point (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    Z.Null j ↔ (Z.piece j).p ρ = (0,0,1) :=
  ⟨hZ.transport hj (left_mem_Icc.mpr zero_le_one) hρ,
    hZ.transport hj hρ (left_mem_Icc.mpr zero_le_one)⟩

lemma transfer (hj : h.Present l r j) (hk : h.Present l r j') (he : j < j') :
    Z.Null j ↔ Z.Null j' := by
  let P := fun u v : Fin n => f.Live u → f.Live v → (Z.Null u ↔ Z.Null v)
  suffices P j j' from this hj.2 hk.2
  refine interval_induction P j j' ?_ he
  intro u v hu hv huv ih hlu hlv
  have hp : h.Present l r u := ⟨hj.1.between hk.1 hu,hlu⟩
  have hq : h.Present l r v := ⟨hj.1.between hk.1 hv,hlv⟩
  by_cases hd : ∃ z ∈ Ioo u v, f.Live z
  · obtain ⟨z,hz,hh⟩ := hd
    exact ((ih z hz).1 hlu hh).trans ((ih z hz).2 hh hlv)
  have hl : (Z.piece u).linked (Z.piece v) :=
    Z.magnitude.linked Z.fare Z.window A hp hq huv (fun z h₁ h₂ hh => hd ⟨z,⟨h₁,h₂⟩,hh⟩)
  rw [hZ.at_point hp (right_mem_Icc.mpr zero_le_one),hl.2]
  rfl

lemma all (hj : h.Present l r j) (hz : Z.Null j) (hk : h.Present l r j')
    (hρ : ρ ∈ Icc (0:ℝ) 1) : Zero (Z.piece j') ρ := by
  refine Z.zero_of_dual hk hρ ((hZ.at_point hk hρ).mp ?_)
  rcases lt_trichotomy j j' with he|rfl|he
  · exact (hZ.transfer hj hk he).mp hz
  · exact hz
  exact (hZ.transfer hk hj he).mpr hz

lemma impossible (hj : h.Present l r j) (hz : Z.Null j) : False := by
  have hn := pow_ne_zero L grain_pos.ne'
  rcases Z.magnitude.hit with hh|⟨d,hd,_,_,he,hh⟩|⟨y,hy,ρ,hρ,hh⟩
  · obtain ⟨x,hx⟩ := Z.fare.attained
    rw [← hh] at hx
    have hp := Present.index x Z.fare.early (show p.val < r by rw [Z.fare.last]; omega)
    have hr := left_mem_Icc.mpr (zero_le_one (α := ℝ))
    obtain ⟨ha,hb⟩ := hZ.all hj hz hp hr
    have he : (Z.piece (h.index p x)).pay (Z.chosen hp.1).limit 0 = 0 := by
      rw [Piece.pay,ha]
      simp [Sheet.dot3,hZ.zero_height hp hr hb]
    exact ((Z.paid hp hr).mp he).not_ge hn hx
  · exact (Z.model d hd).reaches he hh (hZ d hd)
  have hp := Z.magnitude.covariant Z.fare Z.window A hy hρ (hZ.all hj hz hy hρ).1
  exact hh.elim (hp.1.not_ge hn) (hp.2.not_ge hn)

end Flat
end Blowup
end Node
end Hierarchy.Family

end STLC3
