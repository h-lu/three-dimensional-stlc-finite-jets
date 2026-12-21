/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowMagnitude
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

theorem Fare.normalize (P : h.Fare V w l r t A₀ p) (W : h.Weighted V ν l r w)
    (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X) (C : Lens V) :
    ∃ L, h.Magnitude C w l r A₀ L := by
  classical
  let Z := fun L => L = A₀ ∨ Reaches I C w L ∨ h.Attains C w l r L
  have hz : ∃ L, Z L := ⟨A₀,.inl rfl⟩
  let L := Nat.find hz
  have hm : ∀ n, Z n → L ≤ n := fun _ hn => Nat.find_min' hz hn
  have hh : Z L := Nat.find_spec hz
  refine ⟨L,?_,hm A₀ (.inl rfl),?_,?_,hh⟩
  · rcases hh with he|he|he
    · exact P.width.trans he.ge
    · exact he.bound hr
    exact he.bound W A hc hr
  · intro d hd k l hn
    exact hm _ (.inr (.inl ⟨d,hd,k,l,rfl,hn⟩))
  intro j hj ρ hρ
  have ha := Record.state f C j ρ
  have hd := Record.dual f C j ρ
  refine ⟨ha,hd,Record.origin f C j ρ,Record.vertical f C j ρ,
    (W.record_x C hj hρ).2.1,(W.record_y C hj hρ).1,?_,?_⟩
  · exact from_minimum (Sheet.eval_an hd F.ex) (fun _ hn =>
      hm _ (.inr (.inr ⟨j,hj,ρ,hρ,.inl hn⟩)))
  exact from_minimum (Sheet.eval_an hd F.ey) (fun _ hn =>
    hm _ (.inr (.inr ⟨j,hj,ρ,hρ,.inr hn⟩)))

namespace Magnitude
variable (M : h.Magnitude C w l r A₀ L)
include M

lemma power : 0 < L := w.ypos.trans_le M.width

lemma t_le (P : h.Fare V w l r t A₀ p) : t ≤ L := by
  obtain ⟨x,hx⟩ := P.hit
  rw [← hx]
  apply le_trans _ M.width
  unfold View.δ PlaneWeight.lag
  refine max_le ?_ ?_
  · unfold PlaneWeight.radTime
    split
    · exact w.sorted
    exact Nat.zero_le _
  unfold PlaneWeight.sideTime
  cases V.order (i (h.index p x)) <;> simp

lemma model (P : h.Fare V w l r t A₀ p) (hr : AxisChoice.Ready F X) (hd : d ∈ I) :
    Nonempty (C.Model w t L d) :=
  Lens.model hr M.width (P.least d hd) (M.t_le P) (M.height d hd)

lemma small (P : h.Fare V w l r t A₀ p) (A : f.Scene b α μ R k)
    (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    grain^t * along tiny (fun s => (f.record C j).pairing s (s,ρ)) ≪ₐ grain^L :=
  ((Record.small C A hj.2 hρ).mul_left _).trans ((P.scale hj).trans (grain_below M.cost))

end Magnitude
end Node
end Hierarchy.Family

end STLC3
