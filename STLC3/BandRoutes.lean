/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RegularBand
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
variable (Z : h.Blowup A C w l r t L p)
variable {c e c' e' : ℕ} {z : Fin n}

variable {ι : Type} {T : Set ℝ} {x : ℝ}
open Mode

abbrev meets (j : Fin n) (d : Label m) :=
  (Z.piece j).Fits (w.ratio w.y) (w.ratio L) (Z.mode d)

abbrev route (T : Set ℝ) (j : Fin n) (d : Label m) :=
  (Z.piece j).Route Z.mode (w.ratio w.y) (w.ratio L) T d

abbrev trail (d : Label m) := Mode.Trail Z.mode (w.ratio w.y) (w.ratio L) d

abbrev force (d e : Label m) :=
  (Z.mode d).force (Z.mode e) (w.ratio w.y) (w.ratio L)

def Even (j j' : Fin n) : Prop :=
  ∀ y z, j ≤ y → z ≤ j' → Z.Jump y z → Z.force (i y) (i z) = 0


lemma Even.sub {Z : h.Blowup A C w l r t L p} (ha : Z.Even j j') (hy : j ≤ y) (hz : z ≤ j') :
    Z.Even y z := fun _ _ hu hv hj => ha _ _ (hy.trans hu) (hv.trans hz) hj

lemma Even.flip {Z : h.Blowup A C w l r t L p} (ha : Z.force d (i j) = 0) :
    Z.force (i j) d = 0 := by
  unfold force at *
  rw [Mode.force_swap,ha,neg_zero]

variable {Z}
namespace Band
variable (R₀ : Z.Band c e T)
include R₀

lemma sub (hl : c ≤ c') (hr : e' ≤ e) : Z.Band c' e' T :=
  ⟨R₀.lower.trans hl,hr.trans R₀.upper,
    fun _ hj => R₀.clear _ (hj.extend hl hr),R₀.reg,fun _ hj => R₀.mem _ (hj.extend hl hr)⟩

lemma inside (hj : h.Present c e j) : h.Present l p.val j := hj.extend R₀.lower R₀.upper

lemma full (hj : h.Present c e j) : h.Present l r j := Z.whole (R₀.inside hj)

lemma mid (hj : h.Present c e j) (hk : h.Present c e j') (hy : y ∈ Icc j j')
    (ha : Z.active y) : h.Present c e y :=
  ⟨hj.1.between hk.1 hy,(Z.present_of_active
    ((R₀.full hj).1.between (R₀.full hk).1 hy) ha).2⟩

lemma route (hj : h.Present c e j) (ha : Z.active j) : Z.route T j (i j) :=
  ⟨R₀.reg,R₀.mem _ hj,(Z.scalar (R₀.inside hj) ha).1,(Z.scalar (R₀.inside hj) ha).2⟩

lemma other (hj : h.Present c e j) (ha : Z.active j) (hb : Z.meets j d)
    (hx : x ∈ T) (hp : 0 < (Z.mode d).b (w.ratio w.y) x) : Z.route T j d :=
  ⟨R₀.reg,R₀.mem _ hj,(R₀.route hj ha).law,hb,fun _ hr => R₀.reg.active hx hp (R₀.mem _ hj _ hr)⟩

lemma off (hj : h.Present c e j) (hk : h.Present c e j')
    (hz : ¬∃ y ∈ Ioo j j', Z.active y) : ∀ y ∈ Ioo j j', (Z.piece y).τ = 0 :=
  fun y hy => Z.zero_of_inactive
    ((R₀.full hj).1.between (R₀.full hk).1 (Ioo_subset_Icc_self hy)) (fun hh => hz ⟨y,hy,hh⟩)

lemma jump (hj : h.Present c e j) (hk : h.Present c e j') (he : j < j')
    (ha : Z.active j) (hb : Z.active j') (hz : ¬∃ y ∈ Ioo j j', Z.active y) :
    Z.Jump j j' :=
  ⟨R₀.inside hj,R₀.inside hk,he,ha,hb,R₀.off hj hk hz⟩

end Band
end Blowup
end Node
end Hierarchy.Family

end STLC3
