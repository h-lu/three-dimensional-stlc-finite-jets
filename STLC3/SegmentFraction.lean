/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SegmentChain
public import STLC3.SlotRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain.Place
open Scale Tame.Preparation Tame.OnStrip Transport Transport.Slot
variable {κ : Type} {n : ℕ} {i j : Fin n} {l : Fin n → κ}
    {x y z : Place n (Value tiny)} {u v : ℝ → ℝ} {f : Fin n → Domain → ℝ}

def frac (x : Place n (Value tiny)) := Scale.repr x.pos
def ofArc (i : Fin n) (u : ℝ → ℝ) (hu : Inside u) : Place n (Value tiny) :=
  toLex (i,⟨along tiny u,inside_iff.mp hu⟩)

def get (f : Fin n → Domain → ℝ) (x : Place n (Value tiny)) :=
  observe x.frac (f x.slot)

@[simp] lemma ofArc_slot (i : Fin n) (u : ℝ → ℝ) (hu : Inside u) :
    (ofArc i u hu).slot = i := rfl
@[simp] lemma ofArc_pos (i : Fin n) (u : ℝ → ℝ) (hu : Inside u) :
    (ofArc i u hu).pos = along tiny u := rfl
@[simp] lemma along_frac (x : Place n (Value tiny)) : along tiny x.frac = x.pos :=
  along_repr _

lemma inside (x : Place n (Value tiny)) : Inside x.frac :=
  inside_iff.mpr (by rw [along_frac]; exact x.mem)

lemma read (f : Fin n → Domain → ℝ) (hx : x.slot = i) (he : x.pos = along tiny u) :
    get f x = observe u (f i) := by
  rw [get,hx]
  exact along_eq.mpr ((along_eq.mp (x.along_frac.trans he)).mono fun s hs =>
    congrArg (fun v => f i (s,v)) hs)

lemma range (h : x ≤ y) (e : x.slot = y.slot) : Slot.Range x.frac y.frac :=
  ⟨x.inside,y.inside,by rw [along_frac,along_frac]; exact pos_le h e⟩

lemma contains (he : x.slot = y.slot) (hu : Between x.frac y.frac u) (hm : Inside u) :
    ofArc x.slot u hm ∈ Icc x y := by
  unfold Between at hu
  rw [along_frac,along_frac] at hu
  exact ⟨le_iff.mpr (.inr ⟨rfl,hu.1⟩),le_iff.mpr (.inr ⟨he,hu.2⟩)⟩

lemma between (he : x.slot = y.slot) (hz : z ∈ Icc x y) :
    Between x.frac y.frac z.frac := by
  have hi := same hz he
  rw [Between,along_frac,along_frac,along_frac]
  exact ⟨pos_le hz.1 hi.symm,pos_le hz.2 (hi.trans he)⟩

lemma max_get (hf : ∀ j, Smooth (f j)) : Peaks univ (fun x => |get f x|) := by
  apply peaks
  intro x y h he
  have p := range h he
  obtain ⟨u,hu,hm⟩ := p.peak (hf x.slot)
  refine ⟨_,contains he hu (p.inside hu),fun z hz => ?_⟩
  rw [read f (same hz he) z.along_frac.symm,read f (ofArc_slot ..) (ofArc_pos ..)]
  exact hm _ (between he hz)


lemma cover (T : Place n (Value tiny) → Value tiny)
    (step : ∀ x y, x ≤ y → x.slot = y.slot → ∀ t ∈ Icc (T x) (T y),
      ∃ z ∈ Icc x y, T z = t)
    (join : ∀ x y, Jump x y → T x = T y)
    (h : x ≤ y) : ∀ t ∈ Icc (T x) (T y), ∃ z ∈ Icc x y, T z = t := by
  refine pieces h (fun a b => ∀ t ∈ Icc (T a) (T b), ∃ z ∈ Icc a b, T z = t)
    (fun _ _ _ _ he hf => step _ _ he hf) ?_ ?_
  · intro a _ b _ he t ht
    exact ⟨a,left_mem_Icc.mpr he.lt.le,le_antisymm ht.1 (ht.2.trans_eq (join _ _ he).symm)⟩
  intro a b c hab hbc ha hb t ht
  rcases le_total t (T b) with hh|hh
  · obtain ⟨z,hz,he⟩ := ha t ⟨ht.1,hh⟩
    exact ⟨z,Icc_subset_Icc le_rfl hbc hz,he⟩
  obtain ⟨z,hz,he⟩ := hb t ⟨hh,ht.2⟩
  exact ⟨z,Icc_subset_Icc hab le_rfl hz,he⟩

end IntervalChain.Place
end STLC3
