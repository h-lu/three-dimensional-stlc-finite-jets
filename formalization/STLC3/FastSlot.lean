/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {f j}
open Tame.Preparation Scale
variable {g r : ℝ × ℝ → ℝ} {t : ℝ → ℝ}

open MonotoneChart FastSector
variable {U₀ : Direction F X} {d : FastLabel F X} (G : FastSector.Box U₀ d)

variable {u : ℝ → ℝ}


def OnSlot (f : Family B D F i X univ K) (j : Fin n) (t : ℝ → ℝ) :=
  ∀ᶠ s in tiny, t s ∈ Icc 0 (f.dur s j)

def sampleAt (f : Family B D F i X univ K) (j : Fin n) (t : ℝ → ℝ) (s : ℝ) :=
  f.strip j (s,t s)

def detAt (f : Family B D F i X univ K) (j : Fin n) (t : ℝ → ℝ) :=
  Scale.along tiny fun s => f.scan j (s,t s)

lemma OnSlot.duration (f : Family B D F i X univ K) (j : Fin n) :
    f.OnSlot j (fun s => f.dur s j) :=
  (f.dur_nonneg.filter_mono tiny_le).mono fun _ h => right_mem_Icc.mpr (h j)

lemma OnSlot.zero (f : Family B D F i X univ K) (j : Fin n) :
    f.OnSlot j 0 :=
  (f.dur_nonneg.filter_mono tiny_le).mono fun _ h => left_mem_Icc.mpr (h j)

lemma OnSlot.limit (ht : f.OnSlot j t) :
    Tendsto (fun s => (s,t s)) (tiny : Filter ℝ) (𝓝 0) := by
  have he := (component f.dur_analytic j).continuousAt.tendsto
  rw [f.dur_zero,Pi.zero_apply] at he
  exact tiny_limit.prodMk_nhds (squeeze_zero' (ht.mono fun _ h => h.1)
    (ht.mono fun _ h => h.2) (he.comp tiny_limit))

lemma OnSlot.state (ht : f.OnSlot j t) :
    Tendsto (f.sampleAt j t) (tiny : Filter ℝ) (𝓝 0) := by
  have he := (f.strip_analytic j).continuousAt.tendsto
  rw [f.strip_zero] at he
  exact he.comp ht.limit

lemma OnSlot.preserve (ht : f.OnSlot j t) {p : State → ℝ} (hp : Integral X (i j) p) :
    (p ∘ f.sampleAt j t) =ᶠ[tiny] (p ∘ f.entry j) := by
  have he := (f.entry_analytic j).continuousAt.tendsto
  rw [f.entry_zero] at he
  have hu : Tendsto (fun s => (s,t s)) (tiny : Filter ℝ) (𝓝 ((0:ℝ),(0:ℝ))) := ht.limit
  have ha : Tendsto (fun s => (t s,f.entry j s)) (tiny : Filter ℝ) (𝓝 0) :=
    hu.snd_nhds.prodMk_nhds (he.comp tiny_limit)
  filter_upwards [ha.eventually hp,ht.limit.eventually (f.strip_evolve j)] with s hs hh
  rw [Function.comp_apply,sampleAt,hh]
  exact hs

lemma OnSlot.eq (ht : f.OnSlot j t) (hu : f.OnSlot j u)
    {p : State → ℝ} (hp : Integral X (i j) p) :
    Scale.along tiny (p ∘ f.sampleAt j t) = Scale.along tiny (p ∘ f.sampleAt j u) :=
  Scale.along_eq.mpr ((ht.preserve hp).trans (hu.preserve hp).symm)

namespace Scene
variable (A : f.Scene b α μ R k)
include A

lemma fast_slot (hj : f.Live j) (hd : i j = d.val) (ht : f.OnSlot j t) :
    Scale.along tiny (G.D.Y.A ∘ f.sampleAt j t) ≲ₐ f.detAt j t ∧
    f.detAt j t ≲ₐ Scale.along tiny (G.D.Y.A ∘ f.sampleAt j t) := by
  have hg := G.D.Y.axis.comp_of_eq (f.strip_analytic j) (f.strip_zero j)
  exact ⟨magnitude_time hg (f.scan_analytic j) (fun a => (A.fast_pick G hj hd a).1) ht,
    magnitude_time (f.scan_analytic j) hg (fun a => (A.fast_pick G hj hd a).2) ht⟩

lemma payment (hj : f.Live j) (ht : f.OnSlot j t) :
    mag tiny (F.P ∘ f.sampleAt j t) * Scale.along tiny (fun s => f.toll s j) ≲ₐ
      f.detAt j t := by
  obtain ⟨C,_,hc⟩ := A.strong_slot hj
  rw [mag,← along_mul]
  refine Transport.Slot.limited (C := C) ?_
  filter_upwards [hc.filter_mono tiny_le,ht] with s hs he
  rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact hs _ he

end Scene
end Hierarchy.Family
end STLC3
