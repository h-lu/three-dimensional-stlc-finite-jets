/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleSwing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation Tame.OnStrip Transport
variable {f g : Domain → ℝ} {p q : ℝ → Value tiny} {M N : Value tiny} {u v : ℝ}


structure ArcRate (f : Domain → ℝ) (p : ℝ → Value tiny) : Prop where
  an : ∀ u ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (0,u)
  rate : ∀ u ∈ Icc (0:ℝ) 1, arc (fractionDr f) u = p u

namespace ArcRate
variable (h : ArcRate f p)
include h

lemma highest : ∃ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, arc f v ≲ₐ arc f u := by
  have hm : Matched (fun _ : Fin 1 => f) := ⟨fun _ => h.an,by intros; omega⟩
  obtain ⟨_,u,hu,hh⟩ := hm.highest_at 0
  exact ⟨u,hu,fun v hv => by
    simpa only [mag_real,Dominated.abs_left,Dominated.abs_right] using! hh 0 v hv⟩

lemma solid_diff (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hne : arc f u - arc f v ≠ 0) : Solid (arc f u - arc f v) := by
  rw [arc,arc,← along_sub] at hne ⊢
  exact real_solid ((strip_slice (h.an u hu)).fun_sub (strip_slice (h.an v hv))) hne

lemma small (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ≪ₐ M)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    arc f u - arc f v ≪ₐ M := by
  by_contra hn
  have he : arc f u - arc f v ≠ 0 := by intro hh; rw [hh] at hn; exact hn (no_cost _)
  have hb : M ≲ₐ arc f u - arc f v := Classical.byContradiction fun ha => hn (smaller ha)
  have ht (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) :
      arc f w - arc f 0 ≪ₐ arc f u - arc f v := by
    rw [arc,arc,← along_sub,← Faint.abs_left,← mag_real]
    apply strip_travel h.an (h.solid_diff hu hv he) _ (fixed_inside hw)
    intro z hz
    rw [mag_real,Faint.abs_left]
    change arc (fractionDr f) z ≪ₐ _
    rw [h.rate _ hz]
    exact (hd z hz).trans hb
  exact unit_of_ne he ((ht u hu).step (ht v hv).reverse)

lemma bound (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ≲ₐ M)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    arc f u - arc f v ≲ₐ M := by
  by_contra hn
  exact (h.small (fun _ hw => (hd _ hw).faint (smaller hn)) hu hv).not_ge
    (by intro he; rw [he] at hn; exact hn (no_size _)) (same _)

end ArcRate
end Taylor

end STLC3
