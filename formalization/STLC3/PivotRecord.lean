/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MatchedWindow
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

variable {e : FastLabel F X}

open Monom
namespace Spot
variable {f : Space → ℝ} {u₀ : ℝ × ℝ → ℝ}

structure Mapped (S D : Spot) (P : Pattern C) (e : FastLabel F X)
    (Q : Pattern (C.pivot e)) : Prop extends S.Matched P e Q where
  basic : D.Basic
  radial : D.x ∼ₐ (S.slide C e).x
  transverse : D.y ∼ₐ (S.slide C e).y
  height_diff : D.z - (S.slide C e).z ≲ₐ S.z

namespace Mapped
variable {Q : Pattern (C.pivot e)} (h : S.Mapped D P e Q)
include h

lemma size_x : D.x ≍ₐ S.x := h.radial.size.trans h.x_size
lemma y_eq : D.y ∼ₐ S.y := h.transverse.trans h.y

lemma low (hl : S.Low M) : D.Low M := by
  obtain ⟨w,hw,hh⟩ := hl
  refine ⟨w,hw,?_⟩
  have ht : S.y ≲ₐ |D.y|+|w| := h.y_eq.lower.trans (left_abs _ _)
  exact add_diff (h.height_diff.trans (hh.trans (abs_sum ht (right_abs _ _))))
    (h.z_bound.trans ht)

lemma report : D.Report Q := by
  refine ⟨h.basic,?_,?_,?_⟩
  · exact h.next.lead.imp (fun he => he.congr h.radial.size.symm h.transverse.size.symm) id
  · intro d hd
    obtain ⟨u,hu⟩ := h.next.entry d hd
    exact ⟨u,hu.congr h.radial.size.symm h.transverse.size.symm⟩
  rintro ⟨i,τ⟩ hi
  exact h.shifted_role (h.roles ▸ hi) h.size_x h.y_eq.size

lemma common : P.G S ≍ₐ Q.G D :=
  h.profile.trans (Q.compare h.radial h.transverse).size.symm

lemma duration {d : Label m × Bool} (hd : d ∈ P.roles) :
    (C.pivot e).unit d D ∼ₐ C.unit d S := h.same_time hd h.radial h.transverse

lemma leading {d : Label m × Bool} (hd : d ∈ P.roles) :
    scalar tiny (Q.main d)*Q.G D - scalar tiny (P.main d)*P.G S ≪ₐ P.G S :=
  h.changed_main hd h.radial h.transverse

end Mapped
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

namespace Record
variable {d₀ : FastLabel F X} {P : FastSector.Pattern C}
    {P' : FastSector.Pattern (C.pivot d₀)}

lemma changed (C : Lens V) (e : FastLabel F X) (f : Family B D F i X univ K)
    (j : Fin n) (ρ : ℝ) :
    ∀ᶠ s in tiny, (f.spot (C.pivot e) j ρ).q s = C.change e ((f.spot C j ρ).q s) := by
  filter_upwards [(limit f j ρ).eventually C.return_state] with s hs
  rw [point,point,Lens.change,Function.comp_apply,hs]

lemma mapped (he : (f.spot C j ρ).Matched P d₀ P')
    (hz : (f.spot C j ρ).x*(f.spot C j ρ).z ≪ₐ (f.spot C j ρ).y) :
    (f.spot C j ρ).Mapped (f.spot (C.pivot d₀) j ρ) P d₀ P' := by
  let S := f.spot C j ρ
  let D := f.spot (C.pivot d₀) j ρ
  let C' := C.pivot d₀
  have ht := changed C d₀ f j ρ
  have hx : D.x = S.eval (C.cx d₀) :=
    along_eq.mpr (ht.mono fun _ hh => congrArg Prod.fst hh)
  have hy : D.y = S.eval (C.cy d₀) :=
    along_eq.mpr (ht.mono fun _ hh => congrArg (fun q : Space => q.2.1) hh)
  have hu : D.z = S.eval (C.cz d₀) :=
    along_eq.mpr (ht.mono fun _ hh => congrArg (fun q : Space => q.2.2) hh)
  have hb := he.toBasic.image C d₀ (he.valid.radial _ he.member) (he.real_y hz)
  refine ⟨he,⟨(Sheet.loc_an (state f C' j ρ) F).comp
    (f := fun s => (s,ρ)) (analyticAt_id.prod analyticAt_const),?_,
    (Sheet.mom_an (dual f C' j ρ) F).comp
      (f := fun s => (s,ρ)) (analyticAt_id.prod analyticAt_const),
    vertical f C' j ρ,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [point,f.segment_zero,Lens.read_zero]
  · rw [hx]; exact hb.xp
  · rw [hy]; exact hb.yp
  · rw [hx,hy]; exact hb.narrow
  · rw [hx,hu]; exact hb.height
  · rw [hx]
    exact (he.toBasic.pivot_x C d₀ (he.valid.radial _ he.member)).trans he.x.symm
  · rw [hy]
    exact (he.real_y hz).trans he.y.symm
  rw [hu]
  exact he.toBasic.trace_error (C.cz_an d₀)

end Record
end Hierarchy.Family

end STLC3
