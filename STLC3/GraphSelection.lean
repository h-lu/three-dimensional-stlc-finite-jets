/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FourCrossings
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

variable {r x y t d a σ : ℝ} {j} {l : Fin n}

open STLC3.Crossing Tame
variable {p q p' q' : State → ℝ}

variable {f} {g : ℝ → ℝ}

lemma window_model (f : Family B D F i X univ K) (j : Fin n) : ∃ P, Rel P ∧ ∀ᶠ z in 𝓝 (0:ℝ × ℝ), f.window j z ↔ P z := by
  obtain ⟨d,hd,he⟩ := analytic_germ (component f.dur_analytic j)
  have h := ((Func.const 0).lt (Func.fst (E := ℝ) (F := ℝ))).and
    (((Func.const 0).le Func.snd).and (Func.snd.le (hd.comp Func.fst)))
  refine ⟨_,h,?_⟩
  filter_upwards [continuousAt_fst.eventually he] with z hz
  change f.dur z.1 j = d z.1 at hz
  simp [window,hz]

lemma check_rel {P R : ℝ × ℝ → Prop} (hr : Rel R)
    (he : ∀ᶠ z in 𝓝 (0:ℝ × ℝ), P z ↔ R z)
    (h : ∀ a : f.Pick j, ∀ᶠ t in 𝓝[>] (0:ℝ), P (a.path t)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 (f.dur s j), P (s,r) := by
  apply shrink f j
  obtain ⟨W,hw,hw'⟩ := window_model (f := f) (j := j)
  by_contra! hn
  have hh : ∃ᶠ z in 𝓝 (0:ℝ × ℝ), W z ∧ ¬R z :=
    (hn.and_eventually (he.and hw')).mono fun _ hz =>
      ⟨hz.2.2.mp hz.1.1,mt hz.2.1.mpr hz.1.2⟩
  obtain ⟨u,hu,hz,ht⟩ := (hw.and hr.neg).arc hh
  have hl := hu.continuousAt.tendsto
  rw [hz] at hl
  have h' := ht.and ((hl.eventually (he.and hw')).filter_mono nhdsWithin_le_nhds)
  let a : f.Pick j := ⟨u,hu,hz,h'.mono fun _ hh => hh.2.2.mpr hh.1.1⟩
  obtain ⟨t,hh,hp⟩ := (h'.and (h a)).exists
  exact hh.1.2 (hh.2.1.mp hp)

def velocityOf (X : System m) (l : Label m) (p : State → ℝ) (x : State) :=
  fderiv ℝ p x (X.vertex l x)

lemma velocity_an (hp : AnalyticAt ℝ p 0) (X : System m) (l : Label m) :
    AnalyticAt ℝ (velocityOf X l p) 0 :=
  analytic_eval hp.fderiv (X.velocity_analytic (corner l))

def OnGraph (p q : State → ℝ) (g : ℝ → ℝ) (x : State) :=
  0 < p x ∧ q x = g (p x)

def Crosses (X : System m) (l : Label m) (p q : State → ℝ) (g : ℝ → ℝ)
    (σ : ℝ) (x : State) :=
  OnGraph p q g x →
    0 < σ * (velocityOf X l q x - deriv g (p x) * velocityOf X l p x)

lemma graph_model (hp : Level F p) (hq : Level F q) (hg : Func g)
    (σ : ℝ) (f : Family B D F i X univ K) (j : Fin n) :
    ∃ R, Rel R ∧ ∀ᶠ z in 𝓝 (0:ℝ × ℝ),
      Crosses X (i j) p q g σ (f.strip j z) ↔ R z := by
  have hs := f.strip_analytic j
  have hz := f.strip_zero j
  obtain ⟨a,ha,h₁⟩ := analytic_germ (hp.analytic.comp_of_eq hs hz)
  obtain ⟨d,hd,h₂⟩ := analytic_germ (hq.analytic.comp_of_eq hs hz)
  obtain ⟨u,hu,h₃⟩ := analytic_germ ((velocity_an hp.analytic X (i j)).comp_of_eq hs hz)
  obtain ⟨v,hv,h₄⟩ := analytic_germ ((velocity_an hq.analytic X (i j)).comp_of_eq hs hz)
  have hder : Func (deriv g) :=
    (hg.comp (Func.snd (E := ℝ))).deriv (Func.const 0) Func.id
  have hr := (((Func.const 0).lt ha).and (hd.eq (hg.comp ha))).imp
    ((Func.const 0).lt ((Func.const σ).mul (hv.sub ((hder.comp ha).mul hu))))
  refine ⟨_,hr,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄] with z h₁ h₂ h₃ h₄
  simp only [Crosses,OnGraph,← h₁,← h₂,← h₃,← h₄,Function.comp_apply]

end Hierarchy.Family
end STLC3
