/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FamilyComparison

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {E : Type*} {X : System m} {L : State →L[ℝ] ℝ} {R : ℝ}

/-- Each letter is played for its indicated time, then followed by a
jump. Either time or jump can vanish independently. -/
abbrev JumpWord (m : ℕ) (E : Type*) := List (Label m × (E → ℝ) × (E → State))

namespace JumpWord

def finish (w : JumpWord m E) (X : System m) (x : E) (a : State) :=
  w.foldl (fun q j => X.evolve (corner_cube j.1) (j.2.1 x) q + j.2.2 x) a

def time (w : JumpWord m E) (x : E) := (w.map (fun j => j.2.1 x)).sum
def mass (w : JumpWord m E) (L : State →L[ℝ] ℝ) (x : E) :=
  (w.map (fun j => L (j.2.2 x))).sum

def Allowed (w : JumpWord m E) (L : State →L[ℝ] ℝ) (R : ℝ) (x : E) :=
  ∀ j ∈ w, 0 ≤ j.2.1 x ∧ 0 ≤ L (j.2.2 x) ∧ ‖j.2.2 x‖ ≤ R*L (j.2.2 x)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {w : JumpWord m E}

def Based (w : JumpWord m E) :=
  ∀ j ∈ w, (AnalyticAt ℝ j.2.1 0 ∧ j.2.1 0 = 0) ∧ AnalyticAt ℝ j.2.2 0 ∧ j.2.2 0 = 0

theorem family {a : E → State} (hw : w.Based) (ha : AnalyticAt ℝ a 0) (ha₀ : a 0 = 0) :
    AnalyticAt ℝ (fun x => w.finish X x (a x)) 0 ∧ w.finish X 0 (a 0) = 0 ∧
    X.RouteFamily L R (w.Allowed L R) a (fun x => w.finish X x (a x)) w.time (w.mass L) := by
  induction w generalizing a with
  | nil =>
    refine ⟨ha,ha₀,?_⟩
    have he : Allowed ([] : JumpWord m E) L R = fun _ => True := by
      funext x
      simp [Allowed]
    rw [he]
    exact System.RouteFamily.trivial a
  | cons j w ih =>
    obtain ⟨⟨ht,ht₀⟩,hv,hv₀⟩ := hw j List.mem_cons_self
    have hw' : Based w := fun i hi => hw i (List.mem_cons_of_mem _ hi)
    let u : Word m E := [(j.1,j.2.1)]
    have hu : u.Based 0 := by simp [u,Word.Based,ht,ht₀]
    let b := fun x => X.run u x (a x)
    let c := fun x => b x + j.2.2 x
    have hb : AnalyticAt ℝ b 0 := X.run_comp_analytic (b := id) hu analyticAt_id ha ha₀
    have hc : AnalyticAt ℝ c 0 := hb.fun_add hv
    have hc₀ : c 0 = 0 := by
      unfold c b
      rw [hv₀,add_zero,ha₀,X.run_zero hu]
    obtain ⟨h₁,h₂,h₃⟩ := ih hw' hc hc₀
    refine ⟨h₁,h₂,?_⟩
    have h₄ := System.RouteFamily.word (X := X) (L := L) (R := R) hu ha ha₀
    have h₅ := System.RouteFamily.add_jump (X := X) (L := L) (R := R) (a := b) hv hv₀
    have hj := (h₄.join h₅).join h₃
    have he : (fun x => (u.Positive x ∧ 0 ≤ L (j.2.2 x) ∧ ‖j.2.2 x‖ ≤ R*L (j.2.2 x)) ∧
        Allowed w L R x) = Allowed (j::w) L R := by
      funext x
      simp [u,Word.Positive,Allowed]
    rw [he] at hj
    simp only [u,Word.time_cons,Word.time_nil,add_zero,zero_add] at hj
    exact hj

end JumpWord
end STLC3
