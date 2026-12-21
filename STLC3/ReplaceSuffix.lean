/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceDurations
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


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

variable {M T : Value tiny} {θ : ℝ → ℝ} {d₀ : ℝ → State} {q : ℝ → Times n}


def landing (S : Spot) (θ : ℝ → ℝ) (s : ℝ) : Space := ((S.q s).1,(S.q s).2.1,θ s)

lemma vertical_exit (h : (f.spot C z 0).Basic) (hθ : along tiny θ ≪ₐ 1) :
    ∃ d : ℝ → State, Tendsto d tiny (𝓝 F.ez) ∧
      ∀ᶠ s in tiny, f.exitMap C z (s,landing (f.spot C z 0) θ s) - f.stop s =
        (θ s-((f.spot C z 0).q s).2.2) • d s := by
  obtain ⟨G,hG,h₀,he⟩ := f.exit_factor C z
  let S := f.spot C z 0
  let p := fun s : ℝ => ((s,landing S θ s),(s,S.q s))
  have hu : Tendsto (landing S θ) tiny (𝓝 0) :=
    h.tends.fst_nhds.prodMk_nhds (h.tends.snd_nhds.fst_nhds.prodMk_nhds
      (infinitesimal.mp hθ))
  have hp : Tendsto p tiny (𝓝 0) :=
    (tiny_limit.prodMk_nhds hu).prodMk_nhds (tiny_limit.prodMk_nhds h.tends)
  refine ⟨fun s => G (p s) (0,0,1),?_,?_⟩
  · have ht := (hG.continuousAt.clm_apply
      (continuousAt_const (y := ((0,0,1) : Space)))).tendsto.comp hp
    rw [h₀,lens_vertical,one_smul] at ht
    exact ht
  filter_upwards [hp.eventually he,f.exitMap_eq C z] with s hs hh
  have hv : landing S θ s - S.q s = (θ s-(S.q s).2.2) • ((0,0,1) : Space) := by
    ext <;> simp [landing]
  rw [← hh,hs rfl]
  change G (p s) (landing S θ s - S.q s) = _
  rw [hv,map_smul]

lemma penalty_error (b : ℝ≥0) (hd : Tendsto d₀ tiny (𝓝 F.ez))
    (ht : along tiny θ ≲ₐ M) :
    along tiny (fun s => F.Z (θ s • d₀ s) + b*‖F.P (θ s • d₀ s)‖) - along tiny θ ≪ₐ M := by
  have hz := scalar_limit ((F.Z.continuous.tendsto _).comp hd)
  rw [F.zz] at hz
  have hp := ((F.P.continuous.tendsto _).comp hd).norm
  rw [show F.P F.ez = 0 from F.P_point _ _,norm_zero] at hp
  have he := ht.mul_small hz
  have hu := Faint.unit_mul (scalar_size tiny (b:ℝ))
    ((Dominated.abs_left.mpr ht).mul_small (infinitesimal.mpr hp))
  simp only [map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,along_add,along_mul,along_abs]
  rw [add_sub_right_comm]
  rw [mul_sub,show scalar tiny 1 = 1 from rfl,mul_one] at he
  exact he.add hu

end Hierarchy.Family

end STLC3
