/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}

namespace Twin

variable {c e : ℝ}

open Scale

def state (D : Channel F X i) (k : ℕ) := D.I ∘ pack k

lemma state_analytic (D : Channel F X i) (k : ℕ) : AnalyticAt ℝ (state D k) 0 :=
  D.inv.regular.comp_of_eq (packed k) (pack_zero k)

@[simp] lemma state_zero (D : Channel F X i) (k : ℕ) : state D k 0 = 0 := by
  simp [state,D.inv.zero]

lemma state_near (D : Channel F X i) (k : ℕ) : Tendsto (state D k) (𝓝 0) (𝓝 0) :=
  D.inv.tends.comp (pack_near k)

lemma state_tame (D : Channel F X i) (k : ℕ) : Func (state D k) :=
  D.inv.tame.comp (Func.fst.prod ((Func.fst.pow k).smul Func.snd))

lemma state_coords (D : Channel F X i) (k : ℕ) :
    ∀ᶠ w in 𝓝 (0:Space), D.Y.T (state D k w) = w.1 ∧
      D.Y.A (state D k w) = w.1^k*w.2.1 ∧ D.Y.Z (state D k w) = w.1^k*w.2.2 :=
  ((pack_near k).eventually D.inv.sections).mono fun _ h => h.coords

/-- A single regularization of R = t+a, independent of scaled
position and height. -/
structure Branch (D : Channel F X i) (V : Channel F X j) (k : ℕ) where
  g : Space → ℝ
  ψ : Space → Space
  change : UnitChange k g ψ
  tame : Func ψ
  root : ∀ᶠ p in 𝓝 (0:Space), total D V (state D k p) = (p.1*g p)^(k+1)

lemma Contact.branch (H : Contact D V k c e) : Nonempty (Branch D V k) := by
  have ha := (total_analytic D V).comp_of_eq D.inv.regular D.inv.zero
  have hz : fderiv ℝ (total D V ∘ D.I) 0 = 0 := by
    have hd : HasFDerivAt (total D V) (0:Axis) (D.I 0) := by
      rw [D.inv.zero,← H.twin.total_slow]
      exact (total_analytic D V).differentiableAt.hasFDerivAt
    exact (hd.comp _ D.inv.differential).fderiv
  obtain ⟨U,hU,hU₀,he⟩ := order_succ ha hz H.pos H.sum
  obtain ⟨R,hR,hp,hr⟩ := root_germ (Nat.succ_pos k) (hU₀.symm ▸ H.rise : 0 < U 0)
  let g := R ∘ U
  have hg : AnalyticAt ℝ g 0 := hR.comp hU
  obtain ⟨ψ,hψ⟩ := exists_change k hg hp
  obtain ⟨φ,hφ,hf⟩ := analytic_germ hψ.regular
  have hc : UnitChange k g φ := by
    refine ⟨hg,hp,hψ.regular.congr hf,hf.self_of_nhds.symm.trans hψ.zero,?_,?_⟩
    · filter_upwards [hψ.right,hf] with w hh he
      rwa [← he]
    filter_upwards [hψ.left,(change_near k hg hp).eventually hf] with w hh he
    rwa [← he]
  refine ⟨⟨g,φ,hc,hφ,?_⟩⟩
  filter_upwards [he,hU.continuousAt.tendsto.eventually hr] with w hw hh
  exact hw.trans (by rw [mul_pow,show g w^(k+1) = U w from hh])

end Twin
end MonotoneChart
end STLC3
