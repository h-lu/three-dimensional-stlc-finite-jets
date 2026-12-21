/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinRates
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

variable {M₁ M₂ : Space → ℝ} {Y₂ : ℝ × ℝ}
namespace Scale

/-- Transverse coordinates of order x^k times a small parameter. -/
def pack (k : ℕ) (w : Space) : Space := (w.1,w.1^k • w.2)
def line (x : ℝ) : Space := (x,0)

lemma packed (k : ℕ) : AnalyticAt ℝ (pack k) 0 :=
  (analytic_fst _).prod (((analytic_fst _).fun_pow k).fun_smul (analytic_snd _))

@[simp] lemma pack_zero (k : ℕ) : pack k 0 = 0 := Prod.ext rfl (smul_zero _)

lemma pack_near (k : ℕ) : Tendsto (pack k) (𝓝 0) (𝓝 0) :=
  by simpa using (packed k).continuousAt.tendsto

lemma line_near : Tendsto line (𝓝 0) (𝓝 0) :=
  tendsto_id.prodMk_nhds tendsto_const_nhds

lemma transverse (k : ℕ) (ha : AnalyticAt ℝ M₁ 0) :
    ∃ U : Space → ℝ, AnalyticAt ℝ U 0 ∧ U 0 = 0 ∧
      (∀ᶠ p in 𝓝 (0:Space), M₁ (pack k p) = M₁ (line p.1) + p.1^k * U p) ∧
      (0 < k → fderiv ℝ M₁ 0 = 0 → ∀ y, U (0,y) = 0) := by
  obtain ⟨D,hD,hD₀,he⟩ := Average.factor ha
  let P := fun p : Space => (pack k p,line p.1)
  let U := fun p : Space => D (P p) (0,p.2)
  have hp : AnalyticAt ℝ P 0 := (packed k).prod ((analytic_fst _).prod analyticAt_const)
  have hp₀ : P 0 = 0 := Prod.ext (pack_zero k) rfl
  have ht := hp.continuousAt.tendsto
  rw [hp₀] at ht
  refine ⟨U,analytic_eval (hD.comp_of_eq hp hp₀) (analyticAt_const.prod (analytic_snd _)),
    map_zero _,?_,?_⟩
  · filter_upwards [ht.eventually he] with p hh
    have h : pack k p - line p.1 = p.1^k • ((0,p.2):Space) := by
      simp [pack,line]
    change M₁ (pack k p) - M₁ (line p.1) = D (P p) (pack k p - line p.1) at hh
    rw [h,map_smul,smul_eq_mul] at hh
    exact sub_eq_iff_eq_add'.mp hh
  intro hk h₀ y
  have he : P (0,y) = 0 := by
    simp [P,pack,zero_pow hk.ne',line,Prod.zero_eq_mk]
  simp [U,he,hD₀,h₀]

lemma order (ha : AnalyticAt ℝ M₁ 0) (hl : Leading k (M₁ ∘ line) c) :
    ∃ U : Space → ℝ, AnalyticAt ℝ U 0 ∧ U 0 = c ∧
      ∀ᶠ p in 𝓝 (0:Space), M₁ (pack k p) = p.1^k * U p := by
  obtain ⟨A,hA,hA₀,he,_⟩ := transverse k ha
  obtain ⟨g,hg,hg₀,hh⟩ := hl
  refine ⟨fun p => g p.1 + A p,(hg.comp (f := Prod.fst) (analytic_fst _)).fun_add hA,
    by dsimp only; rw [hA₀,add_zero]; exact hg₀,?_⟩
  filter_upwards [he,(continuousAt_fst (p := (0:Space))).eventually hh] with p ht hv
  rw [ht,show M₁ (line p.1) = p.1^k * g p.1 from hv,mul_add]

lemma order_succ (ha : AnalyticAt ℝ M₁ 0) (hz : fderiv ℝ M₁ 0 = 0) (hk : 0 < k)
    (hl : Leading (k+1) (M₁ ∘ line) c) :
    ∃ U : Space → ℝ, AnalyticAt ℝ U 0 ∧ U 0 = c ∧
      ∀ᶠ p in 𝓝 (0:Space), M₁ (pack k p) = p.1^(k+1) * U p := by
  obtain ⟨A,hA,_,he,hf⟩ := transverse k ha
  obtain ⟨B,hB,hB₀,hB'⟩ := Division.first hA (Eventually.of_forall (hf hk hz))
  have hBz : B 0 = 0 := by
    rw [hB₀]
    have hh : (fun x => A (x,0)) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
      filter_upwards [line_near.eventually he] with x hx
      by_cases ho : x = 0
      · exact ho.symm ▸ hf hk hz 0
      have h : pack k (line x) = line x := Prod.ext rfl (smul_zero _)
      rw [h] at hx
      exact (mul_eq_zero.mp (add_eq_left.mp hx.symm)).resolve_left (pow_ne_zero _ ho)
    rw [hh.deriv_eq,deriv_const]
  obtain ⟨g,hg,hg₀,hh⟩ := hl
  refine ⟨fun p => g p.1 + B p,(hg.comp (f := Prod.fst) (analytic_fst _)).fun_add hB,
    by dsimp only; rw [hBz,add_zero]; exact hg₀,?_⟩
  filter_upwards [he,hB',(continuousAt_fst (p := (0:Space))).eventually hh] with p ht hu hv
  rw [ht,show M₁ (line p.1) = p.1^(k+1) * g p.1 from hv,hu,smul_eq_mul,mul_add,
    ← mul_assoc,← pow_succ]

end Scale
end Twin
end MonotoneChart
end STLC3
