/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CommonForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α β : Type} {u : Ultrafilter α} {v : Ultrafilter β}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : (α × β) × V → ℝ} {p : (α × β) × V → E}
    {q : (α × β) × V → H} {d e : α → ℝ}
    {a b c : α × β → ℝ} {M : α → ℝ} {C : ℝ}

variable {r : (α × β) × ℝ → ℝ} {R : (α × β) × ℝ → ℝ}
    {G : (α × β) × (ℝ × ℝ) → ℝ}

def SmallArg (u : Ultrafilter α) (v : Ultrafilter β) (f : (α × β) × V → ℝ) :=
  (∀ᶠ i in u, Tendsto (fibre f i) (box v V) (𝓝 0)) ∧
  ∀ᶠ a in tower u v, f (a,0) = 0

lemma SmallArg.of_pack (h : ∀ᶠ i in u, Pack v (fibre f i))
    (h₀ : ∀ᶠ a in tower u v, f (a,0) = 0) : SmallArg u v f := by
  refine ⟨?_,h₀⟩
  filter_upwards [h,tower_iff.mp h₀] with i hi he
  exact pack_limit hi (tendsto_const_nhds.congr' (EventuallyEq.symm he))

omit [NormedSpace ℝ V] in
lemma SmallArg.scaled (h : SmallArg u v f) (a : α → ℝ) :
    SmallArg u v (fun z => a z.1.1*f z) := by
  refine ⟨?_,h.2.mono fun _ he => by simp [he]⟩
  filter_upwards [h.1] with i hi
  exact (show Tendsto (fun z => a i*fibre f i z) (box v V) (𝓝 0) by
    simpa using hi.const_mul (a i))

lemma SmallArg.uniform (h : SmallArg u v f) (hd : ∀ i, 0 < d i) :
    ∃ e : α → ℝ, (∀ i, 0 < e i) ∧ (∀ i, e i ≤ d i) ∧
      ∀ᶠ z in box (tower u v) V, |zoom e f z| ≤ 1 := by
  have hb : OnCurves u v (fun z => |f z| ≤ 1) := by
    filter_upwards [h.1] with i hi
    exact (hi.abs.eventually_lt_const (by simp : |(0:ℝ)| < 1)).mono fun _ he => he.le
  exact narrow hb hd

lemma CommonForm.argument [FiniteDimensional ℝ V] (h : CommonForm u v f)
    (hs : SmallArg u v f) (d : α → ℝ) :
    ∃ e : α → ℝ, (∀ i, 0 < e i) ∧ ∀ b : α → ℝ, (∀ i, 0 < b i) → (∀ i, b i ≤ e i) →
      Pack (tower u v) (fun z => (d z.1.1)⁻¹ * zoom b f z) ∧
      Tendsto (fun z => (d z.1.1)⁻¹ * zoom b f z) (box (tower u v) V) (𝓝 0) := by
  let g := fun z : (α × β) × V => (d z.1.1)⁻¹*f z
  have hg : CommonForm u v g :=
    (CommonForm.scalar u v V (fun a => (d a.1)⁻¹)).mul h
  have hs' := hs.scaled (fun i => (d i)⁻¹)
  obtain ⟨s,hs,hg⟩ := hg
  obtain ⟨e,he,hle,hb⟩ := hs'.uniform hs
  have hh : Pack (tower u v) (zoom e g) := (hg.shrink he hle).normalize hb
  refine ⟨e,he,?_⟩
  intro b hb hbe
  obtain ⟨h₁,h₂⟩ := shrink_arg V u v hb hbe
  have hp : Pack (tower u v) (zoom b g) := by
    apply (pack_comp hh h₁ h₂).congr
    exact Eventually.of_forall fun z => by
      simp only [zoom,smul_smul,mul_div_cancel₀ _ (he _).ne']
  refine ⟨hp,pack_limit hp (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [hs'.2] with a ha
  simpa only [zoom,smul_zero,g] using ha.symm

lemma CommonForm.comp [FiniteDimensional ℝ V] (h : CommonForm u v r)
    (hf : CommonForm u v f) (hs : SmallArg u v f) :
    CommonForm u v (fun z => r (z.1,f z)) := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨e,he,he'⟩ := hf.argument hs d
  obtain ⟨h₁,h₂⟩ := he' e he (fun _ => le_rfl)
  refine ⟨e,he,(h.comp h₁ h₂).congr ?_⟩
  exact Eventually.of_forall fun z => by
    simp only [zoom,smul_eq_mul,mul_inv_cancel_left₀ (hd _).ne']

lemma CommonForm.comp_pair [FiniteDimensional ℝ V] (h : CommonForm u v G)
    (hf : CommonForm u v f) (hg : CommonForm u v g)
    (hs : SmallArg u v f) (ht : SmallArg u v g) :
    CommonForm u v (fun z => G (z.1,f z,g z)) := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨e,he,he'⟩ := hf.argument hs d
  obtain ⟨a,ha,ha'⟩ := hg.argument ht d
  let b := fun i => min (e i) (a i)
  have hb (i) : 0 < b i := lt_min (he _) (ha _)
  obtain ⟨h₁,h₂⟩ := he' b hb (fun _ => min_le_left _ _)
  obtain ⟨h₃,h₄⟩ := ha' b hb (fun _ => min_le_right _ _)
  refine ⟨b,hb,(h.comp (h₁.prod h₃) (h₂.prodMk_nhds h₄)).congr ?_⟩
  exact Eventually.of_forall fun z => by
    simp only [zoom,Prod.smul_mk,smul_eq_mul,mul_inv_cancel_left₀ (hd _).ne']

end Tame.Preparation
end STLC3
