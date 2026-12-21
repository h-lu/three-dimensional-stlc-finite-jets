/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CurveWidth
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

lemma pack_smul {γ : Type} {w : Ultrafilter γ}
    {A : γ × V → ℝ} {B : γ × V → E} (ha : Pack w A) (hb : Pack w B) :
    Pack w (fun z => A z • B z) :=
  ha.pair_bind (b := fun y => y.1 • y.2) hb (fun _ =>
    (analytic_fst _).fun_smul (analytic_snd _))

lemma pack_affine {γ : Type} {w : Ultrafilter γ} {k : γ → ℝ}
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (h : ∀ᶠ i in w, |k i| ≤ C) :
    Pack w (fun z : γ × V => k z.1 • z.2) ∧
    Tendsto (fun z : γ × V => k z.1 • z.2) (box w V) (𝓝 0) := by
  have hp := pack_smul (pack_scalar V h) (pack_var w V)
  exact ⟨hp,pack_limit hp (by simp)⟩

lemma pack_fibre [CompleteSpace E] (h : Pack (tower u v) p) :
    ∀ᶠ i in u, Pack v (fibre p i) := by
  obtain ⟨P,_,_,_,y,d,F,hy,hF,he⟩ := pack_model h
  let := FiniteDimensional.completeSpace ℝ P
  obtain ⟨r,hr,hA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((show Continuous (fun x : P => (x,(0:V))) from continuous_id.prodMk continuous_const).tendsto
      d |>.eventually hF.eventually_analyticAt)
  have hm := tower_iff.mp (hy.eventually (eventually_mem_set.mpr (closedBall_mem_nhds d hr)))
  have hh : OnCurves u v (fun z : (α × β) × V => p z = F (y z.1,z.2)) := by
    apply spread (d := fun _ => 1) (fun _ => one_pos)
    simpa using he
  filter_upwards [hh,hm] with i hi hm
  let q := fun r => y (i,r)
  have hq : closedBall d r ∈ v.map q := hm
  obtain ⟨a,ha,h₀⟩ := (isCompact_closedBall d r).ultrafilter_le_nhds' _ hq
  have hl : Tendsto q (v : Filter β) (𝓝 a) := h₀
  exact (((pack_param V hl).prod (pack_var v V)).bind
    ((hl.comp tendsto_fst).prodMk_nhds tendsto_snd) (hA ha)).congr (EventuallyEq.symm hi)

lemma Bulk.fibre (h : Bulk (tower u v) f) :
    ∀ᶠ i in u, Bulk v (Preparation.fibre f i) := by
  obtain ⟨k,g,hg,he⟩ := h
  have hh : OnCurves u v (fun z => f z = k z.1*g z) := by
    apply spread (d := fun _ => 1) (fun _ => one_pos)
    simpa using he
  filter_upwards [hh,pack_fibre hg] with i hi hh
  exact ⟨fun r => k (i,r),_,hh,hi⟩

lemma shrink_arg (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : Ultrafilter α) (v : Ultrafilter β)
    (he : ∀ i, 0 < e i) (hle : ∀ i, e i ≤ d i) :
    Pack (tower u v) (fun z : (α × β) × V => (e z.1.1/d z.1.1) • z.2) ∧
    Tendsto (fun z : (α × β) × V => (e z.1.1/d z.1.1) • z.2)
      (box (tower u v) V) (𝓝 0) := by
  apply pack_affine V (k := fun a : α × β => e a.1/d a.1) (C := 1)
  apply Eventually.of_forall
  intro i
  have hd := (he i.1).trans_le (hle _)
  rw [abs_of_pos (div_pos (he _) hd)]
  exact (div_le_one hd).mpr (hle _)

lemma Bulk.shrink (h : Bulk (tower u v) (zoom d f)) (he : ∀ i, 0 < e i)
    (hle : ∀ i, e i ≤ d i) : Bulk (tower u v) (zoom e f) := by
  obtain ⟨h₁,h₂⟩ := shrink_arg V u v he hle
  apply (h.comp h₁ h₂).congr
  apply Eventually.of_forall
  intro z
  have hd := (he z.1.1).trans_le (hle _)
  simp only [zoom,smul_smul,mul_div_cancel₀ _ hd.ne']

end Tame.Preparation
end STLC3
