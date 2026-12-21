/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BulkPack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α : Type} {u : Ultrafilter α}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : α × V → ℝ} {p : α × V → E} {q : α × V → H}
    {a b c : α → ℝ} {A : E} {B : H} {C : ℝ}

variable [FiniteDimensional ℝ V]

/-- Remove the scalar even if it diverges. Pointwise smallness on
a single fixed neighbourhood bounds every coefficient in a finite
analytic splitting. -/
theorem Bulk.normalize (h : Bulk u f) (hc : ∀ᶠ z in box u V, |f z| ≤ C) :
    Pack u f := by
  obtain ⟨k,g,hg,he⟩ := h
  obtain ⟨P,_,_,_,b,d,F,hb,hF,he'⟩ := pack_model hg
  obtain ⟨ι,_,a,w,_,hw,ho,hs⟩ := AnalyticGerm.normalize hF
  have hq : ∀ᶠ z in box u V, f z = k z.1 * F (b z.1,z.2) := by
    filter_upwards [he,he'] with z h₁ h₂
    rw [h₁,h₂]
  have hd : ∀ᶠ z in box u V, |k z.1 * F (b z.1,z.2)| ≤ C := by
    filter_upwards [hq,hc] with z hz hc
    rwa [← hz]
  obtain ⟨r,hr,hbnd⟩ := box_bound hd
  have ht : Tendsto (fun z : α × V => (b z.1,z.2)) (box u V) (𝓝 (d,0)) :=
    (hb.comp tendsto_fst).prodMk_nhds tendsto_snd
  have ha (i : ι) : Pack u (fun z : α × V => k z.1 * a i (b z.1)) := by
    obtain ⟨D,_,hD⟩ := (ho i).estimate hr
    apply pack_scalar V (C := D*C) (a := fun x => k x * a i (b x))
    filter_upwards [hb.eventually hD,hbnd] with x hx h
    exact hx _ _ h
  let v := fun (i : ι) (z : α × V) => (k z.1 * a i (b z.1)) * w i (b z.1,z.2)
  have hv (i : ι) : Pack u (v i) := (ha i).mul
    (((pack_param V hb).prod (pack_var u V)).bind ht (hw i))
  apply (Form.sum (f := v) tendsto_snd Finset.univ hv).congr
  filter_upwards [hq,ht.eventually hs] with z hz hz'
  rw [hz,hz',Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

omit [FiniteDimensional ℝ V] in
lemma Relative.bulk {z : α × V → ℝ} (h : Relative (fixed u V) Prod.snd
    (fun z => a z.1) z) : Bulk u z := by
  obtain ⟨w,hw,_,he⟩ := h
  exact ⟨a,w,hw,he⟩

lemma Bulk.normalize_limit (h : Bulk u f) (hl : Tendsto f (box u V) (𝓝 C)) :
    Pack u f := by
  apply h.normalize (C := |C|+1)
  exact (hl.abs.eventually_lt_const (lt_add_one _)).mono fun _ hx => hx.le

omit [FiniteDimensional ℝ V] in
lemma pack_limit (h : Pack u p) (ht : Tendsto (fun i => p (i,0)) (u : Filter α) (𝓝 A)) :
    Tendsto p (box u V) (𝓝 A) := by
  obtain ⟨B,hB⟩ := h.limit
  rw [← tendsto_nhds_unique (hB.comp (box_zero u V)) ht]
  exact hB

omit [FiniteDimensional ℝ V] in
lemma pack_bounded (h : Pack u f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in box u V, |f z| ≤ C := by
  obtain ⟨c,hc⟩ := h.limit
  exact ⟨|c|+1,by positivity,(hc.abs.eventually_lt_const (lt_add_one _)).mono fun _ hx => hx.le⟩

end Tame.Preparation
end STLC3
