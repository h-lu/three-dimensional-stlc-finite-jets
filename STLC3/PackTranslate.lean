/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PreparedThin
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


def translated (p : α × V → E) (v : V) (z : α × V) := p (z.1,v+z.2)

omit [NormedSpace ℝ V] in
lemma translate_box {Q : α × V → Prop} (h : ∀ᶠ z in box u V, Q z) :
    ∀ᶠ v in 𝓝 (0:V), ∀ᶠ z in box u V, Q (z.1,v+z.2) := by
  obtain ⟨r,hr,hh⟩ := box_bound h
  filter_upwards [ball_mem_nhds (0:V) (half_pos hr)] with v hv
  have hv' : ‖v‖ < r/2 := by simpa using hv
  apply box_of_bound (r/2) (half_pos hr)
  filter_upwards [hh] with i hi x hx
  exact hi _ ((norm_add_le _ _).trans_lt (by linarith))

theorem translate_pack [CompleteSpace E] (h : Pack u p) :
    ∀ᶠ v in 𝓝 (0:V), Pack u (translated p v) := by
  obtain ⟨P,_,_,_,b,d,F,hb,hF,he⟩ := pack_model h
  have ht : Tendsto (fun v : V => (d,v)) (𝓝 0) (𝓝 (d,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [translate_box he,ht.eventually hF.eventually_analyticAt] with v he ha
  let k := fun z : α × V => (b z.1,v+z.2)
  have hk : Pack u k := (pack_param V hb).prod ((pack_const u V v).add (pack_var u V))
  have hl : Tendsto k (box u V) (𝓝 (d,v)) :=
    (hb.comp tendsto_fst).prodMk_nhds (by simpa using
      (tendsto_snd (f := (u : Filter α)) (g := 𝓝 (0:V))).const_add v)
  exact (hk.bind hl ha).congr (EventuallyEq.symm he)

theorem Stable.translate (h : Stable u f) :
    ∀ᶠ v in 𝓝 (0:V), Stable u (translated f v) := by
  obtain ⟨g,hg,ht,he⟩ := h.factor
  filter_upwards [translate_pack hg,translate_box he,
    translate_box (ht.eventually_const_lt (by norm_num : (1/2:ℝ) < 1))] with v hp he hb
  let q := fun z : α × V => translated g v (z.1,0)
  have hq : Pack u q := pack_comp hp (pack_const u V 0) tendsto_const_nhds
  obtain ⟨a,ha⟩ := hp.limit
  have ha₀ : a ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (ge_of_tendsto ha
      (hb.mono fun _ hi => hi.le))).ne'
  have hq' : Tendsto q (box u V) (𝓝 a) := (ha.comp (box_zero u V)).comp tendsto_fst
  refine ⟨_,hp.mul (hq.inv hq' ha₀),by simpa [ha₀] using ha.mul (hq'.inv₀ ha₀),?_⟩
  filter_upwards [he,tendsto_fst.eventually ((box_zero u V).eventually he),
    tendsto_fst.eventually ((box_zero u V).eventually hb)] with z hz h₀ hc
  have hne : g (z.1,v+0) ≠ 0 := (lt_trans (by norm_num : (0:ℝ) < 1/2) hc).ne'
  change f (z.1,v+z.2) = f (z.1,v+0)*(g (z.1,v+z.2)*(g (z.1,v+0))⁻¹)
  rw [hz,h₀]
  field_simp

end Tame.Preparation
end STLC3
