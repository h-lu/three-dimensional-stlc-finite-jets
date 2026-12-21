/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FactorForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {E H G V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} {K : Base l} {z : ι → α → ℝ}
    {u : α → E} {v : α → H} {a b : ℝ} {f g : α → ℝ}

namespace Preparation

variable {B : Base l} {t : α → ℝ} {q : ℚ}
namespace Controlled
variable (h : Controlled B K z)
include h

lemma vanishing (hf : ∀ᶠ x in l, f x = 0) : Factored K z f :=
  (Factored.known h.small (K.const 0)).congr (EventuallyEq.symm hf)

lemma weight (ht : Factored K z t) (hf : Weight B t q f) : Factored K z f := by
  obtain ⟨hp,u,hu,_,he⟩ := hf
  exact ((h hu).mul (ht.rpow hp (q:ℝ) (fun _ ha hb => K.root_pos ha hb q))).congr
    (EventuallyEq.symm he)

lemma side (ht : Factored K z t) (hf : Side B t q f) : FiniteForm K z f := by
  apply Factored.bounded _ hf.1
  exact hf.2.elim h.vanishing (h.weight ht)

lemma distinct (ht : Factored K z t) (hn : NewScale B t) :
    ∃ L : Base l, L.Contains B ∧ L.known t ∧ Controlled L K z := by
  refine ⟨Scale.Normal.extension hn.normal,fun _ hf => hn.factor_base hf,
    (Term.weight (Weight.self B hn.1)).factor hn,?_⟩
  intro f hf
  change hn.scale.Factor f at hf
  rcases hf with he|⟨m,u,⟨q,hm⟩,⟨i,hi⟩,⟨r,hr,hu⟩,he⟩
  · exact h.vanishing he
  have hg := h.form ((h.side ht i.left).prod (h.side ht i.right)) hi
  exact ((h.weight ht hm).mul (Factored.from_unit hg hu hr)).congr (EventuallyEq.symm he)

lemma window (ha : ∀ ⦃c⦄, B.known c → Factored K z (fun x => t x - c x))
    (hw : Window B t f) : FiniteForm K z f := by
  obtain ⟨ht,c,s,hc,hs,hp,he⟩ := hw
  apply Factored.bounded _ ht
  refine ((ha hc).mul (h (B.inv hs))).congr ?_
  filter_upwards [he,hp] with x he hp
  rw [he,add_sub_cancel_left,mul_comm (s x),mul_inv_cancel_right₀ hp.ne']

lemma immediate (ha : ∀ ⦃c⦄, B.known c → Factored K z (fun x => t x - c x))
    (hi : Immediate B t) :
    ∃ L : Base l, L.Contains B ∧ L.known t ∧ Controlled L K z := by
  let L := Scale.Normal.extension hi.normal
  have hk : L.Contains B := fun _ hf => Base.factor hi.atlas hf
  obtain ⟨w,hw⟩ := hi.start
  have ht : L.known w := hi.normal (hi.atlas.coord ⟨w,hw⟩)
  obtain ⟨_,c,s,hc,hs,_,he⟩ := hw
  refine ⟨L,hk,L.congr (L.add (hk hc) (L.mul (hk hs) ht)) (he.mono fun _ hx => hx.symm),?_⟩
  intro f hf
  change (Base.scale hi.atlas).Factor f at hf
  rcases hf with he|⟨m,u,hm,⟨i,hu⟩,⟨r,hr,ht⟩,he⟩
  · exact h.vanishing he
  have hg := h.form (h.window ha i.property) hu
  exact ((h hm.1).mul (Factored.from_unit hg ht hr)).congr (EventuallyEq.symm he)

lemma strict (ha : ∀ ⦃c⦄, B.known c → Factored K z (fun x => t x - c x))
    (hc : StrictCut B t) :
    ∃ L : Base l, L.Contains B ∧ L.known t ∧ Controlled L K z := by
  by_cases hi : Immediate B t
  · exact h.immediate ha hi
  unfold Immediate at hi
  obtain ⟨c,hc',hh⟩ := (not_forall.mp hi).imp fun _ => not_imp.mp
  rcases hc hc' with he|he
  · have hp : ∀ᶠ x in l, 0 < -(t x - c x) := he.mono fun _ hx => neg_pos.mpr (sub_neg.mpr hx)
    rcases (hc.sub hc').neg.scale hp with hn|⟨s,b,hs,hp,hb,ht⟩
    · have hm := ((ha hc').mul (h (B.const (-1)))).congr
        (Eventually.of_forall fun x => mul_neg_one (t x-c x))
      obtain ⟨L,hl,hg,hu⟩ := h.distinct hm hn
      exact ⟨L,hl,L.congr (L.sub (hl hc') hg) (Eventually.of_forall fun _ => by simp),hu⟩
    apply False.elim
    refine hh ⟨s,-b,hs,hp,neg_ne_zero.mpr hb,?_⟩
    simpa only [neg_div,neg_neg] using ht.neg
  have hp : ∀ᶠ x in l, 0 < t x-c x := he.mono fun _ hx => sub_pos.mpr hx
  obtain ⟨L,hl,hg,hu⟩ := h.distinct (ha hc') (((hc.sub hc').scale hp).resolve_right hh)
  exact ⟨L,hl,L.congr (L.add hg (hl hc')) (Eventually.of_forall fun _ => sub_add_cancel _ _),hu⟩

end Controlled
end Preparation
end Tame
end STLC3
