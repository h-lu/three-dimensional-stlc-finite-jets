/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OfferModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Times Positions Param Tame
variable {B D n m : ℕ} {θ p : Times n} {h : Times D} {K c s ε : ℝ}
    {d : Fin D} {y : Fin D → ℕ} {X Y : System m} {F : Frame} {b : ℝ≥0}
    {i : Fin n → Label m} {j : Label m} {P : Depot X} {Q : Depot Y} {v : Values n}


def Model.Bid (M : Model B d F i X j b θ) (P : Depot X) (Q : Depot Y) (c : ℝ)
    (z : Times D × ℝ) :=
  ∃ v : Values n, M.W (z.1,v) ∧ ‖v.2.2.1‖ ≤ b ∧
    recorded B P Q F b i j c θ z.1 v (z.1 d) ∧ v.1 * floorPrice n z.1 = z.2

lemma Model.rel (M : Model B d F i X j b θ) (P : Depot X) (Q : Depot Y) (c : ℝ) :
    Rel (M.Bid P Q c) := by
  have hz := Func.fst (E := Times D × ℝ) (F := Values n)
  have hu := Func.fst.comp hz
  have hv := Func.snd (E := Times D × ℝ) (F := Values n)
  have hg := hu.prod hv
  have hr := (recorded_rel B D P Q F b i j c).comp (((Func.const θ).prod hg).prod (hu.coord d))
  have hL := Func.fst.comp (Func.snd.comp (Func.snd.comp hv))
  have hf := Func.product Finset.univ (fun k => (hu.coord k).pow n)
  have he := ((Func.fst.comp hv).mul hf).eq (Func.snd.comp hz)
  exact ((M.tame.comp hg).and ((hL.dual_le (Func.const (b:ℝ)) (fun _ => b.coe_nonneg)).and
    (hr.and he))).ex

abbrev Models (B D : ℕ) (F : Frame) (i : Fin n → Label m) (X : System m)
    (b : ℝ≥0) (θ : Times n) :=
  ∀ a : Fin D × Label m, Model B a.1 F i X a.2 b θ

lemma small_bids (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (ha : P.AllOffers Q F b i c)
    (hK : 1 ≤ K) (hθ : θ ∈ Box K n) (M : Models B D F i X b θ) (hh : Valid h) :
    ∃ᶠ l in 𝓝[>] (0:ℝ), ∃ a, (M a).Bid P Q c (h,l) := by
  have hp := factors hθ hh B
  obtain ⟨j,hj⟩ := rescaled hθ hh B ha
  have ht := trial_factors (F := F) (n := n) X hK
  have hs : ∀ᶠ η in 𝓝 (0:ℝ), ∀ k, η ≤ h k :=
    eventually_all.mpr (fun k => ge_mem_nhds (hh k).1)
  have hm := eventually_all.mpr (fun d => (M (d,j)).contains h hh)
  intro hn
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  have hf := hh.floor_pos n
  have he := Ioo_mem_nhdsGT (lt_min (pow_pos hf 2) (div_pos hr hf))
  obtain ⟨η,⟨hη,hη'⟩,he',h₁,h₂⟩ := ((eventually_mem_set.mpr he).and
    ((ht.and (hs.and hm)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v,hL,hu,hw⟩ := hj η hη
  have h₀ := he' hp hu
  obtain ⟨δ,hδ⟩ := h₀.valid
  obtain ⟨d,hd⟩ := at_depth hB hD ((plan_letters _ _ _).trans hi)
    h₀.efficient hδ.pos h₀.uncovered
  obtain ⟨hz,hl⟩ := lt_min_iff.mp (hu.price.2.trans hη')
  have hc : Checks B d F i X j θ (h,v) :=
    ⟨mem_univ _,hz,hd,hu.change
      ⟨hu.price.1,hu.price.2.trans_le (h₁ d)⟩ (fun _ => rfl) hp.1 (h₁ d)⟩
  exact hr' ⟨mul_pos hu.price.1 hf,(lt_div_iff₀ hf).mp hl⟩
    ⟨(d,j),v,h₂ d _ hL hu hc,hL,hw.raise hη (h₁ d),rfl⟩

def Along (B : ℕ) (d : Fin D) (y p : Fin D → ℕ) (L : ℕ)
    (P : Depot X) (Q : Depot Y) (F : Frame) (i : Fin n → Label m)
    (j : Label m) (b : ℝ≥0) (c : ℝ) (θ : Times n) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ v : Values n,
    let h := powersAt d y p s
    ‖v.2.2.1‖ ≤ b ∧ Evidence B d F i X j univ θ h v s ∧
      recorded B P Q F b i j c θ h v s ∧ v.1 * floorPrice n h = s^L

theorem fixed_offers (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (ha : P.AllOffers Q F b i c)
    (hK : 1 ≤ K) (hθ : θ ∈ Box K n) :
    ∃ d : Fin D, ∃ j y p L, Powers d p D ∧ 0 < L ∧ Along B d y p L P Q F i j b c θ := by
  let M : Models B D F i X b θ := fun a => (has_model B a.1 F i X a.2 b θ).some
  obtain ⟨⟨d,j⟩,y,p,L,hp,hL,ht⟩ := freeze
    (fun a => (M a).rel P Q c) (fun _ hh => small_bids hB hD hi ha hK hθ M hh) Prod.fst
  refine ⟨d,j,y,p,L,hp,hL,?_⟩
  filter_upwards [ht,Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs hs'
  obtain ⟨v,hv,hv',hr,he⟩ := hs
  have hw := (M (d,j)).valid _ hv
  have hd : powersAt d y p s d = s := (hp.layers y ⟨hs'.1,hs'.2.le⟩).2.1
  change Evidence B d F i X j univ θ _ v (powersAt d y p s d) at hw
  change recorded B P Q F b i j c θ _ v (powersAt d y p s d) at hr
  rw [hd] at hw hr
  exact ⟨v,hv',hw,hr,he⟩

end Hierarchy
end STLC3
