/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Receipt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame Times
variable {m n : ℕ} {X Y : System m} {F : Frame} {b : ℝ≥0} {i : Fin n → Label m}
    {j : Label m} {l η ε k : ℝ} {t ρ σ : Times n} {s : State × ℝ}
    {x : Plane} {L : Plane →L[ℝ] ℝ} {P : Depot X} {Q : Depot Y}
namespace Depot

variable {v : Values n} {p : Times n} {u : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {D : PriceData X} {g : ℝ → Plane → ℝ}

lemma deficit_eventually (F : Frame) (D : PriceData X) (g : ℝ → Plane → ℝ) (b : ℝ≥0)
    (i : Label m) (ρ : Times n) (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ {l x}, F.Violation D g b i η l x → D.value F b l 0 = 0 →
      Deficit F X i ρ l ε (F.point x (D.value F b l x)) (fderiv ℝ (D.value F b l) x) := by
  have hr : ∀ᶠ η in 𝓝 (0:ℝ), ∀ r, η * ρ r < ε :=
    eventually_all.mpr fun r => (show ContinuousAt (fun η : ℝ => η * ρ r) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hε))
  have hs : ∀ᶠ η in 𝓝 (0:ℝ), F.invNorm * (η + b*η) ≤ vertexRadius X i :=
    (show ContinuousAt (fun η : ℝ => F.invNorm * (η + b*η)) 0 by fun_prop).eventually
      (ge_mem_nhds (by simpa using (vertexRadius_spec X i).1))
  filter_upwards [Ioo_mem_nhdsGT hε,hr.filter_mono nhdsWithin_le_nhds,
    hs.filter_mono nhdsWithin_le_nhds] with η he hρ hs l x h hz
  have hx : x ∈ ball 0 η := by simpa using h.point
  have hb := Frame.graph_bound (D.lipschitz F b l).lipschitzOnWith hz hx
  let d := -F.residual (fderiv ℝ (D.value F b l) x) (X.vertex i) x (D.value F b l x)
  have hd : η⁻¹*l < d := lt_neg.mpr h.bad
  rw [inv_mul_lt_iff₀ he.1] at hd
  have hh := pos_of_mul_pos_right (h.price.1.trans hd) he.1.le
  refine ⟨?_,hd.trans (mul_lt_mul_of_pos_right he.2 hh),?_⟩
  · rw [mem_closedBall,dist_zero_right]
    exact (F.norm_point _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add h.point.le
      (hb.trans (mul_le_mul_of_nonneg_left h.point.le b.coe_nonneg))) F.invNorm_nonneg).trans hs)
  intro r
  by_cases h' : 0 ≤ ρ r
  · calc
      l * ρ r ≤ η * d * ρ r := mul_le_mul_of_nonneg_right hd.le h'
      _ = η * ρ r * d := mul_right_comm _ _ _
      _ < ε * d := mul_lt_mul_of_pos_right (hρ r) hh
  exact (mul_nonpos_of_nonneg_of_nonpos h.price.1.le (le_of_not_ge h')).trans_lt (mul_pos hε hh)

theorem offers (hr : ∀ r, 1 ≤ ρ r) (hs : ∀ r, 1 ≤ σ r) (hk : 0 < k)
    (h : ∃ᶠ η in 𝓝[>] (0:ℝ), ∃ l x, F.Violation (P.assign i ρ hr) g b j η l x)
    (hz : ∀ l, 0 ≤ l → (P.assign i ρ hr).value F b l 0 = 0)
    (hg : ∀ l x, (P.assign i ρ hr).value F b l x +
        (Q.assign i σ hs).value F.flip b l x = g l x)
    (hc : ∀ {l x η s w r v}, F.Violation (P.assign i ρ hr) g b j η l x →
      (P.assign i ρ hr).Optimal F b l x s w → (Q.assign i σ hs).Optimal F.flip b l x r v →
      SmallCost F (P.assign i ρ hr) b x l k η s w ∧
        SmallCost F.flip (Q.assign i σ hs) b x l k η r v) :
    P.Offers Q F b i j k ρ := by
  intro ε hε
  let A := P.assign i ρ hr
  let B := Q.assign i σ hs
  obtain ⟨η,⟨l,x,hv⟩,he,hd⟩ := (h.and_eventually ((F.tight_eventually A b k hε ρ).and
    (deficit_eventually F A g b j ρ hε))).exists
  obtain ⟨s,w,hw⟩ := A.optimal_exists F b l x
  obtain ⟨r,v,hv'⟩ := B.optimal_exists F.flip b l x
  obtain ⟨t,rfl⟩ := table_plan (show w.layout = table i ρ from hw.layout)
  obtain ⟨u,rfl⟩ := table_plan (show v.layout = table i σ from hv'.layout)
  obtain ⟨hp,hq⟩ := hc hv hw hv'
  have hz' := hz _ hv.price.1.le
  obtain ⟨hL,ht⟩ := hv.trial hk hε he hz' hp
  refine ⟨(l,s.1,_,t),hL,ht,hv.price.1,x,s.2,σ,(r,u),hv.point.trans he.2.1,
    ((paid_iff hr).mpr hp).raise hv.price.1 he.2.1.le,
    ((paid_iff hs).mpr hq).raise hv.price.1 he.2.1.le,
    (gradient_iff hr).mpr hv.deriv.hasFDerivAt,?_,?_⟩
  · simp only [bid_eq P F b i hr,bid_eq Q F.flip b i hs,hg]
    exact hv.gap.trans_le (mul_le_mul_of_nonneg_right he.2.1.le hv.price.1.le)
  simp only [bid_eq P F b i hr]
  exact hd hv hz'


variable {R : Depot X.opposite} {a : ℝ} {M N : System.Move}

theorem offers_of_gap (hr : ∀ r, 1 ≤ ρ r) (hs : ∀ r, 1 ≤ σ r)
    (h : F.Separated (P.assign i ρ hr) (R.assign i σ hs) b k)
    (hk : 0 < k) (hb : 0 < b) (hst : X.STLC) :
    (∃ j, P.Offers R F b i j k ρ) ∨ (∃ j, R.Offers P F.flip b i j k σ) := by
  rcases h.fixed_letter hk hb hst with ⟨j,hj⟩|⟨j,hj⟩
  · refine Or.inl ⟨j,offers hr hs hk hj (fun _ hl => (h.zero hk.le hl).1)
      (fun _ _ => rfl) ?_⟩
    exact fun hv hw hv' => h.small_cost hk.le hv.price.1 hv.gap hw hv'
  refine Or.inr ⟨j,offers hs hr hk hj (fun _ hl => (h.zero hk.le hl).2) ?_ ?_⟩
  · intro l x
    rw [Frame.flip_flip,add_comm]
    rfl
  intro l x η s w r v hv hw hv'
  rw [Frame.flip_flip] at hv' ⊢
  exact (h.small_cost hk.le hv.price.1 hv.gap hv' hw).symm

theorem all_offers (G : Stage F X X.opposite a M N n n) (i : Fin n → Label m)
    (ha : a ≤ (b:ℝ)/2) (hb : 0 < b) (hst : X.STLC) :
    G.left.AllOffers G.right F b i (G.margin b) ∨
    G.right.AllOffers G.left F.flip b i (G.margin b) := by
  by_cases h : G.left.AllOffers G.right F b i (G.margin b)
  · exact Or.inl h
  unfold AllOffers at h
  push Not at h
  obtain ⟨ρ,hr,hn⟩ := h
  refine Or.inr fun σ hs => ?_
  have he := G.separated (table_pos (i := i) hr) (table_pos (i := i) hs)
    (by simp [table]) (by simp [table]) ha
  exact (offers_of_gap (P := G.left) (R := G.right) hr hs he
    (G.margin_pos hb) hb hst).resolve_left (not_exists.mpr hn)

end Depot
end STLC3
