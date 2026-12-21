/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RecordedDepth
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


def Retains (B : ℕ) (d : Fin D) (y : Fin D → ℕ) (F : Frame) (i : Fin n → Label m)
    (X : System m) (j : Label m) (b : ℝ≥0) (R : InputData D n → Prop) (θ : Times n) :=
  ∃ᶠ s in 𝓝[>] (0:ℝ), ∃ h v, Layers d y h s ∧ ‖v.2.2.1‖ ≤ b ∧
    Evidence B d F i X j univ θ h v s ∧ R ((θ,(h,v)),s)

theorem Retains.limit {R : InputData D n → Prop} (h : Retains B d y F i X j b R θ) :
    ∃ L : Plane →L[ℝ] ℝ, ∃ᶠ z in fibre θ ((base d y,(0,0,L,0)) : Unknown D n),
      Condition B d y F i X j univ z ∧ R z := by
  obtain ⟨u,hu,hh⟩ := Sturm.ultra h
  obtain ⟨U,hU,hU'⟩ := hh.exists_mem
  choose! a v he using hU'
  have hp := eventually_mem_set.mpr hU
  have ht (s) (hs : s ∈ U) := (he s hs).2.2.1.2.2.2
  let g := fun s => (v s).2.2.1
  have hm : closedBall 0 (b:ℝ) ∈ (u.map g : Filter (Plane →L[ℝ] ℝ)) := by
    rw [Ultrafilter.coe_map,mem_map]
    exact hp.mono (fun s hs => by simpa [g] using (he s hs).2.1)
  obtain ⟨L,_,hL⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hL
  have hi : Tendsto id u (𝓝 (0:ℝ)) := hu.trans nhdsWithin_le_nhds
  have ha : Tendsto a u (𝓝 (base d y)) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hp.mono (fun s hs => (he s hs).1.estimate)) hi)
  have hl : Tendsto (fun s => (v s).1) u (𝓝 (0:ℝ)) := squeeze_zero'
    (hp.mono (fun s hs => (ht s hs).price.1.le))
    (hp.mono (fun s hs => (ht s hs).price.2.le)) hi
  have hq : Tendsto (fun s => (v s).2.1) u (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hp.mono (fun s hs => (ht s hs).source.le)) hi)
  have hd : Tendsto (fun s => (v s).2.2.2) u (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hp.mono (fun s hs => (ht s hs).bound.le)) hi)
  have hv : Tendsto v u (𝓝 (0,0,L,0)) :=
    hl.prodMk_nhds (hq.prodMk_nhds ((show Tendsto g u (𝓝 L) from hL).prodMk_nhds hd))
  refine ⟨L,?_⟩
  rw [fibre,frequently_map]
  apply ((ha.prodMk_nhds hv).prodMk (show Tendsto id u (𝓝[>] (0:ℝ)) from hu)).frequently
  exact (hp.mono (fun s hs => ⟨⟨(he s hs).1,(he s hs).2.2.1⟩,(he s hs).2.2.2⟩)).frequently


theorem AbundantPair.limit (h : AbundantPair B d y P Q F i j b c θ) :
    ∃ L : Plane →L[ℝ] ℝ, ∃ᶠ z in fibre θ ((base d y,(0,0,L,0)) : Unknown D n),
      Condition B d y F i X j univ z ∧
      recorded B P Q F b i j c z.1.1 z.1.2.1 z.1.2.2 z.2 :=
  Retains.limit (R := fun z => recorded B P Q F b i j c z.1.1 z.1.2.1 z.1.2.2 z.2)
    (b := b) h

def Family.Realizes (H : Family B D F i X univ K) (P : Depot X) (Q : Depot Y)
    (b : ℝ≥0) (c : ℝ) :=
  ∀ᶠ z in 𝓝 (H.theta,(0:ℝ)), 0 < z.2 →
    recorded B P Q F b i H.letter c z.1 (H.layer z) (H.data z).2 (z.2^H.exponent)

theorem retained_family {R : InputData D n → Prop} (hr : Rel R)
    (hK : 1 ≤ K) (hl : Large {θ ∈ Box K n | Retains B d y F i X j b R θ}) :
    ∃ H : Family B D F i X univ K, H.depth = d ∧ H.frozen = y ∧ H.letter = j ∧
      ∀ᶠ z in 𝓝 (H.theta,(0:ℝ)), 0 < z.2 → R (curve H.data H.exponent z) := by
  choose! L hL using fun θ (hθ : θ ∈ {θ ∈ Box K n | Retains B d y F i X j b R θ}) =>
    hθ.2.limit
  have hq : FiniteTest (fun x : State => x ∈ (univ : Set State)) := FiniteTest.const True
  obtain ⟨T,k,γ,hT,hs,hk,hγ⟩ := mixed_select_open
    (x := fun θ => ((base d y,(0,0,L θ,0)) : Unknown D n))
    (P := Condition B d y F i X j univ) hl hr
    (fun θ hθ => ⟨condition_finite hq _ _,hL θ hθ⟩)
  have h (p) (hp : p ∈ T) : Germ B d y F i X j univ p k γ :=
    ⟨hk,(hγ p hp).1,(hγ p hp).2.2.mono fun _ he ht => (he ht).1⟩
  have h₁ := unit_form hs (fun p hp => (h p hp).price)
  have h₂ := unit_form_all (g := fun r z => (γ z).2.2.2.2 r) h₁
    (fun p hp r => component (h p hp.1).duration r)
  have h₃ := unit_form_all (g := fun r z => (γ z).1 r) h₂
    (fun p hp r => component (h p hp.1.1).layers r)
  obtain ⟨p,⟨⟨hp,hu⟩,ht⟩,hh⟩ := h₃.exists
  have hg := h p hp
  have h₀ := hg.line.mono (fun _ hs => hs.2.2.2.2.price.1)
  refine ⟨⟨p,(hT hp).1,hK,j,d,y,k,γ,hg,?_,
    (hu.vanish hg.price_zero (h₀.mono fun _ h => h.le)).positive h₀.frequently,?_⟩,
      rfl,rfl,rfl,(hγ p hp).2.2.mono fun _ he ht => (he ht).2⟩
  · intro r
    exact (ht r).vanish (by rw [hg.duration_zero]; rfl)
      (hg.line.mono (fun _ hs => hs.2.2.2.2.critical.pos r))
  intro r hr
  have he := hg.line.mono (fun _ hs => (hs.1.1 r).1)
  exact ((hh r).vanish (by simp [hg.layers_zero,base,not_lt_of_ge hr])
    (he.mono (fun _ hs => hs.le))).positive he.frequently

/-- A family of minimizers in the full open parameter germ. The
unrestricted auxiliary set in Family is superseded by both actual
weighted source sets in Realizes. -/
theorem recorded_family (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (ha : P.AllOffers Q F b i c)
    (hK : 1 ≤ K) :
    ∃ H : Family B D F i X univ K, H.Realizes P Q b c := by
  obtain ⟨d,y,j,hl⟩ := abundant_pair hB hD hi ha hK
  obtain ⟨H,_,_,hj,he⟩ := retained_family (b := b) (d := d) (y := y) (j := j)
    (recorded_rel B D P Q F b i j c) hK hl
  refine ⟨H,?_⟩
  unfold Family.Realizes
  rw [hj]
  exact he

theorem recorded_either {a : ℝ} {M N : System.Move} (G : Stage F X X.opposite a M N n n)
    (ha : a ≤ (b:ℝ)/2) (hb : 0 < b) (hst : X.STLC)
    (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (hK : 1 ≤ K) :
    (∃ H : Family B D F i X univ K, H.Realizes G.left G.right b (G.margin b)) ∨
      ∃ H : Family B D F.flip i X.opposite univ K,
        H.Realizes G.right G.left b (G.margin b) := by
  rcases Depot.all_offers G i ha hb hst with h|h
  · exact Or.inl (recorded_family hB hD hi h hK)
  exact Or.inr (recorded_family hB hD hi h hK)

end Hierarchy
end STLC3
