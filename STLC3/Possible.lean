/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialSource

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times

variable {m n : ℕ} {X : System m} {D A : PriceData X} {B : PriceData X.opposite}
    {F : Frame} {b : ℝ≥0} {k : ℝ} {g : ℝ → Plane → ℝ}
    {i : Fin n → Label m} {j : Label m} {ρ σ : Times n}

/-- For each tolerance there is a solution of the necessary conditions.
The time direction and the violating letter are fixed. -/
def Possible (F : Frame) (i : Fin n → Label m) (X : System m) (j : Label m)
    (b : ℝ≥0) (Q : Set State) (ρ : Times n) :=
  ∀ ε : ℝ, 0 < ε → ∃ l a L t, a ∈ Q ∧ ‖L‖ ≤ b ∧ Trial F i X j l ρ a L t ε

lemma possible (h : ∃ᶠ η in 𝓝[>] (0:ℝ), ∃ l x, F.Violation D g b j η l x)
    (hk : 0 < k) (hd : D.L = table i ρ)
    (hz : ∀ l, 0 ≤ l → D.value F b l 0 = 0)
    (hc : ∀ {η l x}, F.Violation D g b j η l x →
      ∃ s w, SmallCost F D b x l k η s w) :
    Possible F i X j b (Prod.fst '' D.S) ρ := by
  intro ε hε
  obtain ⟨η,⟨l,x,hv⟩,he⟩ := (h.and_eventually (F.tight_eventually D b k hε ρ)).exists
  obtain ⟨s,w,hs⟩ := hc hv
  obtain ⟨t,rfl⟩ := table_plan (hs.optimal.layout.trans hd)
  exact ⟨l,s.1,_,t,⟨s,hs.optimal.source,rfl⟩,hv.trial hk hε he (hz _ hv.price.1.le) hs⟩

theorem possible_of_gap (h : F.Separated A B b k) (hk : 0 < k) (hb : 0 < b)
    (hst : X.STLC) (hA : A.L = table i ρ) (hB : B.L = table i σ) :
    (∃ j, Possible F i X j b (Prod.fst '' A.S) ρ) ∨
    (∃ j, Possible F.flip i X.opposite j b (Prod.fst '' B.S) σ) := by
  rcases h.fixed_letter hk hb hst with ⟨j,hj⟩|⟨j,hj⟩
  · refine Or.inl ⟨j,possible hj hk hA (fun l hl => (h.zero hk.le hl).1) ?_⟩
    intro η l x hv
    obtain ⟨s,w,hw⟩ := A.optimal_exists F b l x
    obtain ⟨r,v,hv'⟩ := B.optimal_exists F.flip b l x
    exact ⟨s,w,(h.small_cost hk.le hv.price.1 hv.gap hw hv').1⟩
  · refine Or.inr ⟨j,possible hj hk hB (fun l hl => (h.zero hk.le hl).2) ?_⟩
    intro η l x hv
    obtain ⟨s,w,hw⟩ := A.optimal_exists F b l x
    obtain ⟨r,v,hv'⟩ := B.optimal_exists F.flip b l x
    exact ⟨r,v,(h.small_cost hk.le hv.price.1 hv.gap hw hv').2⟩

lemma table_pos (h : ∀ r, 1 ≤ ρ r) : ∀ c ∈ table i ρ, 1 ≤ c.2 := by
  intro c hc
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hc
  exact h k

/-- For lists with only the origin as source, any two vectors of
factors force the alternatives, with no spacing hypotheses. -/
theorem possible_origin (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hf : ¬ X.PowerBall) (hst : X.STLC) (hb : 0 < b)
    (i : Fin n → Label m) (hr : ∀ r, 1 ≤ ρ r) (hs : ∀ r, 1 ≤ σ r) :
    (∃ j, Possible F i X j b {0} ρ) ∨ (∃ j, Possible F.flip i X.opposite j b {0} σ) := by
  obtain ⟨T,hA,hB,hg⟩ := ((PriceData.origin_lists X).and
    ((PriceData.origin_lists X.opposite).and (ho.origin_separation hX hf hb n))).exists
  obtain ⟨A,ha,ht,hl⟩ := hA (table i ρ) (table_pos hr)
  obtain ⟨B,hb',hu,hm⟩ := hB (table i σ) (table_pos hs)
  have h := hg A B ha hb' ht.le hu.le (by simp [hl,table]) (by simp [hm,table])
  simpa only [ha,hb',Set.image_singleton,Prod.fst_zero] using
    possible_of_gap h (half_pos (show 0 < (b:ℝ) from hb)) hb hst hl hm

end Times
end STLC3
