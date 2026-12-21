/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UniformComparison
public import STLC3.Design
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {F : Frame} {b : ℝ≥0} {N : ℕ}

theorem PriceData.origin_lists (X : System m) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ L : Layout m, (∀ i ∈ L, 1 ≤ i.2) →
      ∃ A : PriceData X, A.S = {0} ∧ A.T = T ∧ A.L = L := by
  obtain ⟨δ,hδ⟩ := System.chart_exists X.region
  have hs : ∀ᶠ T in 𝓝[>] (0:ℝ), X.region.M*T ≤ δ :=
    ((show ContinuousAt (fun T => X.region.M*T) 0 by fun_prop).tendsto.eventually_le_const
      (by simpa using hδ.pos)).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT hδ.pos,hs] with T ht hs L hL
  refine ⟨⟨X.region,δ,hδ,{0},L,T,isCompact_singleton,mem_singleton _,?_,hL,
    ht.1,ht.2.le,?_⟩,rfl,rfl,rfl⟩
  · simp
  · simpa using hs

theorem Frame.Oriented.origin_separation (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hf : ¬ X.PowerBall) (hb : 0 < b) (N : ℕ) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ (A : PriceData X) (B : PriceData X.opposite),
      A.S = {0} → B.S = {0} → A.T ≤ T → B.T ≤ T → A.L.length ≤ N → B.L.length ≤ N →
        F.Separated A B b (b/2) := by
  have hb' : 0 < (b:ℝ) := hb
  filter_upwards [ho.compare_schedules hX hf (half_pos hb') N] with T ht A B hA hB hT hS hN hM
  rintro x p ⟨s,hs,w,hw,hp,hwT,rfl⟩ q ⟨t,ht',v,hv,hq,hvT,rfl⟩
  rw [hA,mem_singleton_iff] at hs
  rw [hB,mem_singleton_iff] at ht'
  subst s t
  rw [← hw] at hN
  rw [← hv] at hM
  simp only [Plan.layout,List.length_map] at hN hM
  have hg := ht w.schedule v.schedule (by simpa [Plan.schedule] using hN)
    (by simpa [Plan.schedule] using hM) hp hq (hwT.trans hT) (hvT.trans hS)
  have hd := F.projected_dist (X.run w.schedule () 0) (X.opposite.run v.schedule () 0) x
  unfold gain at hg
  simp only [planeDist,Plan.record,Plan.finish,Prod.snd_zero,Prod.fst_zero,add_zero]
  linarith [mul_le_mul_of_nonneg_left hd (half_pos hb').le]

namespace Positions

theorem priced_layout (I : List (Label m)) {K : ℝ} (hK : 1 ≤ K) :
    ∃ L : Layout m, L.map Prod.fst = I ∧ (∀ i ∈ L, 1 ≤ i.2) ∧ L.Spread K := by
  suffices ∀ r : ℝ, 1 ≤ r → ∃ L : Layout m,
      L.map Prod.fst = I ∧ (∀ i ∈ L, r ≤ i.2) ∧ L.Spread K from this 1 le_rfl
  induction I with
  | nil => exact fun _ _ => ⟨[],rfl,by simp,by simp [Layout.Spread]⟩
  | cons a I ih =>
    intro r hr
    have h₁ : r ≤ K*r := le_mul_of_one_le_left (by linarith) hK
    obtain ⟨L,hl,hs,hp⟩ := ih (K*r+1) (by linarith)
    refine ⟨(a,r)::L,by simp [hl],?_,?_⟩
    · rw [List.forall_mem_cons]
      exact ⟨le_rfl,fun i hi => le_trans (by linarith : r ≤ K*r+1) (hs i hi)⟩
    · exact List.pairwise_cons.mpr ⟨fun i hi => lt_of_lt_of_le (lt_add_one _) (hs i hi),hp⟩


variable {n : ℕ} {K : ℝ}

/-- Starting with the origin as the only source, STLC forces all the
designated positions. The time threshold precedes the two price lists. -/
theorem forced_origin (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hf : ¬ X.PowerBall) (hst : X.STLC) (hb : 0 < b) (hn : 2 ≤ n) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ (L M : Layout m) (K : ℝ), 1 ≤ K →
      L.map Prod.fst = tree n (alphabet m) → M.map Prod.fst = tree n (alphabet m) →
      (∀ i ∈ L, 1 ≤ i.2) → (∀ i ∈ M, 1 ≤ i.2) → L.Spread K → M.Spread K →
      ∃ (A : PriceData X) (B : PriceData X.opposite), A.S = {0} ∧ B.S = {0} ∧
        A.T = T ∧ B.T = T ∧ A.L = L ∧ B.L = M ∧ F.Separated A B b (b/2) ∧
        ((∃ a, ∃ᶠ ε in 𝓝[>] (0:ℝ), Witness F A b (b/2) K n (F.gap A B b) a ε) ∨
         (∃ a, ∃ᶠ ε in 𝓝[>] (0:ℝ), Witness F.flip B b (b/2) K n (F.gap A B b) a ε)) := by
  filter_upwards [PriceData.origin_lists X,PriceData.origin_lists X.opposite,
    ho.origin_separation hX hf hb (tree n (alphabet m)).length]
    with T hA hB hs L M K hK hL hM hl hm h₁ h₂
  obtain ⟨A,ha,hT,rfl⟩ := hA L hl
  obtain ⟨B,hb',hT',rfl⟩ := hB M hm
  have h := hs A B ha hb' hT.le hT'.le (by rw [← hL,List.length_map])
    (by rw [← hM,List.length_map])
  exact ⟨A,B,ha,hb',hT,hT',rfl,rfl,h,forced h (half_pos (show 0 < (b:ℝ) from hb))
    hb hst hn hL hM h₁ h₂ hK⟩

end Positions
end STLC3
