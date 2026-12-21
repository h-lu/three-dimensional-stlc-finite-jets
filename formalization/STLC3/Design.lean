/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Stop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
  {l K k ε : ℝ} {x : Plane} {L : Plane →L[ℝ] ℝ} {s : State × ℝ} {w u v z : Plan m}
  {i j : Label m × ℝ} {t r : ℝ} {a : Label m} {I : List (Label m)}

open Plan

theorem PriceData.Optimal.design (h : D.Optimal F b l x s (w ++ u ++ (i,t) :: v))
    (hd : HasFDerivAt (D.value F b l) L x)
    (ht : Plan.time (w ++ u ++ (i,t) :: v) < D.T) (hl : 0 < l)
    (hs : D.L.Spread K) (hK : 0 < K) (hu : u.Covered (I.erase i.1)) (hp : 0 < t) :
    let H := atCut X (F.normal L) s.1 (w ++ u) ((i,t) :: v)
    H i.1 = -(l*i.2) ∧ ∀ a ∈ I, a ≠ i.1 → -(l*i.2)/K < H a := by
  refine ⟨(h.at_start hd ht).2 hp,?_⟩
  intro a ha hne
  obtain ⟨p,q,rfl,hq,hcov⟩ := hu
  obtain ⟨c,d,j,r,rfl,rfl⟩ := split_letter (hcov a ((List.mem_erase_of_ne hne).mpr ha))
  have hd' := (idle_cons.mp (idle_append.mp hq).2).2
  have he : w ++ (p ++ (c ++ (j,r) :: d)) ++ (i,t) :: v =
      (w ++ p ++ c) ++ (j,r) :: (d ++ (i,t) :: v) := by simp
  rw [he] at h ht
  rw [← h.layout] at hs
  have hj := h.after_idle hd ht hd'
  have hlt : -(l*i.2)/K < -(l*j.2) := by
    rw [div_lt_iff₀ hK]
    linarith [mul_lt_mul_of_pos_left hs.lt hl]
  simpa using hlt.trans_le hj

namespace Positions

def alphabet (m : ℕ) := (Finset.univ : Finset (Label m)).toList

@[simp] lemma mem_alphabet (a : Label m) : a ∈ alphabet m := by simp [alphabet]

lemma nodup_alphabet (m : ℕ) : (alphabet m).Nodup := Finset.nodup_toList _

def Listed (D : PriceData X) (n : ℕ) := D.L.map Prod.fst = tree n (alphabet m)

/-- A concrete, simultaneous conclusion at a violation. There is one
contiguous node on which the covector tests hold in every cycle. -/
structure Design (X : System m) (p : Axis) (q : State) (l K : ℝ)
    (n : ℕ) (I : List (Label m)) (w : Plan m) : Prop where
  distinct : I.Nodup
  size : 2 ≤ I.length
  marks : ∀ L a R, cycles n I = L ++ a :: R →
    ∃ (u z v : Plan m) (ρ t : ℝ), w = u ++ (z ++ [((a,ρ),t)]) ++ v ∧
      u.letters = expand n I L ∧ z.letters = tree n (I.erase a) ∧
      v.letters = expand n I R ∧ 0 < t ∧
      atCut X p q (u ++ z) (((a,ρ),t) :: v) a = -(l*ρ) ∧
      ∀ j ∈ I, j ≠ a → -(l*ρ)/K < atCut X p q (u ++ z) (((a,ρ),t) :: v) j

theorem stopped_design {n : ℕ} {p q : Plan m}
    (h : D.Optimal F b l x s (p ++ w ++ q))
    (hd : HasFDerivAt (D.value F b l) L x)
    (ht : Plan.time (p ++ w ++ q) < D.T) (hl : 0 < l)
    (hs : D.L.Spread K) (hK : 0 < K) (hz : Stopped n I w) :
    Design X (q.pull X (F.normal L) (w.finish X (p.finish X s.1)))
      (p.finish X s.1) l K n I w := by
  refine ⟨hz.distinct,hz.size,?_⟩
  intro A a R hA
  obtain ⟨u,z,v,ρ,t,hw,hu,hz',hv,hc,hp⟩ := hz.mark A a R hA
  refine ⟨u,z,v,ρ,t,hw,hu,hz',hv,hp,?_⟩
  subst w
  let i := (a,ρ)
  have he : p ++ (u ++ (z ++ [(i,t)]) ++ v) ++ q =
      (p ++ u) ++ z ++ (i,t) :: (v ++ q) := by simp
  rw [he] at h ht
  have h₁ := h.design hd ht hl hs hK hc hp
  let d := (i,t) :: v
  have he' : p ++ u ++ z ++ (i,t) :: (v ++ q) = p ++ ((u ++ z) ++ (d ++ q)) := by
    simp [d]
  rw [he'] at h
  have hfits := h.fits.rest.rest
  have he'' : u ++ (z ++ [(i,t)]) ++ v = (u ++ z) ++ d := by simp [d]
  rw [he'']
  change atCut X _ _ _ d a = _ ∧ ∀ j ∈ I, j ≠ a → _ < atCut X _ _ _ d j
  unfold atCut
  rw [finish_append]
  have hm : p ++ u ++ z = p ++ (u ++ z) := List.append_assoc _ _ _
  dsimp only [atCut] at h₁
  rw [hm,finish_append,show (i,t)::(v++q) = d ++ q from rfl,hfits.pull_append] at h₁
  exact h₁


variable {g : ℝ → Plane → ℝ} {n : ℕ}

/-- A stopped block of an actual optimum, with its actual initial point
and the unnormalized covector given by the terminal objective. -/
def Witness (F : Frame) (D : PriceData X) (b : ℝ≥0) (k K : ℝ)
    (n : ℕ) (g : ℝ → Plane → ℝ) (a : Label m) (ε : ℝ) :=
  ∃ l x s p w q I, F.Violation D g b a ε l x ∧
    SmallCost F D b x l k ε s (p ++ w ++ q) ∧ I.Sublist (alphabet m) ∧
    Stopped n I w ∧
    Design X (q.pull X (F.normal (fderiv ℝ (D.value F b l) x))
      (w.finish X (p.finish X s.1))) (p.finish X s.1) l K n I w

theorem witness_of_violation (h : F.Violation D g b a ε l x)
    (hk : 0 < k) (he : F.Moderate D b k ε) (hz : D.value F b l 0 = 0)
    (hc : SmallCost F D b x l k ε s w)
    (hn : 2 ≤ n) (hlist : Listed D n) (hs : D.L.Spread K) (hK : 1 ≤ K) :
    Witness F D b k K n g a ε := by
  have ht := hc.time.trans_le he.2.1
  have hd := h.deriv.hasFDerivAt
  have hw := hc.optimal.efficient hd ht h.price.1 hs hK
  have h₁ := h.uncovered hk he hz hc (mem_alphabet a)
  have h₂ : w.letters = tree n (alphabet m) := by
    unfold Listed at hlist
    rw [← hc.optimal.layout] at hlist
    simpa only [Plan.letters,Plan.layout,List.map_map,Function.comp_def] using hlist
  obtain ⟨p,z,q,J,rfl,hJ,hz'⟩ := stop hn (nodup_alphabet m) h₂ hw hc.optimal.pos h₁
  exact ⟨l,x,s,p,z,q,J,h,hc,hJ,hz',stopped_design hc.optimal hd ht h.price.1 hs
    (zero_lt_one.trans_le hK) hz'⟩

/-- All choices of the two finite lists and all numerical factors have
been made before the small tolerances in this conclusion. -/
theorem forced {A : PriceData X} {B : PriceData X.opposite}
    (h : F.Separated A B b k) (hk : 0 < k) (hb : 0 < b) (hst : X.STLC)
    (hn : 2 ≤ n) (ha : Listed A n) (hb' : Listed B n)
    (hs : A.L.Spread K) (hs' : B.L.Spread K) (hK : 1 ≤ K) :
    (∃ a, ∃ᶠ ε in 𝓝[>] (0:ℝ), Witness F A b k K n (F.gap A B b) a ε) ∨
    (∃ a, ∃ᶠ ε in 𝓝[>] (0:ℝ), Witness F.flip B b k K n (F.gap A B b) a ε) := by
  rcases h.fixed_letter hk hb hst with ⟨a,ha'⟩|⟨a,ha'⟩
  · refine Or.inl ⟨a,(ha'.and_eventually (F.moderate_eventually A b k)).mono ?_⟩
    rintro ε ⟨⟨l,x,hh⟩,he⟩
    obtain ⟨s,w,hw⟩ := A.optimal_exists F b l x
    obtain ⟨r,v,hv⟩ := B.optimal_exists F.flip b l x
    have hc := h.small_cost hk.le hh.price.1 hh.gap hw hv
    exact witness_of_violation hh hk he (h.zero hk.le hh.price.1.le).1 hc.1 hn ha hs hK
  · refine Or.inr ⟨a,(ha'.and_eventually (F.flip.moderate_eventually B b k)).mono ?_⟩
    rintro ε ⟨⟨l,x,hh⟩,he⟩
    obtain ⟨s,w,hw⟩ := A.optimal_exists F b l x
    obtain ⟨r,v,hv⟩ := B.optimal_exists F.flip b l x
    have hc := h.small_cost hk.le hh.price.1 hh.gap hw hv
    exact witness_of_violation hh hk he (h.zero hk.le hh.price.1.le).2 hc.2 hn hb' hs' hK

end Positions
end STLC3
