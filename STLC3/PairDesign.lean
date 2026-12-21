/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairInterior
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {B : X.Region} {δ : ℝ} {p₀ : Axis} {q₀ : State}
  {l K : ℝ} {w u v z : Plan m} {i : Label m × ℝ} {t : ℝ} {I : List (Label m)}

open Plan Positions

namespace Plan.Paired

theorem design (h : Paired (w ++ u ++ (i,t) :: v) X p₀ q₀ l)
    (hf : Inside (w ++ u ++ (i,t) :: v) B δ q₀) (hl : 0 < l)
    (hs : (layout (w ++ u ++ (i,t) :: v)).Spread K) (hK : 0 < K) (hu : u.Covered (I.erase i.1)) (hp : 0 < t) :
    let H := atCut X p₀ q₀ (w ++ u) ((i,t) :: v)
    H i.1 = -(l*i.2) ∧ ∀ a ∈ I, a ≠ i.1 → -(l*i.2)/K < H a := by
  refine ⟨(h.start hf.toFits).2 hp,?_⟩
  intro a ha hne
  obtain ⟨p,q,rfl,hq,hcov⟩ := hu
  obtain ⟨c,d,j,r,rfl,rfl⟩ := split_letter (hcov a ((List.mem_erase_of_ne hne).mpr ha))
  have hd' := (idle_cons.mp (idle_append.mp hq).2).2
  have he : w ++ (p ++ (c ++ (j,r) :: d)) ++ (i,t) :: v =
      (w ++ p ++ c) ++ (j,r) :: (d ++ (i,t) :: v) := by simp
  rw [he] at h hf hs
  have hj := h.after_idle hf hd'
  have hlt : -(l*i.2)/K < -(l*j.2) := by
    rw [div_lt_iff₀ hK]
    linarith [mul_lt_mul_of_pos_left hs.lt hl]
  simpa using hlt.trans_le hj

theorem stopped_design {n : ℕ} {p q : Plan m}
    (h : Paired (p ++ w ++ q) X p₀ q₀ l)
    (hf : Inside (p ++ w ++ q) B δ q₀) (hl : 0 < l)
    (hs : (layout (p ++ w ++ q)).Spread K) (hK : 0 < K) (hz : Stopped n I w) :
    Design X (q.pull X p₀ (w.finish X (p.finish X q₀)))
      (p.finish X q₀) l K n I w := by
  refine ⟨hz.distinct,hz.size,?_⟩
  intro A a R hA
  obtain ⟨u,z,v,ρ,t,hw,hu,hz',hv,hc,hp⟩ := hz.mark A a R hA
  refine ⟨u,z,v,ρ,t,hw,hu,hz',hv,hp,?_⟩
  subst w
  let i := (a,ρ)
  have he : p ++ (u ++ (z ++ [(i,t)]) ++ v) ++ q =
      (p ++ u) ++ z ++ (i,t) :: (v ++ q) := by simp
  rw [he] at h hf hs
  have h₁ := h.design hf hl hs hK hc hp
  let d := (i,t) :: v
  have he' : p ++ u ++ z ++ (i,t) :: (v ++ q) = p ++ ((u ++ z) ++ (d ++ q)) := by
    simp [d]
  rw [he'] at hf
  have hfits := hf.toFits.rest.rest
  have he'' : u ++ (z ++ [(i,t)]) ++ v = (u ++ z) ++ d := by simp [d]
  rw [he'']
  change atCut X _ _ _ d a = _ ∧ ∀ j ∈ I, j ≠ a → _ < atCut X _ _ _ d j
  unfold atCut
  rw [finish_append]
  have hm : p ++ u ++ z = p ++ (u ++ z) := List.append_assoc _ _ _
  dsimp only [atCut] at h₁
  rw [hm,finish_append,show (i,t)::(v++q) = d ++ q from rfl,hfits.pull_append] at h₁
  exact h₁



theorem extract {n : ℕ} {a : Label m} (h : Paired z X p₀ q₀ l) (hf : Inside z B δ q₀)
    (hl : 0 < l) (hs : z.layout.Spread K) (hK : 1 ≤ K)
    (hp : ∀ i ∈ z.layout, 0 ≤ i.2)
    (ht : ∀ i ∈ z.layout, p₀ (X.vertex a (z.finish X q₀)) < -(l*i.2))
    (hn : 2 ≤ n) (he : z.letters = tree n (alphabet m)) :
    ∃ w u v I, z = w ++ u ++ v ∧ I.Sublist (alphabet m) ∧ Stopped n I u ∧
      Design X (v.pull X p₀ (u.finish X (w.finish X q₀))) (w.finish X q₀) l K n I u := by
  obtain ⟨w,u,v,I,rfl,hI,hz⟩ := stop hn (nodup_alphabet m) he
    (h.efficient hf hl hs hK hp) hf.pos (h.uncovered hf (mem_alphabet a) ht)
  exact ⟨w,u,v,I,rfl,hI,hz,h.stopped_design hf hl hs (zero_lt_one.trans_le hK) hz⟩

end Plan.Paired
end STLC3
