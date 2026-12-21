/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SelectedPack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {M N : Move}
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Pack
variable {P : Pack E} {j : Label m}

variable {b r : ℝ}

lemma Uses.arc {α : Type*} {l : Filter α} {t : α → ℝ} {x : α → State}
    (h : P.Uses M) (hb : 0 < b) (ht : Tendsto t l (𝓝 0)) (hx : Tendsto x l (𝓝 0)) :
    ∀ᶠ a in l, 0 ≤ t a → ∀ p ∈ P.box, M.upto (b,x a,P.eval ((t a,p),x a)) := by
  filter_upwards [(ht.prodMk_nhds hx).eventually h,ht.eventually_le_const hb]
    with a he hu hp p hq
  exact ⟨t a,⟨hp,hu⟩,he hp p hq⟩

lemma letter_arc {α : Type*} {l : Filter α} {t : α → ℝ} {x : α → State}
    (hn : (Move.ordinary X).LocalEq N r) (hr : 0 < r) (hb : 0 < b)
    (ht : Tendsto t l (𝓝 0)) (hx : Tendsto x l (𝓝 0)) (j : Label m) :
    ∀ᶠ a in l, 0 ≤ t a → N.upto (b,x a,X.evolve (corner_cube j) (t a) (x a)) := by
  filter_upwards [ht.eventually_le_const hr,ht.eventually_le_const hb,
    hx.eventually (closedBall_mem_nhds 0 hr)] with a he hu hx hp
  exact ⟨t a,⟨hp,hu⟩,(hn ⟨hp,he⟩ (by simpa using hx)).mp
    ⟨j,t a,right_mem_Icc.mpr hp,rfl⟩⟩

def joined (M N : Move) := (M.upto.seq (N.upto.seq M.upto)).seq M.upto

lemma joined_valid {L : Axis} (hm : M.Valid X L) (hn : N.Valid X L) :
    (joined M N).Valid X L := (hm.upto.seq (hn.upto.seq hm.upto)).seq hm.upto

namespace Selected
variable (S : Selected P)

abbrev Triple := ℝ × ℝ × State

lemma use_limit : Tendsto S.use (𝓝 0) (𝓝 ((0,(S.act 0).2),0)) := by
  have he : S.use 0 = ((0,(S.act 0).2),0) := Prod.ext S.head rfl
  simpa only [he] using S.analytic_use.continuousAt.tendsto

lemma time_limit : Tendsto (fun z : Triple => (S.act z.1).1) (𝓝 0) (𝓝 0) := by
  have ht := S.analytic.continuousAt.fst.tendsto
  rw [S.zero] at ht
  exact ht.comp continuousAt_fst

lemma play_first (h : P.Uses M) (hn : (Move.ordinary X).LocalEq N r)
    (hr : 0 < r) (hb : 0 < b) (j : Label m) :
    ∀ᶠ z : Triple in 𝓝 0, 0 ≤ (S.act z.1).1 → (S.act z.1).2 ∈ P.pieces →
      0 ≤ duration (S.use z) →
        (M.upto.seq (N.upto.seq M.upto)) (b,z.2.2,S.B X j z) := by
  have h₁ := (begin_analytic S.mem).continuousAt.tendsto
  rw [show P.beginAt ((0,(S.act 0).2),0) = 0 from P.zero S.mem.1] at h₁
  have h₂ := (mark_analytic (X := X) (j := j) S.mem).continuousAt.tendsto
  rw [mark_zero S.mem] at h₂
  have hd : Tendsto duration (𝓝 (((0,(S.act 0).2),0) : Point E)) (𝓝 0) := by
    have ha : Continuous (duration (E := E)) := by unfold duration; fun_prop
    simpa [duration] using ha.tendsto ((0,(S.act 0).2),0)
  have hx : Tendsto (fun z : Triple => z.2.2) (𝓝 0) (𝓝 0) := continuousAt_snd.snd
  filter_upwards [h.arc hb S.time_limit hx,letter_arc hn hr hb (hd.comp S.use_limit)
    (h₁.comp S.use_limit) j,h.arc hb S.time_limit (h₂.comp S.use_limit)]
    with z h₁ h₂ h₃ ht hp hd
  exact ⟨_,h₁ ht _ hp.1,_,h₂ hd,h₃ ht _ hp.2.2.1⟩

lemma play_last (h : P.Uses M) (hb : 0 < b) :
    ∀ᶠ z : Triple in 𝓝 0, 0 ≤ (S.act z.1).1 → (S.act z.1).2 ∈ P.pieces →
      M.upto (b,z.2.2,S.C z) := by
  have hx : Tendsto (fun z : Triple => z.2.2) (𝓝 0) (𝓝 0) := continuousAt_snd.snd
  filter_upwards [h.arc hb S.time_limit hx] with z hz ht hp
  exact hz ht _ hp.2.2.2


lemma vary [FiniteDimensional ℝ E] {Q : ℝ → State} (h : P.Uses M) (hn : (Move.ordinary X).LocalEq N r)
    (hr : 0 < r) (hq : Tendsto Q (𝓝[>] 0) (𝓝 0)) (j : Label m) (b : ℝ) (hb : 0 < b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ z : Triple in 𝓝 (s,0,Q s),
      (joined M N).upto (b,z.2.2,S.C (s,z.2.1,S.B X j z)) := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun s : ℝ => (s,(0:ℝ),Q s)) (𝓝[>] 0) (𝓝 0) :=
    ht.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hq)
  have ha := S.regular_B X j
  have hg := ha.analytic.continuousAt.tendsto
  rw [ha.zero] at hg
  have hv : Tendsto (fun s : ℝ => (s,(0:ℝ),S.B X j (s,0,Q s))) (𝓝[>] 0) (𝓝 0) :=
    ht.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hg.comp hu))
  have hi := eventually_nhdsWithin_iff.mp S.ok
  filter_upwards [hu.eventually (S.play_first h hn hr hb j).eventually_nhds,
    hv.eventually (S.play_last h hb).eventually_nhds,hu.eventually ha.analytic.eventually_analyticAt,
    hu.eventually S.analytic_use.eventually_analyticAt,S.ok,ht.eventually hi.eventually_nhds,
    self_mem_nhdsWithin] with s h₁ h₂ ha hu hs hi hp
  have hq : Tendsto (fun z : Triple => (s,z.2.1,S.B X j z)) (𝓝 (s,0,Q s))
      (𝓝 (s,0,S.B X j (s,0,Q s))) :=
    tendsto_const_nhds.prodMk_nhds (continuousAt_snd.fst.prodMk_nhds ha.continuousAt)
  have hd : ContinuousAt (fun z => duration (S.use z)) (s,0,Q s) :=
    (show Continuous (duration (E := E)) by unfold duration; fun_prop).continuousAt.comp
      hu.continuousAt
  have hd₀ : 0 < duration (S.use (s,0,Q s)) := by simpa [duration,use] using hs.2.2
  have hx : Tendsto (Prod.fst : Triple → ℝ) (𝓝 (s,0,Q s)) (𝓝 s) := continuousAt_fst
  filter_upwards [h₁,hq.eventually h₂,hx.eventually hi,hx.eventually (lt_mem_nhds hp),
    hd.eventually (lt_mem_nhds hd₀)] with z h₁ h₂ h₃ h₄ h₅
  obtain ⟨ht,hp,_⟩ := h₃ h₄
  exact ⟨b,right_mem_Icc.mpr hb.le,_,h₁ ht.le hp (le_of_lt h₅),h₂ hs.1.le hs.2.1⟩

end Selected
end Pack
end System
end STLC3
