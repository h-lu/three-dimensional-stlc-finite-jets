/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarkedCost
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

open Study Study.ContactSequence
variable {A : Study} {f : ℝ → ℝ}

variable (S : Solution f P.witnesses (P.cost A X j))

def selected : Selected P where
  act := fun s => (s^S.n,(S.param s).1)
  analytic := (analyticAt_id.fun_pow S.n).prod ((analytic_fst _).comp S.analytic)
  zero := zero_pow S.time.ne'
  mem := S.mem.1
  ok := by
    filter_upwards [S.ok,self_mem_nhdsWithin] with s hs hp
    have hd := (cost_zero hs.2.2).2
    exact ⟨pow_pos hp _,hs.1.1,(pow_pos (pow_pos (show 0 < s from hp) S.d) 2).trans_le hd⟩

def rayStart (s : ℝ) := s^S.d • A.atRay 1 (S.height s)

lemma start_leads : Leading S.d (rayStart S) (A.atRay 1 0) := by
  have ha : AnalyticAt ℝ (fun s => A.atRay 1 (S.height s)) 0 :=
    (A.frame.symm.toContinuousLinearMap.analyticAt _).comp
      (f := fun s => ((1:ℝ) • A.dir,S.height s)) (analyticAt_const.prod S.analytic_h)
  exact ⟨_,ha,by rw [S.zero],Eventually.of_forall fun _ => rfl⟩

lemma start_eq : ∀ᶠ s in 𝓝[>] (0:ℝ), rayStart S s = A.atRay (s^S.d) (f (s^S.d)) := by
  filter_upwards [S.ok] with s hs
  have h := A.add_ray 0 0 (s^S.d) 1 (S.height s)
  rw [A.at_zero,zero_add,zero_add,zero_add,mul_one] at h
  rwa [hs.2.1]

lemma chosen : ∀ᶠ s in 𝓝[>] (0:ℝ),
    let y := (selected S).B X j (s,0,rayStart S s)
    (∃ b : ℝ, b ≤ 0 ∧ A.frame.P y = b • A.dir) ∧
      (selected S).C (s,0,y) = rayStart S s := by
  filter_upwards [S.ok,start_eq S] with s hs he
  rw [he]
  obtain ⟨h₁,h₂⟩ := (cost_zero hs.2.2).1
  exact ⟨⟨_,hs.1.2.2,h₁⟩,h₂⟩

def splitLoop [FiniteDimensional ℝ E] {r : ℝ}
    (hm : P.Uses M) (hn : (Move.ordinary X).LocalEq N r) (hr : 0 < r)
    (hj : ∀ a : ℝ, A.frame.P (X.vertex j 0) ≠ a • A.dir) :
    A.SplitLoop (joined M N) f where
  d := S.d
  pos := S.rad
  Q := rayStart S
  base := ⟨_,start_leads S⟩
  ray := start_eq S
  B := (selected S).B X j
  C := (selected S).C
  left := (selected S).regular_B _ _
  right := (selected S).regular_C
  cross := (chosen S).mono fun _ hs => hs.1
  closed := (chosen S).mono fun _ hs => hs.2
  fast := by rw [(selected S).column]; exact hj
  vary := (selected S).vary hm hn hr (by
    have ht := (start_leads S).analytic.continuousAt.tendsto
    rw [(start_leads S).at_zero S.rad] at ht
    exact ht.mono_left nhdsWithin_le_nhds) j

/-- No family of paths with one indicated transverse duration can
close and cross to arbitrary precision along the contact truncations. -/
theorem no_close [FiniteDimensional ℝ E] (H : ContactSequence A)
    (ha : A.Valid X) (hc : A.Divided) (ho : A.frame.Oriented X)
    (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall) (hd : A.dir ≠ 0)
    (hj : ∀ a : ℝ, A.frame.P (X.vertex j 0) ≠ a • A.dir)
    (hm : M.Valid X A.frame.Z) (hp : P.Uses M) :
    ¬H.Close P.witnesses (P.cost A X j) := by
  intro h
  obtain ⟨N,r,hr,hn,he⟩ := Move.ordinary_valid X A.frame.Z
  have hs := h.select ha hc P.compact_witnesses P.tame_witnesses (P.tame_cost A X j)
  obtain ⟨i,⟨S⟩,hi⟩ := (hs.and
    (H.no_split ha hc ho hX hfail (joined_valid hm hn) hd)).exists
  exact hi.false (splitLoop S hp he hr hj)

end Pack
end System
end STLC3
