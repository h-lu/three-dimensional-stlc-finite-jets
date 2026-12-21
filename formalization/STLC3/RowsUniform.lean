/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RowsDifferential
public import STLC3.RawPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
open Scale Tame.Preparation
variable {ι : Type} {a b c t M C : ℝ} {Y : ι → ℕ → ℝ → ℝ}
  {α : ℝ → ℝ} {d j : ℕ}


lemma Rows.patch {Z : ι → ℕ → ℝ → ℝ} {β : ℝ → ℝ} (h : Rows Y d α C a b)
    (hz : ∀ i j, EqOn (Y i j) (Z i j) (Icc a b)) (hs : ∀ i, Z i d = 0)
    (he : EqOn α β (Ioo a b)) : Rows Z d β C a b := by
  refine ⟨h.le,patch_integrable h.le h.alpha he,?_,h.cost,?_,hs,?_⟩
  · exact (h.pos.and (same_interior he)).mono fun t ht => ht.1.trans_eq ht.2
  · intro i j hj
    apply (h.regular i j hj).congr
    rw [uIcc_of_le h.le]
    exact hz i j
  intro i j hj
  filter_upwards [h.rate i j hj,interior_ae a b] with t ht hu
  have hi := Ioo_subset_Icc_self hu
  have hh : Z i j =ᶠ[𝓝 t] Y i j :=
    Eventually.mono (show ∀ᶠ x in 𝓝 t, x ∈ Ioo a b from isOpen_Ioo.mem_nhds hu)
      fun _ hx => (hz i j (Ioo_subset_Icc_self hx)).symm
  refine ⟨ht.1.congr_of_eventuallyEq hh,fun L hL => ?_⟩
  rw [hh.deriv_eq,← he hu,← hz _ _ hi]
  exact ht.2 L ⟨hL.1,fun r k hk => by rw [hz r k hi]; exact hL.2 r k hk⟩

end IntervalChain

namespace IntervalChain
open Scale Tame.Preparation
variable {ι : Type} {a b t M T ε θ : ℝ → ℝ} {Y : ℝ → ι → ℕ → ℝ → ℝ}
  {α : ℝ → ℝ → ℝ} {d j : ℕ}


def History (Y : ℝ → ι → ℕ → ℝ → ℝ) (j : ℕ) (t M : ℝ → ℝ) :=
  ∀ᶠ s in tiny, Prior (Y s) j (t s) (M s)

lemma History.bound (h : History Y j t M) (i : ι) {k : ℕ} (hk : k ≤ j) :
    |along tiny (fun s => Y s i k (t s))| ≤ along tiny M :=
  (along_abs ..).symm.trans_le (along_le.mpr (Eventually.mono h fun _ hs => hs.2 i k hk))

lemma History.nn (h : History Y j t M) : 0 ≤ along tiny M :=
  along_nn.mpr (Eventually.mono h fun _ hs => hs.1)

def ErrorRate (Y : ℝ → ι → ℕ → ℝ → ℝ) (α : ℝ → ℝ → ℝ) (i : ι) (j : ℕ) (t : ℝ → ℝ) :=
  along tiny (fun s => deriv (Y s i j) (t s) - α s (t s) * Y s i (j+1) (t s))

theorem Rows.of_scale [Finite ι] (ht : 0 < along tiny T) (hp : 0 < along tiny θ)
    (hs : along tiny ε ≪ₐ along tiny θ)
    (h : ∀ᶠ s in tiny, a s ≤ b s ∧ IntervalIntegrable (α s) volume (a s) (b s) ∧
      (∀ t ∈ Icc (a s) (b s), 0 ≤ α s t) ∧ (∀ i, Y s i d = 0) ∧
      (∀ i j, j < d → ∀ t ∈ Icc (a s) (b s), AnalyticAt ℝ (Y s i j) t))
    (he : ∀ i j, j < d → ∀ t M, along tiny t ∈ Icc (along tiny a) (along tiny b) →
      History Y j t M → along tiny T * ErrorRate Y α i j t ≲ₐ along tiny ε * along tiny M) :
    ∀ᶠ s in tiny, Rows (Y s) d (α s) (θ s/T s) (a s) (b s) := by
  have hh (i : ι) (k : Fin d) :
      ∀ᶠ s in tiny, ∀ p : ℝ × ℝ, p.1 ∈ Icc (a s) (b s) → Prior (Y s) k.val p.1 p.2 →
        |deriv (Y s i k.val) p.1 - α s p.1 * Y s i (k.val+1) p.1| ≤ θ s/T s*p.2 := by
    simp_rw [← and_imp]
    apply take_forall
    intro p hq
    have hu := he i k.val k.isLt (fun s => (p s).1) (fun s => (p s).2)
      (along_icc.mpr (hq.mono fun _ hx => hx.1)) (hq.mono fun _ hx => hx.2)
    have hg := (hu.faint (hs.mul_right _)).le
    unfold ErrorRate at hg
    rw [← along_mul,← along_mul,← along_abs,← along_abs,along_le] at hg
    filter_upwards [hg,along_pos.mp ht,along_pos.mp hp,hq] with s hl ht' hp' hq'
    rw [abs_mul,abs_of_pos ht',abs_of_nonneg (mul_nonneg hp'.le hq'.2.1)] at hl
    rw [div_mul_eq_mul_div,le_div_iff₀ ht',mul_comm]
    exact hl
  filter_upwards [h,along_pos.mp ht,along_pos.mp hp,eventually_all.mpr
    (fun i => eventually_all.mpr (hh i))] with s ⟨hl,ha,hp,he,hd⟩ h₁ h₂ hu
  refine ⟨hl,ha,(ae_restrict_mem measurableSet_Icc).mono hp,
    (div_pos h₂ h₁).le,?_,he,?_⟩
  · intro i j hj
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hl]
    exact fun t ht => (hd i j hj t ht).contDiffAt.contDiffWithinAt
  intro i j hj
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ⟨(hd i j hj t ht).differentiableAt,fun M hm => hu i ⟨j,hj⟩ (t,M) ht hm⟩

end IntervalChain
end STLC3
