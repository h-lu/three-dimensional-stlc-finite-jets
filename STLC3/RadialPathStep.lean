/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadialPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}

variable {P : Pattern C} {τ : Bool} 

namespace Phase
variable (L : D.Phase P i true M T)
include L


lemma road : (D.spot 0).HPath (D.spot 1) P T := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ha := L.basic _ h₀
  have hb := L.basic _ h₁
  refine ⟨(L.charged _ h₀).toReport,(L.charged _ h₁).toReport,
    fun h => .of_le ha.xp.le (L.direct_x.mono C.ε_ne h₀ h₁ (by simpa using h.le)),
    fun h => .of_le hb.xp.le (L.direct_x.mono C.ε_ne h₁ h₀ (by simpa using h.le)),
    L.fix_y h₀ h₁,?_⟩
  intro R hs hd hq
  have hw (w : ℝ) (hw : w ∈ Ioo (0:ℝ) 1) : (D.spot w).RadialScale P T R := by
    have hh := Ioo_subset_Icc_self hw
    apply hs.between hd ha hb (L.basic _ hh) (L.fix_y hh h₀).upper (L.fix_y hh h₁).upper
    rcases C.ε_ne.lt_or_gt with h|h
    · exact .inr ⟨below (L.basic _ hh).xp.le
        (L.direct_x.mono C.ε_ne hh h₀ (mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.mpr hh.1))),
        below hb.xp.le
        (L.direct_x.mono C.ε_ne h₁ hh (mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.mpr hh.2)))⟩
    exact .inl ⟨below ha.xp.le
      (L.direct_x.mono C.ε_ne h₀ hh (mul_nonneg h.le (sub_nonneg.mpr hh.1))),
      below (L.basic _ hh).xp.le
      (L.direct_x.mono C.ε_ne hh h₁ (mul_nonneg h.le (sub_nonneg.mpr hh.2)))⟩
  exact (L.q_travel (fun _ h => (hw _ h).profile)
    (fun _ h => (hw _ h).minor.imp_right fun hv => hv _ L.member)
    (fun _ h => (hw _ h).cost) h₁ h₀ hq).reverse

end Phase
end Leg
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

namespace Charged
variable (h : S.Charged P₀ i true T)
include h


lemma road_gap (hd : D.Report P₀) (hh : S.Close D 0)
    (he : S.Q C = D.Q C ∨ T ≪ₐ S.mass) : S.HPath D P₀ T := by
  refine ⟨h.toReport,hd,fun _ => .of_equiv h.xp.le hh.radial,
    fun _ => .of_equiv hd.xp.le hh.radial.symm,hh.lateral,?_⟩
  intro R hs _ hq
  rcases he with he|he
  · rw [he,sub_self]; exact no_cost _
  have hm : S.mass ≲ₐ R := by
    by_contra hn
    have ht := (he.mul_bound h.small_unit.weak)
    have hl := smaller hn
    have ha := h.radial (same _) (hs.profile.trans hl.weak) ht.weak
    have hx := ha.add ((Faint.unit_mul (scalar_size _ (P₀.A i)) (hs.profile.faint hl)).add ht)
    rw [Lens.d₀,sub_add_cancel] at hx
    exact unit_of_ne (by intro hz; rw [hz] at hn; exact hn (no_size _))
      (mass_small hx (hq.faint hl))
  exact (hh.symm.signed C (no_size _) hm).2.reverse

end Charged
end Spot
end FastSector

end STLC3
