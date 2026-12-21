/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StackedRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y : ℝ → E} {W : ℝ → H} {P : H →L[ℝ] E}
    {u v a b M δ ε η ρ : ℝ} {e : E} {α r Q T : ℝ → ℝ}

variable {Z : ℕ → ℝ → E} {d i : ℕ} {L C : ℝ} {β : ℝ → ℝ}

/-- A common coefficient can be used for both error terms, absorbing
the finite number of levels. Its integral must be small, while the
integral of the shift coefficient only has to be bounded. -/
structure Differential (Z : ℕ → ℝ → E) (d : ℕ) (α β Q : ℝ → ℝ) (a b : ℝ) : Prop where
  alpha : IntervalIntegrable α volume a b
  beta : IntervalIntegrable β volume a b
  nn : ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ α x ∧ 0 ≤ β x
  regular : ∀ i < d, AbsolutelyContinuousOnInterval (Z i) a b
  stop : Z d = 0
  rate : ∀ i < d, ∀ᵐ x ∂volume.restrict (Icc a b), ∃ y,
    HasDerivAt (Z i) y x ∧ ∀ M : ℝ, (∀ k ≤ i, ‖Z k x‖ ≤ M) →
      ‖y-α x • Z (i+1) x‖ ≤ β x*(M+Q x)

def stretch (L : ℝ) (Z : ℕ → ℝ → E) (i : ℕ) (x : ℝ) := L^i • Z i x

def enlarged (L : ℝ) (d : ℕ) (α β : ℝ → ℝ) (x : ℝ) :=
  L⁻¹ * α x + L^d * β x

lemma Differential.medium (h : Differential Z d α β Q a b)
    (hq : ∀ x ∈ Icc a b, 0 ≤ Q x) (hm : MonotoneOn Q (Icc a b)) (hl : 1 ≤ L) :
    Medium a b (fun x => L⁻¹*α x) (enlarged L d α β) Q := by
  have ha := h.alpha.const_mul L⁻¹
  refine ⟨ha,ha.add (h.beta.const_mul _),?_,hq,hm⟩
  filter_upwards [h.nn] with x hx
  have hp : 0 ≤ L := by linarith
  exact ⟨mul_nonneg (by positivity) hx.1,le_add_of_nonneg_right
    (mul_nonneg (pow_nonneg hp _) hx.2)⟩

lemma Differential.stretch_rate (h : Differential Z d α β Q a b)
    (hq : ∀ x ∈ Icc a b, 0 ≤ Q x) (hl : 1 ≤ L) (hi : i < d) :
    ∀ᵐ x ∂volume.restrict (Icc a b), ∃ y, HasDerivAt (stretch L Z i) y x ∧
    ∀ M : ℝ, (∀ k ≤ i, ‖stretch L Z k x‖ ≤ M) →
      ‖y-(L⁻¹*α x) • stretch L Z (i+1) x‖ ≤ enlarged L d α β x * (M+Q x) := by
  have hp : 0 < L := by linarith
  filter_upwards [h.rate i hi,h.nn,ae_restrict_mem measurableSet_Icc]
    with x hr hn hx
  obtain ⟨y,hy,he⟩ := hr
  refine ⟨L^i • y,hy.const_smul _,?_⟩
  intro M hm
  have hM := (norm_nonneg _).trans (hm i le_rfl)
  have hb := add_nonneg hM (hq _ hx)
  have hs (k) (hk : k ≤ i) : ‖Z k x‖ ≤ M := by
    have h' := hm k hk
    rw [stretch,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hp _)] at h'
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hl)).trans h'
  have h₁ : (L⁻¹*α x)*L^(i+1) = L^i*α x := by rw [pow_succ]; field_simp
  rw [stretch,smul_smul,h₁,← smul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (pow_pos hp _)]
  calc
    _ ≤ L^i*(β x*(M+Q x)) := mul_le_mul_of_nonneg_left (he M hs) (pow_pos hp _).le
    _ = L^i*β x*(M+Q x) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hi.le) hn.2).trans
        (le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr hp).le hn.1))) hb


lemma Differential.stacked (h : Differential Z (d+1) α β Q a b)
    (hq : ∀ x ∈ Icc a b, 0 ≤ Q x) (hl : 1 ≤ L) :
    Stacked (Z 0) (fun i => stretch L Z (i+1)) (ContinuousLinearMap.id ℝ E)
      (fun x => L⁻¹*α x) (enlarged L (d+1) α β) Q a b d := by
  have h₀ : stretch L Z 0 = Z 0 := by ext; simp [stretch]
  refine ⟨fun _ => rfl,h.regular _ (by omega),fun i hi =>
    (h.regular (i+1) (by omega)).const_smul _,?_,?_,?_⟩
  · ext x
    simp [stretch,h.stop]
  · filter_upwards [h.stretch_rate hq hl (i := 0) (by omega)] with x hx
    obtain ⟨y,hy,he⟩ := hx
    rw [h₀] at hy
    exact ⟨y,hy,he _ (fun k hk => by rw [Nat.eq_zero_of_le_zero hk,h₀])⟩
  intro i hi
  filter_upwards [h.stretch_rate hq hl (i := i+1) (by omega)] with x hx
  obtain ⟨y,hy,he⟩ := hx
  refine ⟨y,hy,fun M hM hh => he M ?_⟩
  intro k hk
  cases k with
  | zero => rwa [h₀]
  | succ k => exact hh k (by omega)

lemma Differential.integral (h : Differential Z d α β Q a b) (L : ℝ) :
    (∫ x in a..b, enlarged L d α β x) =
      L⁻¹ * (∫ x in a..b, α x) + L^d*(∫ x in a..b, β x) := by
  unfold enlarged
  rw [intervalIntegral.integral_add (h.alpha.const_mul _) (h.beta.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

lemma small_enlargement (d : ℕ) (C : ℝ) (hr : 0 < ρ) :
    ∃ L ε : ℝ, 1 ≤ L ∧ 0 < ε ∧ ∀ x y : ℝ, x ≤ C → y ≤ ε →
      3^d * (L⁻¹*x + L^d*y) ≤ ρ := by
  let K := ρ/(2*3^d)
  have hk : 0 < K := by unfold K; positivity
  let L := max 1 (C/K)
  have hl : 1 ≤ L := le_max_left _ _
  have hl' : 0 < L := by linarith
  refine ⟨L,K/L^d,hl,by positivity,?_⟩
  intro x y hx hy
  have h₁ : L⁻¹*x ≤ K := (inv_mul_le_iff₀ hl').mpr
    (hx.trans ((div_le_iff₀ hk).mp (le_max_right _ _)))
  have h₂ : L^d*y ≤ K := (le_div_iff₀' (pow_pos hl' d)).mp hy
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)).trans_eq
    (by unfold K; field_simp; ring)


/-- Direction and quasi-monotonicity from a.e. vector chains. The bound
on disjoint bad intervals does not depend on the clock integral bound C,
the size threshold ε, or the time word. -/
theorem differential_count (d : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/16) :
    ∃ n : ℕ, 0 < n ∧ ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, ∃ η : ℝ, 0 < η ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Z : ℕ → ℝ → E}
        {a b : ℝ} {α β Q : ℝ → ℝ}, a ≤ b → MonotoneOn Q (Icc a b) →
        (∀ x ∈ Icc a b, 0 ≤ Q x) → Differential Z (d+1) α β Q a b →
        (∫ x in a..b, α x) ≤ C → (∫ x in a..b, β x) ≤ η →
        Hits (Icc a b) n (Good (Z 0) Q δ ε) := by
  obtain ⟨n,hn,h⟩ := directions (d+1) hδ hδ'
  refine ⟨n,hn,?_⟩
  intro ε hε C
  obtain ⟨r,hr,hg⟩ := h ε hε
  obtain ⟨L,η,hL,hη,he⟩ := small_enlargement (d+1) C hr
  refine ⟨η,hη,?_⟩
  intro E _ _ Z a b α β Q hab hq h₀ hd ha hb
  refine hg ordConnected_Icc hq h₀ le_rfl
    ((hd.stacked h₀ hL).ladder hab (hd.medium h₀ hq hL) ?_)
  rw [hd.integral]
  exact he _ _ ha hb

end IntervalChain
end STLC3
