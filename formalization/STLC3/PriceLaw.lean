/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FixedOffers
public import STLC3.MovingWeak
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


def Pattern (d : Fin D) (y u : Fin D → ℕ) (L : ℕ) (z : InputData D n) :=
  z.1.2.1 = powersAt d y u z.2 ∧ z.1.2.2.1 * floorPrice n z.1.2.1 = z.2 ^ L

lemma pattern_rel (d : Fin D) (y u : Fin D → ℕ) (L n : ℕ) :
    Rel (Pattern (n := n) d y u L) := by
  have hz := Func.fst (E := Times n × Unknown D n) (F := ℝ)
  have hv := Func.snd.comp hz
  have hh := Func.fst.comp hv
  have hl := Func.fst.comp (Func.snd.comp hv)
  have hf := Func.product Finset.univ (fun k => (hh.coord k).pow n)
  exact (hh.eq ((powers_func d y u).comp Func.snd)).and
    ((hl.mul hf).eq (Func.snd.pow L))

/-- The same integer powers work on a full neighbourhood in the
independent multiplier variables. -/
def Family.PriceLaw (f : Family B D F i X univ K) :=
  ∃ u L, Powers f.depth u D ∧ 0 < L ∧
    ∀ᶠ z in 𝓝 (f.theta,(0:ℝ)), 0 < z.2 →
      f.layer z = powersAt f.depth f.frozen u (z.2^f.exponent) ∧
      f.basicPrice z * floorPrice n (f.layer z) = (z.2^f.exponent)^L

lemma uniform_powers (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (ha : P.AllOffers Q F b i c)
    (hK : 1 ≤ K) :
    ∃ d : Fin D, ∃ j y u L, Powers d u D ∧ 0 < L ∧
      Large {θ ∈ Box K n | Along B d y u L P Q F i j b c θ} := by
  let T := Fin D × Label m × (Fin D → ℕ) × (Fin D → ℕ) × ℕ
  let W := fun θ (a : T) =>
    Powers a.1 a.2.2.2.1 D ∧ 0 < a.2.2.2.2 ∧
      Along B a.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 P Q F i a.2.1 b c θ
  obtain ⟨⟨d,j,y,u,L⟩,hl⟩ := (box_large hK n).choose (R := W) fun θ hθ => by
    obtain ⟨d,j,y,u,L,he⟩ := fixed_offers hB hD hi ha hK hθ
    exact ⟨(d,j,y,u,L),he⟩
  obtain ⟨θ,_,hp,hL,_⟩ := hl.exists
  exact ⟨d,j,y,u,L,hp,hL,hl.mono fun _ h => ⟨h.1,h.2.2.2⟩⟩

theorem priced_family (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (ha : P.AllOffers Q F b i c)
    (hK : 1 ≤ K) :
    ∃ f : Family B D F i X univ K, f.Realizes P Q b c ∧ f.PriceLaw := by
  obtain ⟨d,j,y,u,L,hp,hL,hl⟩ := uniform_powers hB hD hi ha hK
  let R := fun z : InputData D n =>
    recorded B P Q F b i j c z.1.1 z.1.2.1 z.1.2.2 z.2 ∧ Pattern d y u L z
  have hr : Rel R := (recorded_rel B D P Q F b i j c).and (pattern_rel d y u L n)
  have ht : Large {θ ∈ Box K n | Retains B d y F i X j b R θ} := by
    apply hl.mono
    intro θ hθ
    refine ⟨hθ.1,Eventually.frequently ?_⟩
    have hh := hθ.2
    unfold Along at hh
    filter_upwards [hh,Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs hs'
    obtain ⟨v,hv,he,hg,he'⟩ := hs
    exact ⟨_,v,hp.layers y ⟨hs'.1,hs'.2.le⟩,hv,he,hg,rfl,he'⟩
  obtain ⟨f,hd,hy,hj,hf⟩ := retained_family hr hK ht
  refine ⟨f,?_,?_⟩
  · unfold Family.Realizes
    rw [hj]
    exact hf.mono fun _ he hs => (he hs).1
  unfold Family.PriceLaw
  rw [hd,hy]
  exact ⟨u,L,hp,hL,hf.mono fun _ he hs => (he hs).2⟩

theorem priced_either {a : ℝ} {M N : System.Move} (G : Stage F X X.opposite a M N n n)
    (ha : a ≤ (b:ℝ)/2) (hb : 0 < b) (hst : X.STLC)
    (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (hK : 1 ≤ K) :
    (∃ f : Family B D F i X univ K, f.Realizes G.left G.right b (G.margin b) ∧ f.PriceLaw) ∨
      ∃ f : Family B D F.flip i X.opposite univ K,
        f.Realizes G.right G.left b (G.margin b) ∧ f.PriceLaw := by
  rcases Depot.all_offers G i ha hb hst with h|h
  · exact Or.inl (priced_family hB hD hi h hK)
  exact Or.inr (priced_family hB hD hi h hK)

end Hierarchy
end STLC3
