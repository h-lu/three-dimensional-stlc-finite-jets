/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReachableBall
public import STLC3.Transfer

@[expose] public section
namespace STLC3

/-- Theorem 1.2 for real analytic control-affine systems in dimension
three. The target is the original statement from STLC3.Statement. -/
theorem theorem_1_2 : Theorem_1_2 := by
  intro m X hX hst
  have hball := hst.powerBall hX
  exact ⟨hball,hball.jetPersistence hX⟩

end STLC3
