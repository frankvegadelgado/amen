module

import AmenSAT

open AmenSAT

private def weightedUnit : CitedResults.WeightedHorn where
  variableCount := 1
  clauseCount := 1
  formula := fun _ => (⟨0, true⟩, ⟨0, true⟩)
  weight := fun _ => 19
  horn := by simp [Clause.IsHorn]

example : CitedResults.gapClassifier (fun _ _ => true) weightedUnit 20 = true := by decide
example : CitedResults.gapClassifier (fun _ _ => true) weightedUnit 21 = false := by decide

private def edge : HornCut.WeightedGraph 2 1 where
  endpoints := fun _ => (0, 1)
  weight := fun _ => 7

example : (HornCut.formula edge).value (fun _ => true) = 14 := by decide
example : (HornCut.formula edge).value (fun (v : Fin 2) => v == 0) = 21 := by decide
