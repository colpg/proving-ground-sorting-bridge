import Bridge.Statements

open LeapsInBounds

theorem Bridge.backwards_agree_neg : ¬ Bridge.backwards_agree.Statement := by
  intro agree
  have standardSorts : SortingNetwork.Sorts 2 [(1, 0)] := by
    intro v i j ordered hj
    have hi : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      simp_all [SortingNetwork.run, SortingNetwork.applyComparator] <;> omega
  have admissible : SortingNetwork.IsNetwork 2 [(1, 0)] := by
    intro c hc
    simp at hc
    subst c
    decide
  have bad := ((agree 2 [(1, 0)] admissible).mpr standardSorts) [0, 1] rfl
  exact (by decide : ¬ (Sorting.run [(1, 0)] [0, 1]).Pairwise (· ≤ ·)) bad
