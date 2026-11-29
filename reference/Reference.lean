-- The maintainer's reference answers to the bridge goal. PRIVATE: never committed anywhere.
-- Each block is one answer file's body: build_bridge.py --shadow puts the imports and
-- `open LeapsInBounds` before it. A block is marked `-- @ <answer file's name> : <problems it uses>`.

-- @ normal_form :
theorem Bridge.normal_form : Bridge.normal_form.Statement := by
  intro v c
  have h1 : min (min c.1 c.2) (max c.1 c.2) = min c.1 c.2 := by omega
  have h2 : max (min c.1 c.2) (max c.1 c.2) = max c.1 c.2 := by omega
  simp only [SortingNetwork.applyComparator, h1, h2]

-- @ length_step :
theorem Bridge.length_step : Bridge.length_step.Statement := by
  intro c l
  unfold Sorting.step
  split <;> simp

-- @ length_run : length_step
theorem Bridge.length_run : Bridge.length_run.Statement := by
  intro net
  induction net with
  | nil => intro l; rfl
  | cons c net ih =>
    intro l
    have := ih (Sorting.step c l)
    simp only [Sorting.run, List.foldl_cons] at this ⊢
    rw [this, Bridge.length_step]

-- @ step_agrees :
theorem Bridge.step_agrees : Bridge.step_agrees.Statement := by
  intro c l h12 h2 k
  have h1 : c.1 < l.length := by omega
  have hmin : min c.1 c.2 = c.1 := by omega
  have hmax : max c.1 c.2 = c.2 := by omega
  simp only [Sorting.step, SortingNetwork.applyComparator, hmin, hmax, h1, h2, and_self, ite_true]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases hk1 : k = c.1
  · subst hk1
    have hne : ¬ c.2 = c.1 := by omega
    simp [h1, hne]
  · by_cases hk2 : k = c.2
    · subst hk2
      simp [h2, hk1]
    · have a : ¬ c.2 = k := fun h => hk2 h.symm
      have b : ¬ c.1 = k := fun h => hk1 h.symm
      simp [a, b, hk1, hk2]

-- @ run_agrees : step_agrees length_step
theorem Bridge.run_agrees : Bridge.run_agrees.Statement := by
  intro net
  induction net with
  | nil => intro l _ k; rfl
  | cons c net ih =>
    intro l h k
    have hc := h c (List.mem_cons_self ..)
    have hrest : ∀ d ∈ net, d.1 < d.2 ∧ d.2 < (Sorting.step c l).length := by
      intro d hd; rw [Bridge.length_step]; exact h d (List.mem_cons_of_mem _ hd)
    have key := ih (Sorting.step c l) hrest k
    have hf : (fun k => (Sorting.step c l).getD k 0) = SortingNetwork.applyComparator (fun k => l.getD k 0) c :=
      funext (Bridge.step_agrees c l hc.1 hc.2)
    simp only [Sorting.run, SortingNetwork.run, List.foldl_cons] at key ⊢
    rw [key, hf]

-- @ run_local :
theorem Bridge.run_local : Bridge.run_local.Statement := by
  intro n net
  induction net with
  | nil => intro v w _ h k hk; exact h k hk
  | cons c net ih =>
    intro v w hnet h k hk
    have hc := hnet c (List.mem_cons_self ..)
    have hi : min c.1 c.2 < n := by omega
    have hj : max c.1 c.2 < n := by omega
    have hstep : ∀ k, k < n → SortingNetwork.applyComparator v c k = SortingNetwork.applyComparator w c k := by
      intro k hk
      simp only [SortingNetwork.applyComparator, h _ hi, h _ hj, h k hk]
    simp only [SortingNetwork.run, List.foldl_cons]
    exact ih _ _ (fun d hd => hnet d (List.mem_cons_of_mem _ hd)) hstep k hk

-- @ run_normal : normal_form
theorem Bridge.run_normal : Bridge.run_normal.Statement := by
  intro net
  induction net with
  | nil => intro v; rfl
  | cons c net ih =>
    intro v
    simp only [SortingNetwork.run, List.map_cons, List.foldl_cons] at ih ⊢
    rw [Bridge.normal_form v c]; exact ih _

-- @ to_theirs : run_agrees run_local length_run
theorem Bridge.to_theirs : Bridge.to_theirs.Statement := by
  intro n s ⟨net, hlen, hstd, hsorts⟩
  refine ⟨net, ?_, ?_, hlen⟩
  · intro c hc
    have := hstd c hc
    exact ⟨by omega, this.2, by omega⟩
  · intro v i j hij hj
    have hi : i < n := by omega
    have hl : ((List.range n).map v).length = n := by simp
    have hpw := hsorts ((List.range n).map v) hl
    have hstd' : ∀ c ∈ net, c.1 < c.2 ∧ c.2 < ((List.range n).map v).length := by
      intro c hc; rw [hl]; exact hstd c hc
    have hagree := Bridge.run_agrees net ((List.range n).map v) hstd'
    have hloc : ∀ k, k < n →
        SortingNetwork.run net (fun k => ((List.range n).map v).getD k 0) k = SortingNetwork.run net v k :=
      Bridge.run_local n net _ _ (fun c hc => by have := hstd c hc; exact ⟨by omega, this.2⟩)
        (fun k hk => by simp [List.getD_eq_getElem?_getD, hk])
    have hlen' : (Sorting.run net ((List.range n).map v)).length = n := by rw [Bridge.length_run, hl]
    rw [← hloc i hi, ← hloc j hj, ← hagree i, ← hagree j]
    rcases Nat.lt_or_eq_of_le hij with hlt | heq
    · have := List.pairwise_iff_getElem.mp hpw i j (by omega) (by omega) hlt
      simpa [List.getD_eq_getElem?_getD, hlen', hi, hj] using this
    · subst heq; exact Nat.le_refl _

-- @ to_ours : run_agrees run_normal length_run
theorem Bridge.to_ours : Bridge.to_ours.Statement := by
  intro n s ⟨net, hnet, hsorts, hlen⟩
  have hstd : ∀ c ∈ net.map (fun c => (min c.1 c.2, max c.1 c.2)), c.1 < c.2 ∧ c.2 < n := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    have := hnet d hd
    constructor <;> (simp only; omega)
  refine ⟨net.map (fun c => (min c.1 c.2, max c.1 c.2)), by simpa using hlen, hstd, ?_⟩
  intro l hl
  have hstd' : ∀ c ∈ net.map (fun c => (min c.1 c.2, max c.1 c.2)), c.1 < c.2 ∧ c.2 < l.length := by
    intro c hc; rw [hl]; exact hstd c hc
  have hagree := Bridge.run_agrees _ l hstd'
  have hlen' : (Sorting.run (net.map (fun c => (min c.1 c.2, max c.1 c.2))) l).length = n := by
    rw [Bridge.length_run, hl]
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h := hsorts (fun k => l.getD k 0) i j (Nat.le_of_lt hij) (by omega)
  rw [← Bridge.run_normal net, ← hagree i, ← hagree j] at h
  simpa [List.getD_eq_getElem?_getD, hi, hj] using h

-- @ backwards_agree_neg :
theorem Bridge.backwards_agree_neg : ¬ Bridge.backwards_agree.Statement := by
  intro h
  have hnet : SortingNetwork.IsNetwork 2 [(1, 0)] := by
    intro c hc
    simp at hc
    subst hc
    decide
  have hthe : SortingNetwork.Sorts 2 [(1, 0)] := by
    intro v i j hij hj
    simp only [SortingNetwork.run, List.foldl_cons, List.foldl_nil, SortingNetwork.applyComparator]
    have hi : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp <;> omega
  have hmine := (h 2 [(1, 0)] hnet).mpr hthe [3, 5] rfl
  revert hmine
  decide
