import PayoffRecursion

open private bestSubtractionOutcome legalSubtractions chooseSubtractionOutcome from Target

namespace SubtractionPayoffs

private theorem choose_mem (mode : SubtractionConvention) (a b : ℕ × ℕ) :
    chooseSubtractionOutcome mode a b = a ∨ chooseSubtractionOutcome mode a b = b := by
  unfold chooseSubtractionOutcome
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · split <;> split <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem choose_fst (mode : SubtractionConvention) (a b : ℕ × ℕ) :
    (chooseSubtractionOutcome mode a b).1 = max a.1 b.1 := by
  unfold chooseSubtractionOutcome
  split
  · exact (max_eq_left (by omega)).symm
  · split
    · exact (max_eq_right (by omega)).symm
    · have he : a.1 = b.1 := by omega
      split <;> split <;> simp [he]

private theorem best_mem_and_fst_ge (mode : SubtractionConvention) (xs : List (ℕ × ℕ))
    (hne : xs ≠ []) :
    bestSubtractionOutcome mode xs ∈ xs ∧
      ∀ x ∈ xs, x.1 ≤ (bestSubtractionOutcome mode xs).1 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => simp [bestSubtractionOutcome]
    | cons b xs =>
      have h := ih (by simp)
      simp only [bestSubtractionOutcome, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      change chooseSubtractionOutcome mode a (bestSubtractionOutcome mode (b :: xs)) ∈
        a :: b :: xs ∧ ∀ x ∈ a :: b :: xs, x.1 ≤
          (chooseSubtractionOutcome mode a (bestSubtractionOutcome mode (b :: xs))).1
      constructor
      · rcases choose_mem mode a (bestSubtractionOutcome mode (b :: xs)) with hleft | hright
        · simp [hleft]
        · rw [hright]
          exact List.mem_cons_of_mem a h.1
      · intro x hx
        rw [choose_fst]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_max_left _ _
        · exact (h.2 x hx).trans (le_max_right _ _)

def largestLegalMove (moves : List ℕ) (heap : ℕ) : ℕ :=
  (legalSubtractions moves heap).max?.getD 0

private theorem legal_iff (moves : List ℕ) (heap move : ℕ) :
    move ∈ legalSubtractions moves heap ↔ move ∈ moves ∧ 0 < move ∧ move ≤ heap := by
  simp [legalSubtractions]

private theorem le_largestLegal {moves : List ℕ} {heap move : ℕ}
    (h : move ∈ legalSubtractions moves heap) : move ≤ largestLegalMove moves heap := by
  unfold largestLegalMove
  rcases he : (legalSubtractions moves heap).max? with _ | m
  · have hnil := List.max?_eq_none_iff.mp he
    simp [hnil] at h
  · simpa [he] using (List.max?_eq_some_iff.mp he).2 move h

private theorem largestLegal_mono (moves : List ℕ) {h h' : ℕ} (hle : h ≤ h') :
    largestLegalMove moves h ≤ largestLegalMove moves h' := by
  unfold largestLegalMove at *
  rcases he : (legalSubtractions moves h).max? with _ | m
  · simp
  · have hm := (legal_iff moves h m).mp (List.max?_eq_some_iff.mp he).1
    simpa only [largestLegalMove, Option.getD_some] using le_largestLegal
      ((legal_iff moves h' m).mpr ⟨hm.1, hm.2.1, hm.2.2.trans hle⟩)

theorem outcome_bounds (moves : List ℕ) {m : ℕ} (hm : 0 < m) (hmem : m ∈ moves)
    (heap : ℕ) (mode : SubtractionConvention) :
    let payoff := subtractionOutcome moves mode heap
    heap + 1 ≤ 2 * payoff.1 + m ∧
      heap + 1 ≤ 2 * payoff.2 + largestLegalMove moves heap + m ∧
      payoff.1 + payoff.2 ≤ heap := by
  induction heap using Nat.strong_induction_on generalizing mode with
  | h heap ih =>
    dsimp
    rw [outcome_recursion]
    let legal := legalSubtractions moves heap
    let candidate := fun move =>
      let cont := subtractionOutcome moves (swapSubtractionPlayers mode) (heap - move)
      (cont.2 + move, cont.1)
    have hlegal : ∀ s ∈ legal, 0 < s ∧ s ≤ heap :=
      fun s hs => ((legal_iff _ _ _).mp hs).2
    change heap + 1 ≤ 2 * (bestSubtractionOutcome mode (legal.map candidate)).1 + m ∧
      heap + 1 ≤ 2 * (bestSubtractionOutcome mode (legal.map candidate)).2 +
        largestLegalMove moves heap + m ∧
      (bestSubtractionOutcome mode (legal.map candidate)).1 +
        (bestSubtractionOutcome mode (legal.map candidate)).2 ≤ heap
    by_cases hempty : legal = []
    · have hsmall : heap < m := by
        by_contra! h
        have : m ∈ legal := (legal_iff _ _ _).mpr ⟨hmem, hm, h⟩
        simp [hempty] at this
      simp only [hempty, List.map_nil, bestSubtractionOutcome]
      omega
    have hnonempty : legal.map candidate ≠ [] := by simpa using hempty
    obtain ⟨hchosen, hmax⟩ := best_mem_and_fst_ge mode (legal.map candidate) hnonempty
    obtain ⟨chosen, hmchosen, hchosen⟩ := List.mem_map.mp hchosen
    obtain ⟨hcpos, hcle⟩ := hlegal chosen hmchosen
    have hchosen' := ih (heap - chosen) (by omega) (swapSubtractionPlayers mode)
    obtain ⟨hcfirst, _, hcsum⟩ := hchosen'
    have hboundchosen := le_largestLegal hmchosen
    have hmaxMem : largestLegalMove moves heap ∈ legal := by
      unfold largestLegalMove
      change (legal.max?.getD 0) ∈ legal
      rcases hm : legal.max? with _ | s
      · exact (hempty (List.max?_eq_none_iff.mp hm)).elim
      · simpa [hm] using (List.max?_eq_some_iff.mp hm).1
    let g := largestLegalMove moves heap
    have hg : 0 < g ∧ g ≤ heap := hlegal g hmaxMem
    have hgrec := (ih (heap - g) (by omega) (swapSubtractionPlayers mode)).2.1
    have hgmono : largestLegalMove moves (heap - g) ≤ g :=
      largestLegal_mono moves (Nat.sub_le _ _)
    have hfirst := hmax (candidate g) (List.mem_map_of_mem hmaxMem)
    change (subtractionOutcome moves (swapSubtractionPlayers mode) (heap - g)).2 + g ≤
      (bestSubtractionOutcome mode (legal.map candidate)).1 at hfirst
    constructor
    · omega
    · rw [← hchosen]
      dsimp [candidate]
      omega


end SubtractionPayoffs
