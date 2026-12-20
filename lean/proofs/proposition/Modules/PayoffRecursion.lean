import Target

open private tabulateSubtractionOutcomes readSubtractionOutcomeTable
  nextSubtractionOutcomeRow bestSubtractionOutcome legalSubtractions
  subtractionOutcomeCandidates readSubtractionOutcomeRow chooseSubtractionOutcome
  lookupSubtractionOutcomeRow SubtractionOutcomeRow from Target

namespace SubtractionPayoffs

private theorem lookup_append_left (xs ys : List SubtractionOutcomeRow) (k : ℕ)
    (hk : k < xs.length) :
    lookupSubtractionOutcomeRow (xs ++ ys) k = lookupSubtractionOutcomeRow xs k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simpa only [List.cons_append, lookupSubtractionOutcomeRow] using
        ih k (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hk)

private theorem table_length (moves : List ℕ) (k : ℕ) :
    (tabulateSubtractionOutcomes moves k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tabulateSubtractionOutcomes, ih]

private theorem read_stable (moves : List ℕ) (mode : SubtractionConvention)
    (k size : ℕ) (hk : k < size) :
    readSubtractionOutcomeTable (tabulateSubtractionOutcomes moves size) k mode =
      subtractionOutcome moves mode k := by
  induction size with
  | zero => omega
  | succ size ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with h | h
    · subst size
      rfl
    · rw [tabulateSubtractionOutcomes]
      unfold readSubtractionOutcomeTable
      rw [lookup_append_left _ _ _ (by rwa [table_length])]
      exact ih h

private theorem lookup_append_singleton_last (xs : List SubtractionOutcomeRow) (row : SubtractionOutcomeRow) :
    lookupSubtractionOutcomeRow (xs ++ [row]) xs.length = row := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

private theorem read_next (moves : List ℕ) (mode : SubtractionConvention) (heap : ℕ)
    (rows : List SubtractionOutcomeRow) :
    readSubtractionOutcomeRow (nextSubtractionOutcomeRow moves heap rows) mode =
      bestSubtractionOutcome mode (subtractionOutcomeCandidates moves heap mode
        (readSubtractionOutcomeTable rows)) := by
  rcases mode with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem outcome_recursion (moves : List ℕ) (mode : SubtractionConvention) (heap : ℕ) :
    subtractionOutcome moves mode heap =
      bestSubtractionOutcome mode ((legalSubtractions moves heap).map fun move =>
        let cont := subtractionOutcome moves (swapSubtractionPlayers mode) (heap - move)
        (cont.2 + move, cont.1)) := by
  conv_lhs => unfold subtractionOutcome
  rw [tabulateSubtractionOutcomes]
  unfold readSubtractionOutcomeTable
  have hlookup :
      lookupSubtractionOutcomeRow
        (tabulateSubtractionOutcomes moves heap ++
          [nextSubtractionOutcomeRow moves heap (tabulateSubtractionOutcomes moves heap)]) heap =
        nextSubtractionOutcomeRow moves heap (tabulateSubtractionOutcomes moves heap) := by
    simpa only [table_length] using lookup_append_singleton_last
      (tabulateSubtractionOutcomes moves heap)
      (nextSubtractionOutcomeRow moves heap (tabulateSubtractionOutcomes moves heap))
  rw [hlookup, read_next, subtractionOutcomeCandidates]
  congr 1
  apply List.map_congr_left
  intro move hmove
  have hlegal : 0 < move ∧ move ≤ heap := by
    simpa only [legalSubtractions, List.mem_filter, decide_eq_true_eq] using
      (List.mem_filter.mp (show move ∈ moves.filter (fun move => decide (0 < move ∧ move ≤ heap)) from hmove)).2
  rw [read_stable _ _ _ _ (by omega)]


end SubtractionPayoffs
