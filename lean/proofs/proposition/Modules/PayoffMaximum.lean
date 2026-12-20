import PayoffEnumeration

open private bestSubtractionOutcome legalSubtractions from Target

namespace SubtractionPayoffs

open Primrec

def score (moves : List ℕ) (heap : ℕ) : ℕ :=
  max (discrepancies moves heap).1 (discrepancies moves heap).2

def candidateScores (largest : ℕ) : List ℕ :=
  (rulesets largest).flatMap fun moves =>
    (List.range (windowBound largest + 1)).map (score moves)

def maximum (largest : ℕ) : ℕ :=
  (candidateScores largest).foldr max 0

private theorem windowBound_primrec : Primrec windowBound := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.mp Nat.Primrec.pow
  have base : Primrec (fun M : ℕ => 4 * M + 1) :=
    nat_add.comp (nat_mul.comp (const 4) .id) (const 1)
  exact pow.comp (pow.comp (nat_mul.comp base base) (const 2)) .id

private theorem score_primrec : Primrec₂ score :=
  nat_max.comp (fst.comp discrepancies_primrec) (snd.comp discrepancies_primrec)

private theorem candidateScores_primrec : Primrec candidateScores := by
  refine list_flatMap rulesets_primrec ?_
  refine Primrec₂.mk (list_map ?_ ?_)
  · exact list_range.comp (succ.comp (windowBound_primrec.comp fst))
  · exact score_primrec.comp (snd.comp fst) snd

theorem maximum_primrec : Primrec maximum :=
  list_foldr candidateScores_primrec (const 0) (Primrec.comp₂ nat_max Primrec₂.right)

private theorem mem_scores {largest value : ℕ} :
    value ∈ candidateScores largest ↔
      ∃ moves ∈ rulesets largest, ∃ heap ≤ windowBound largest, score moves heap = value := by
  simp only [candidateScores, List.mem_flatMap, List.mem_map, List.mem_range, Nat.lt_succ_iff]

private theorem foldMax_ge_of_mem {xs : List ℕ} {value : ℕ} (hv : value ∈ xs) :
    value ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact le_max_left _ _
    · exact (ih hv).trans (le_max_right _ _)

private theorem foldMax_zero_or_mem (xs : List ℕ) :
    xs.foldr max 0 = 0 ∨ xs.foldr max 0 ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    change max x (xs.foldr max 0) = 0 ∨ max x (xs.foldr max 0) ∈ x :: xs
    rcases le_total (xs.foldr max 0) x with h | h
    · rw [max_eq_left h]
      exact Or.inr List.mem_cons_self
    · rw [max_eq_right h]
      exact ih.imp_right (List.mem_cons_of_mem x)

theorem attainable_le_maximum {largest value : ℕ} (hm : 0 < largest)
    (hv : attainableSubtractionDiscrepancy largest value) : value ≤ maximum largest := by
  obtain ⟨moves, hnd, hmem, hlegal, heap, hvalue⟩ := hv
  have hmoves : moves ∈ rulesets largest := mem_rulesets.mpr ⟨hnd, hmem, hlegal⟩
  obtain ⟨earlier, he, hdisc⟩ := discrepancies_appear_at_bounded_heap moves hm hmem
    (fun s hs => (hlegal s hs).1) (fun s hs => (hlegal s hs).2) heap
  have hmemscore : score moves earlier ∈ candidateScores largest :=
    mem_scores.mpr ⟨moves, hmoves, earlier, he, rfl⟩
  have hscore : value ≤ score moves earlier := by
    rw [score, hdisc]
    rcases hvalue with h | h
    · exact h.le.trans (le_max_left _ _)
    · exact h.le.trans (le_max_right _ _)
  exact hscore.trans (foldMax_ge_of_mem hmemscore)

theorem maximum_attainable {largest : ℕ} (hm : 0 < largest) :
    attainableSubtractionDiscrepancy largest (maximum largest) := by
  rcases foldMax_zero_or_mem (candidateScores largest) with hzero | hmem
  · change maximum largest = 0 at hzero
    rw [hzero]
    refine ⟨[largest], by simp, by simp, ?_, 0, Or.inl ?_⟩
    · intro move hmove
      have h : move = largest := List.mem_singleton.mp hmove
      simpa [h] using hm
    · rw [outcome_recursion, outcome_recursion]
      simp [legalSubtractions, bestSubtractionOutcome, subtractionPayoffDifference, Nat.ne_of_gt hm]
  · obtain ⟨moves, hmoves, heap, _, hscore⟩ := mem_scores.mp hmem
    obtain ⟨hnd, hmoves, hlegal⟩ := mem_rulesets.mp hmoves
    refine ⟨moves, hnd, hmoves, hlegal, heap, ?_⟩
    change maximum largest = (discrepancies moves heap).1 ∨
      maximum largest = (discrepancies moves heap).2
    change score moves heap = maximum largest at hscore
    rcases le_total (discrepancies moves heap).2 (discrepancies moves heap).1 with h | h
    · exact Or.inl (hscore.symm.trans (max_eq_left h))
    · exact Or.inr (hscore.symm.trans (max_eq_right h))

end SubtractionPayoffs
