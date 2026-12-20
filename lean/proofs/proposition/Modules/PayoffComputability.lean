import BoundedPayoffSearch

open private tabulateSubtractionOutcomes readSubtractionOutcomeTable
  nextSubtractionOutcomeRow bestSubtractionOutcome legalSubtractions
  subtractionOutcomeCandidates readSubtractionOutcomeRow chooseSubtractionOutcome
  lookupSubtractionOutcomeRow zeroSubtractionOutcomeRow SubtractionOutcomeRow from Target

namespace SubtractionPayoffs

open Primrec

private theorem lookup_primrec : Primrec₂ lookupSubtractionOutcomeRow := by
  refine (list_getD zeroSubtractionOutcomeRow).of_eq ?_
  intro rows i
  induction rows generalizing i with
  | nil => simp [lookupSubtractionOutcomeRow]
  | cons row rows ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem read_primrec : Primrec₂ readSubtractionOutcomeRow := by
  unfold Primrec₂ readSubtractionOutcomeRow
  exact ite (Primrec.eq.comp (fst.comp snd) (const true))
    (ite (Primrec.eq.comp (snd.comp snd) (const true))
      (snd.comp (snd.comp fst)) (fst.comp (snd.comp fst)))
    (ite (Primrec.eq.comp (snd.comp snd) (const true))
      (snd.comp (fst.comp fst)) (fst.comp (fst.comp fst)))

private theorem choose_primrec (mode : SubtractionConvention) :
    Primrec₂ (chooseSubtractionOutcome mode) := by
  unfold Primrec₂ chooseSubtractionOutcome
  refine ite (nat_lt.comp (fst.comp snd) (fst.comp fst)) fst ?_
  refine ite (nat_lt.comp (fst.comp fst) (fst.comp snd)) snd ?_
  refine ite (show PrimrecPred (fun _ : (ℕ × ℕ) × (ℕ × ℕ) => mode.1 = true)
    from Primrec.eq.comp (const mode.1) (const true)) ?_ ?_
  · exact ite (nat_le.comp (snd.comp fst) (snd.comp snd)) fst snd
  · exact ite (nat_le.comp (snd.comp snd) (snd.comp fst)) fst snd

private theorem best_primrec (mode : SubtractionConvention) :
    Primrec (bestSubtractionOutcome mode) := by
  let step (p : (ℕ × ℕ) × Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
    some (Option.casesOn p.2 p.1 (chooseSubtractionOutcome mode p.1))
  have hs : Primrec step := by
    refine option_some.comp (option_casesOn snd fst ?_)
    exact (choose_primrec mode).comp (fst.comp fst) snd
  let selection (xs : List (ℕ × ℕ)) :=
    xs.foldr (fun x seen => step (x, seen)) none
  have hc : Primrec selection :=
    list_foldr .id (const none) (hs.comp₂ Primrec₂.right)
  have he (xs : List (ℕ × ℕ)) :
      selection xs = if xs.isEmpty then none else some (bestSubtractionOutcome mode xs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change step (x, selection xs) = _
      rw [ih]
      cases xs <;> rfl
  refine ((option_getD.comp hc (const (0, 0))).of_eq ?_)
  intro xs
  rw [he]
  cases xs <;> rfl

private theorem legal_primrec : Primrec₂ legalSubtractions := by
  unfold legalSubtractions
  have hp : PrimrecPred (fun p : ℕ × ℕ => 0 < p.1 ∧ p.1 ≤ p.2) :=
    PrimrecPred.and (nat_lt.comp (const 0) fst) nat_le
  exact PrimrecRel.listFilter (PrimrecPred.primrecRel hp)

private abbrev RowInput := List ℕ × (ℕ × List SubtractionOutcomeRow)

private theorem candidates_primrec (mode : SubtractionConvention) :
    Primrec (fun p : RowInput => subtractionOutcomeCandidates p.1 p.2.1 mode
      (readSubtractionOutcomeTable p.2.2)) := by
  refine list_map (legal_primrec.comp fst (fst.comp snd)) ?_
  have hn : Primrec₂ (fun (p : RowInput) step => p.2.1 - step) :=
    nat_sub.comp (fst.comp (snd.comp fst)) snd
  have hr : Primrec₂ (fun (p : RowInput) step =>
      readSubtractionOutcomeTable p.2.2 (p.2.1 - step) (swapSubtractionPlayers mode)) :=
    read_primrec.comp (lookup_primrec.comp (snd.comp (snd.comp fst)) hn) (const _)
  exact pair (nat_add.comp (snd.comp hr) snd) (fst.comp hr)

private theorem next_primrec :
    Primrec (fun p : RowInput => nextSubtractionOutcomeRow p.1 p.2.1 p.2.2) :=
  pair
    (pair ((best_primrec _).comp (candidates_primrec subtractionFvF))
      ((best_primrec _).comp (candidates_primrec subtractionFvA)))
    (pair ((best_primrec _).comp (candidates_primrec subtractionAvF))
      ((best_primrec _).comp (candidates_primrec subtractionAvA)))

private theorem table_primrec : Primrec₂ tabulateSubtractionOutcomes := by
  have hstep : Primrec₂ (fun (moves : List ℕ) (p : ℕ × List SubtractionOutcomeRow) =>
      p.2 ++ [nextSubtractionOutcomeRow moves p.1 p.2]) :=
    Primrec₂.mk (list_concat.comp (snd.comp snd) next_primrec)
  refine (nat_rec (const []) hstep).of_eq ?_
  intro moves heap
  induction heap with
  | zero => rfl
  | succ heap ih => simp [tabulateSubtractionOutcomes, ih]

theorem outcome_primrec (mode : SubtractionConvention) :
    Primrec₂ (fun moves heap => subtractionOutcome moves mode heap) := by
  exact read_primrec.comp
    (lookup_primrec.comp (table_primrec.comp fst (succ.comp snd)) snd) (const _)

theorem discrepancies_primrec : Primrec₂ discrepancies := by
  let a := outcome_primrec subtractionAvA
  let f := outcome_primrec subtractionFvF
  have diff : Primrec₂ subtractionPayoffDifference :=
    nat_add.comp nat_sub (nat_sub.comp snd fst)
  exact pair (diff.comp (fst.comp a) (fst.comp f)) (diff.comp (snd.comp a) (snd.comp f))


end SubtractionPayoffs
