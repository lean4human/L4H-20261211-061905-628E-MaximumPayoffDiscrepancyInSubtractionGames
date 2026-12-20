import CenteredPayoffBounds

open private bestSubtractionOutcome legalSubtractions chooseSubtractionOutcome from Target

namespace SubtractionPayoffs

def centerAt (heap : ℕ) (p : ℕ × ℕ) : ℤ × ℤ :=
  (2 * (p.1 : ℤ) - heap, 2 * (p.2 : ℤ) - heap)

def chooseCentered (mode : SubtractionConvention) (a b : ℤ × ℤ) : ℤ × ℤ :=
  if a.1 > b.1 then a
  else if a.1 < b.1 then b
  else if mode.1 then
    if a.2 ≤ b.2 then a else b
  else if b.2 ≤ a.2 then a else b

def bestCentered (mode : SubtractionConvention) : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | first :: rest => if rest.isEmpty then first else chooseCentered mode first (bestCentered mode rest)

private theorem choose_centerAt (heap : ℕ) (mode : SubtractionConvention) (a b : ℕ × ℕ) :
    centerAt heap (chooseSubtractionOutcome mode a b) =
      chooseCentered mode (centerAt heap a) (centerAt heap b) := by
  have hfirst : (centerAt heap a).1 > (centerAt heap b).1 ↔ a.1 > b.1 := by
    dsimp [centerAt]
    omega
  have hsecond : (centerAt heap a).1 < (centerAt heap b).1 ↔ a.1 < b.1 := by
    dsimp [centerAt]
    omega
  have hlower : (centerAt heap a).2 ≤ (centerAt heap b).2 ↔ a.2 ≤ b.2 := by
    dsimp [centerAt]
    omega
  have hupper : (centerAt heap b).2 ≤ (centerAt heap a).2 ↔ b.2 ≤ a.2 := by
    dsimp [centerAt]
    omega
  unfold chooseSubtractionOutcome chooseCentered
  simp only [hfirst, hsecond, hlower, hupper]
  split <;> try rfl
  split <;> try rfl
  split <;> split <;> rfl

private theorem best_centerAt (heap : ℕ) (mode : SubtractionConvention) (ps : List (ℕ × ℕ))
    (hnonempty : ps ≠ []) :
    centerAt heap (bestSubtractionOutcome mode ps) =
      bestCentered mode (ps.map (centerAt heap)) := by
  induction ps with
  | nil => contradiction
  | cons a ps ih =>
    cases ps with
    | nil => rfl
    | cons b tail =>
      change centerAt heap
            (chooseSubtractionOutcome mode a (bestSubtractionOutcome mode (b :: tail))) =
        chooseCentered mode (centerAt heap a) (bestCentered mode ((b :: tail).map (centerAt heap)))
      rw [choose_centerAt, ih (by simp)]

def candidateFromCentered (step : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  ((step : ℤ) + p.2, p.1 - step)

theorem centered_recursion (moves : List ℕ) (M heap : ℕ) (hM : M ∈ moves)
    (hpos : ∀ s ∈ moves, 0 < s) (hbound : ∀ s ∈ moves, s ≤ M)
    (hheap : M ≤ heap) (mode : SubtractionConvention) :
    centered moves mode heap = bestCentered mode (moves.map fun step =>
      candidateFromCentered step (centered moves (swapSubtractionPlayers mode) (heap - step))) := by
  change centerAt heap (subtractionOutcome moves mode heap) = _
  rw [outcome_recursion]
  have hfilter : legalSubtractions moves heap = moves := by
    unfold legalSubtractions
    exact List.filter_eq_self.mpr fun s hs =>
      decide_eq_true_eq.mpr ⟨hpos s hs, (hbound s hs).trans hheap⟩
  have hne : moves ≠ [] := by
    intro h
    simp [h] at hM
  rw [hfilter, best_centerAt _ _ _ (by simpa using hne)]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro step hstep
  have hlegal := (hbound step hstep).trans hheap
  simp only [Function.comp_apply, centerAt, centered, candidateFromCentered]
  congr 1 <;> omega


end SubtractionPayoffs
