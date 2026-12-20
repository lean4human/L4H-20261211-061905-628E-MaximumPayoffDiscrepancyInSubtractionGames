import PayoffBounds

open private legalSubtractions from Target

namespace SubtractionPayoffs

def centered (moves : List ℕ) (mode : SubtractionConvention) (heap : ℕ) : ℤ × ℤ :=
  let payoff := subtractionOutcome moves mode heap
  (2 * (payoff.1 : ℤ) - heap, 2 * (payoff.2 : ℤ) - heap)

theorem largestLegal_le (moves : List ℕ) (heap M : ℕ)
    (hbound : ∀ s ∈ moves, s ≤ M) :
    largestLegalMove moves heap ≤ M := by
  unfold largestLegalMove
  cases hr : (legalSubtractions moves heap).max? with
  | none => simp
  | some s =>
    have hs := (List.max?_eq_some_iff.mp hr).1
    have hm : s ∈ moves := (List.mem_filter.mp hs).1
    exact hbound s hm

theorem centered_bounds (moves : List ℕ) {M : ℕ} (hM : 0 < M) (hmem : M ∈ moves)
    (hbound : ∀ s ∈ moves, s ≤ M) (heap : ℕ) (mode : SubtractionConvention) :
    let p := centered moves mode heap;
    -(2 * (M : ℤ)) ≤ p.1 ∧ p.1 ≤ 2 * (M : ℤ) ∧
    -(2 * (M : ℤ)) ≤ p.2 ∧ p.2 ≤ 2 * (M : ℤ) := by
  obtain ⟨hfirst, hsecond, htotal⟩ := outcome_bounds moves hM hmem heap mode
  have hlegal := largestLegal_le moves heap M hbound
  dsimp [centered]
  omega


end SubtractionPayoffs
