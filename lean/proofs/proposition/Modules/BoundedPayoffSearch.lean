import PayoffWindows

namespace SubtractionPayoffs

def discrepancies (moves : List ℕ) (heap : ℕ) : ℕ × ℕ :=
  let hostile := subtractionOutcome moves subtractionAvA heap
  let friendly := subtractionOutcome moves subtractionFvF heap
  (subtractionPayoffDifference hostile.1 friendly.1,
    subtractionPayoffDifference hostile.2 friendly.2)

private theorem discrepancies_of_centered_eq (moves : List ℕ) {a b : ℕ}
    (ha : centered moves subtractionAvA a = centered moves subtractionAvA b)
    (hf : centered moves subtractionFvF a = centered moves subtractionFvF b) :
    discrepancies moves a = discrepancies moves b := by
  have ha1 := congrArg Prod.fst ha
  have ha2 := congrArg Prod.snd ha
  have hf1 := congrArg Prod.fst hf
  have hf2 := congrArg Prod.snd hf
  dsimp only [centered] at ha1 ha2 hf1 hf2
  apply Prod.ext <;> dsimp [discrepancies, subtractionPayoffDifference] <;> omega

theorem discrepancies_appear_at_bounded_heap (moves : List ℕ) {M : ℕ}
    (hm : 0 < M) (hM : M ∈ moves) (hpos : ∀ s ∈ moves, 0 < s)
    (hbound : ∀ s ∈ moves, s ≤ M) (heap : ℕ) :
    ∃ earlier ≤ windowBound M, discrepancies moves earlier = discrepancies moves heap := by
  obtain ⟨a, b, hab, hb, hw⟩ := centeredWindow_repeats moves M hm hM hbound
  induction heap using Nat.strong_induction_on with
  | h heap ih =>
    by_cases hh : heap ≤ windowBound M
    · exact ⟨heap, hh, rfl⟩
    have hbh : b ≤ heap := by omega
    let k := heap - b
    have hprev : a + k < heap := by dsimp [k]; omega
    have hcur : b + k = heap := by dsimp [k]; omega
    obtain ⟨earlier, he, hsame⟩ := ih (a + k) hprev
    have hshift := centeredWindow_translate moves M hM hpos hbound hw k
    let zero : Fin M := ⟨0, hm⟩
    have hA := congrFun (congrFun hshift zero) true
    have hF := congrFun (congrFun hshift zero) false
    have hAs : centered moves subtractionAvA (a + k) = centered moves subtractionAvA heap := by
      simpa only [centeredWindow, zero, Nat.add_zero, subtractionAvA, hcur] using hA
    have hFs : centered moves subtractionFvF (a + k) = centered moves subtractionFvF heap := by
      simpa only [centeredWindow, zero, Nat.add_zero, subtractionFvF, hcur] using hF
    exact ⟨earlier, he, hsame.trans (discrepancies_of_centered_eq moves hAs hFs)⟩


end SubtractionPayoffs
