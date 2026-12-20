import Target
import PayoffMaximum

/-- A bounded search computes the attained payoff discrepancy for every largest move. -/
theorem wishpool_solution : wishpool_target_prop := by
  let answer (largest : ℕ) : Option ℕ := some (SubtractionPayoffs.maximum largest)
  refine ⟨answer, ?_, ?_⟩
  · exact (Primrec.option_some.comp SubtractionPayoffs.maximum_primrec).to_comp
  · intro largest hm
    exact ⟨SubtractionPayoffs.maximum_attainable hm,
      fun value hv => SubtractionPayoffs.attainable_le_maximum hm hv⟩
