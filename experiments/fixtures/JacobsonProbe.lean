import FormalConjectures.Wikipedia.Jacobson

theorem OMA.solution : type_of% @Jacobson.jacobson_conjecture_of_comm_ring := by
  intro R _ _
  change (⨅ n : ℕ, Ring.jacobson R ^ n) = (⊥ : Ideal R)
  have h := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := R) (Ring.jacobson R)
    (le_of_eq Ideal.jacobson_bot.symm)
  sorry
