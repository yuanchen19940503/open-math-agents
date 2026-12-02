import OMAReductions.R_oeis_a282290_R1

open OMA.S_oeis_a282290

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_oeis_a282290_R1.H1 := by
  intro n hn hl
  have useShift (u : ℕ) (hu : IsProperPrimePow u) (hv : IsSquarefreeGtOne (n - u)) :
      0 < a n := by
    have hgt : 1 < n - u := hv.1
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hu, hv⟩⟩
  have cover : ∀ i : Fin 192,
      IsSquarefreeGtOne (i.val + 9 - 4) ∨ IsSquarefreeGtOne (i.val + 9 - 8) ∨
      IsSquarefreeGtOne (i.val + 9 - 9) ∨ IsSquarefreeGtOne (i.val + 9 - 25) ∨
      IsSquarefreeGtOne (i.val + 9 - 32) := by decide +kernel
  let i : Fin 192 := ⟨n - 9, by omega⟩
  have h := cover i
  have hi : i.val + 9 = n := by dsimp [i]; omega
  rw [hi] at h
  rcases h with h | h | h | h | h
  · exact useShift 4 (by decide +kernel) h
  · exact useShift 8 (by decide +kernel) h
  · exact useShift 9 (by decide +kernel) h
  · exact useShift 25 (by decide +kernel) h
  · exact useShift 32 (by decide +kernel) h
