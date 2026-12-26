import OMAReductions.R_Erdos5_erdos_5_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos5_erdos_5_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro d hle hpos _
  exact (not_lt_of_ge hle hpos).elim
