import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n p q a b hsmall hlog _ _ _
  have h := Nat.log_le_self 2 n
  omega
