import Seven257HeldAssembly
import SevenFermatLift
/-! The exact assigned H4 theorem and the stronger exponent restriction. -/
namespace SevenHeldResult

theorem assigned : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1.H4 := Seed257ParentAssembly.held

theorem dyadic {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (even : Even (padicValNat 2 n)) : 128∣padicValNat 2 n :=
  SevenFermat.one_twenty_eight_of_even Cap17Local.seed17 perf rep seven even

end SevenHeldResult
#print axioms SevenHeldResult.assigned
#print axioms SevenHeldResult.dyadic
