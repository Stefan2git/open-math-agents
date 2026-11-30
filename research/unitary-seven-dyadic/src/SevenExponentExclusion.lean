import SevenExplicitFour
import SevenFiniteStrip
/-! For an exponent-seven unitary-perfect number whose only repeated odd prime
is three, the dyadic valuation cannot be two modulo four. After the two finite
seed gaps, every even dyadic valuation must itself be divisible by sixteen.
The Aurifeuillian source proofs and stripped balance retain their upstream authorship. -/
namespace SevenExplicit
open Finset SevenComponents
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1

theorem possible {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7) :
    SevenSmallBalance.Possible (padicValNat 2 n) := by
  obtain ⟨P,h,e⟩ := SevenComponents.stripped perf rep seven
  exact ⟨P,h,e⟩

theorem no_two_mod_four {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (res : padicValNat 2 n%4=2) : False := by
  by_cases h : 402<padicValNat 2 n
  · exact impossible_two_mod_four_large perf rep seven h res
  · exact SevenSmallBalance.finite_exclusion (Or.inr ⟨by omega,res⟩) (possible perf rep seven)

set_option maxRecDepth 8000 in
theorem no_four_or_eight (h1 : H1) {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (cases : padicValNat 2 n%8=4 ∨ padicValNat 2 n%16=8) : False := by
  have h2 := CapacityFrontier.from_closed CapacityFrontier.h711
  let a := padicValNat 2 n
  change a%8=4 ∨ a%16=8 at cases
  by_cases large : 100≤a
  swap
  · exact SevenSmallBalance.finite_exclusion (Or.inl ⟨by dsimp [a] at *; omega,by dsimp [a] at *; omega⟩) (possible perf rep seven)
  obtain ⟨P,pr,eq⟩ := SevenComponents.stripped perf rep seven
  have states := strip pr eq
  rcases cases with res|res
  · obtain ⟨F,T,mf,pt,bal⟩ := states.1 res
    let U := T.filter fun p=>p ≤ 2^128
    have there (p) (hp:p∈U) : p∈T := (mem_filter.mp hp).1
    have trunc := truncate (M:=17) (D:=256) (by decide) (by decide) mf large
      (fun p hp=>⟨(pt p hp).1,(pt p hp).2.1,fun e=>(pt p hp).2.2 (by simp [e])⟩) bal
    have bounded : U ⊆ range (2^128+1) := fun p hp=>mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    exact (not_lt_of_ge trunc.2.2) (h1 U bounded (fun p hp=>pt p (there p hp)) trunc.1 trunc.2.1)
  · obtain ⟨F,T,mf,pt,bal⟩ := states.2 res
    let U := T.filter fun p=>p ≤ 2^128
    have there (p) (hp:p∈U) : p∈T := (mem_filter.mp hp).1
    have trunc := truncate (M:=257) (D:=4096) (by decide) (by decide) mf large
      (fun p hp=>⟨(pt p hp).1,(pt p hp).2.1,fun e=>(pt p hp).2.2 (by simp [e])⟩) bal
    have bounded : U ⊆ range (2^128+1) := fun p hp=>mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    exact (not_lt_of_ge trunc.2.2) (h2 U bounded (fun p hp=>pt p (there p hp)) trunc.1 trunc.2.1)


theorem sixteen_of_even (h1 : H1) {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (even : Even (padicValNat 2 n)) : 16∣padicValNat 2 n := by
  by_contra fail
  obtain ⟨k,hk⟩ := even
  have cases : padicValNat 2 n%4=2 ∨ padicValNat 2 n%8=4 ∨ padicValNat 2 n%16=8 := by omega
  exact cases.elim (no_two_mod_four perf rep seven) (no_four_or_eight h1 perf rep seven)

theorem incompatible (h1 : H1) {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (even : Even (padicValNat 2 n)) (n128 : ¬128∣padicValNat 2 n)
    (d16 : padicValNat 2 n%32≠16) (d32 : padicValNat 2 n%64≠32)
    (d64 : padicValNat 2 n%128≠64) : False := by
  have := sixteen_of_even h1 perf rep seven even
  omega

end SevenExplicit
#print axioms SevenExplicit.no_two_mod_four
#print axioms SevenExplicit.sixteen_of_even
