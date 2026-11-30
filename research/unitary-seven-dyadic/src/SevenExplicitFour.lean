import SevenAurif403
import Seven257OracleWrapper
import Seven257Oc1f1c983177
/-! The multiple-of-four bound uses the finite reduction by @intellicoins1
and the independently checked seed-257 certificate. -/
namespace SevenExplicit
open Finset SevenComponents
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1

def FourSmall : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
      (¬128∣padicValNat 2 n ∧
      ∀T : ℕ,100≤T → ¬(T+1).Prime → padicValNat 2 n%(2*T)=T → padicValNat 2 n≤T) →
      4∣padicValNat 2 n →
    padicValNat 2 n < 100

set_option maxRecDepth 8000 in
theorem four_small : H1 → FourSmall := by
  intro h1
  have h2 := CapacityFrontier.from_closed CapacityFrontier.h711
  intro n perf rep seven sieve extra four
  by_contra! huge
  let a := padicValNat 2 n
  have large : 100 ≤ a := by dsimp [a]; omega
  obtain ⟨P,pr,eq⟩ := SevenComponents.stripped perf rep seven
  have states := strip pr eq
  have e16 := sieve 16 (by decide)
  have e32 := sieve 32 (by decide)
  have e64 := sieve 64 (by decide)
  have h128 := extra.1
  have cases : a%8=4 ∨ a%16=8 := by dsimp [a]; omega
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

end SevenExplicit
#print axioms SevenExplicit.four_small
