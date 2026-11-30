import Seven65537Residual
import SevenExponentExclusion
/-! A multiple of 32 or 64 with odd quotient retains the same surplus of
prime factors in the stripped balance. Combined with the five-state 65,537
case, these exclude three more exact dyadic valuations. -/
open Finset SevenSmallBalance
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
namespace SevenFermat

theorem lifted {d e a : ℕ} {S : Finset ℕ} (div : 2^e+1∣2^a+1)
    (h : d∣(2^e+1)*256*(∏q∈S,(q+1))) : d∣(2^a+1)*256*(∏q∈S,(q+1)) :=
  h.trans (mul_dvd_mul (mul_dvd_mul div (dvd_refl 256)) (dvd_refl _))

theorem seed_dvd {a e : ℕ} (_pos : 0<e) (res : a%(2*e)=e) : 2^e+1∣2^a+1 := by
  simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=e) res)

theorem no_odd_multiple32 {a : ℕ} {P : Finset ℕ} (h : Model a P) (div : 2^32+1∣2^a+1) : False := by
  have m6700417 : 6700417∈P := root h pr6700417 (by decide) ((by decide +kernel : 6700417∣2^32+1).trans div)
  have m3350209 : 3350209∈P := pred_mem h m6700417 pr3350209 (by decide) (by decide)
  have m335021 : 335021∈P := pred_mem h m3350209 pr335021 (by decide) (by decide)
  have m641 : 641∈P := root h pr641 (by decide) ((by decide +kernel : 641∣2^32+1).trans div)
  have m107 : 107∈P := pred_mem h m641 pr107 (by decide) (by decide)
  have m5 : 5∈P := pred_mem h m3350209 pr5 (by decide) (by decide)
  have sub : ({5,107,641,335021}:Finset ℕ)⊆P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m5,m107,m641,m335021⟩
  exact three h sub (lifted div (by decide +kernel))

theorem no_odd_multiple64 {a : ℕ} {P : Finset ℕ} (h : Model a P) (div : 2^64+1∣2^a+1) : False := by
  have m274177 : 274177∈P := root h pr274177 (by decide) ((by decide +kernel : 274177∣2^64+1).trans div)
  have m137089 : 137089∈P := pred_mem h m274177 pr137089 (by decide) (by decide)
  have m13709 : 13709∈P := pred_mem h m137089 pr13709 (by decide) (by decide)
  have sub : ({13709,137089}:Finset ℕ)⊆P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m13709,m137089⟩
  exact square h pr5 (by decide) sub (lifted div (by decide +kernel))

theorem one_twenty_eight_of_sixteen {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (sixteen : 16∣padicValNat 2 n) : 128∣padicValNat 2 n := by
  let a := padicValNat 2 n
  obtain ⟨P,h⟩ := SevenExplicit.possible perf rep seven
  change Model a P at h
  change 16∣a at sixteen
  change 128∣a
  by_contra bad
  have cases : a%32=16 ∨ a%64=32 ∨ a%128=64 := by omega
  rcases cases with v|v|v
  · exact v4_excluded h (by omega) (seed_dvd (e:=16) (by decide) v)
  · exact no_odd_multiple32 h (seed_dvd (e:=32) (by decide) v)
  · exact no_odd_multiple64 h (seed_dvd (e:=64) (by decide) v)

theorem one_twenty_eight_of_even (gap17 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1.H1) {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (even : Even (padicValNat 2 n)) : 128∣padicValNat 2 n :=
  one_twenty_eight_of_sixteen perf rep seven (SevenExplicit.sixteen_of_even gap17 perf rep seven even)

end SevenFermat
#print axioms SevenFermat.one_twenty_eight_of_sixteen
#print axioms SevenFermat.one_twenty_eight_of_even
