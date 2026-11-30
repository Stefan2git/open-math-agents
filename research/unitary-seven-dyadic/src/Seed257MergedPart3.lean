import Seed257MergedPart2
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenFrontier
open Finset

/-- The integer divisibility budget supplies the two packing constraints:
    total 3-adic charge and disjoint endpoint masks. -/
theorem allocation {S X : Finset ℕ} {c : ℕ} {u : ℕ → ℕ}
    (nonzero : ∀q∈S,u q≠0)
    (prime : ∀f∈X,f.Prime) (no3 : 3∉X)
    (mass : (∏q∈S,u q) ∣ 3^c*(∏f∈X,f)) :
    (∑q∈S,(u q).factorization 3) ≤ c ∧
    ∀f∈X,∀q∈S,∀r∈S,f∣u q → f∣u r → q=r := by
  classical
  have xNZ : (∏f∈X,f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf => (prime f hf).ne_zero)
  have uNZ : (∏q∈S,u q) ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have cNZ : (3:ℕ)^c ≠ 0 := by positivity
  have bounded := (Nat.factorization_le_iff_dvd uNZ (Nat.mul_ne_zero cNZ xNZ)).mpr mass
  have cop3 : ¬3∣∏f∈X,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime f hf)).mp df
    exact no3 (eq ▸ hf)
  constructor
  · have b := bounded 3
    rw [Nat.factorization_prod_apply nonzero,Nat.factorization_mul cNZ xNZ,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop3] at b
    simpa [Nat.factorization_pow, Nat.prime_three.factorization_self] using b
  · have sq : Squarefree (∏f∈X,f) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
        (fun p hp => (prime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne)
    intro f hf q hq r hr dq dr
    by_contra diff
    have sub : ({q,r}:Finset ℕ)⊆S := by simp [insert_subset_iff,hq,hr]
    have both : f*f ∣ ∏y∈S,u y := by
      have d := Finset.prod_dvd_prod_of_subset _ _ u sub
      rw [Finset.prod_pair diff] at d
      exact (Nat.mul_dvd_mul dq dr).trans d
    have c3 := ((Nat.coprime_primes (prime f hf) Nat.prime_three).mpr (fun e=>no3 (e ▸ hf))).pow_right c
    have repeatD := (c3.mul_left c3).dvd_of_dvd_mul_left (both.trans mass)
    exact (Nat.squarefree_iff_prime_squarefree.mp sq f (prime f hf)) repeatD

end SevenFrontier

