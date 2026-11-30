import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1

-- Credit: @intellicoins1
/-!
For prime Aurifeuillian index c, the smaller factor has a zero-charge
component with fewer than 2c factors of two. Counting odd prime factors
in its balance forces each successive residual source to be prime.
The forced chain has a composite member for every prime c at least seven.
The partition and Aurifeuillian normalization are from @survexman (#54440).
The charge-one and charge-two certificates are from @drdedge (#47471),
@LucasAdamyMartin (#53388), and @yhay81 (#61897).
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H4.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H4.R1
-- Credit: @yhay81
-- H1 := ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →     (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →     (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →     F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False


/-! The component exclusion and its certificate tables are due to @drdedge in merged PR 47471.
@LucasAdamyMartin ported them to a sibling hypothesis in merged PR 53388 and credited note 250904.
This reduction imports the common ancestor. The checker and the 179-node and 39-node tables
below are reproduced from PR 53388 to supply the same input to the Aurifeuillian reduction
in PR 54440. -/
-- uses note #250904

namespace SevenFrontier
open Finset

theorem step_shape {y b : ℕ} {X : Finset ℕ}
    (px : ∀ x∈X, x.Prime) (n2 : 2∉X) (n3 : 3∉X) (even : 2∣y+1)
    (oddD : (y+1) / 2^((y+1).factorization 2) ∣ 3^b * ∏ x∈X,x) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧
      y+1 = 2^k * 3^j * ∏ x∈X.filter (fun x => x∣y+1),x := by
  classical
  let k := (y+1).factorization 2
  let t := (y+1)/2^k
  have split : y+1 = 2^k*t := (Nat.ordProj_mul_ordCompl_eq_self (y+1) 2).symm
  have kp : 1≤k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp even
  obtain ⟨d,e,hd,he,ht⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show t ∣ 3^b * ∏x∈X,x from oddD)
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have eqy : y+1 = 2^k*3^j*e := by rw [split,ht,mul_assoc]
  have sq : Squarefree (∏x∈X,x) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (px p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (px p hp) (px q hq)).mpr ne)
  have free : Squarefree e := sq.squarefree_of_dvd he
  have nx : (∏x∈X,x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (px x hx).ne_zero)
  have sub := Nat.primeFactors_mono he nx
  rw [Nat.primeFactors_prod px] at sub
  have filt : X.filter (fun x => x∣y+1) = e.primeFactors := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,dy⟩ := mem_filter.mp hx
      have c2 := (Nat.coprime_primes (px x hx) Nat.prime_two).mpr (fun h => n2 (h ▸ hx))
      have c3 := (Nat.coprime_primes (px x hx) Nat.prime_three).mpr (fun h => n3 (h ▸ hx))
      rw [eqy] at dy
      exact Nat.mem_primeFactors.mpr ⟨px x hx,
        ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dy,free.ne_zero⟩
    · intro hx
      refine mem_filter.mpr ⟨sub hx,?_⟩
      rw [eqy]
      exact (Nat.dvd_of_mem_primeFactors hx).trans (dvd_mul_left _ _)
  refine ⟨k,j,kp,hj,?_⟩
  rw [filt,Nat.prod_primeFactors_of_squarefree free]
  exact eqy

end SevenFrontier

