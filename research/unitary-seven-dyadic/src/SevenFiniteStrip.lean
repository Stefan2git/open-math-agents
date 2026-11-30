import Mathlib
/-!
# Exponent-seven finite sieve for the stripped unitary-perfect balance

The proof excludes all even exponents up to 100 and all exponents congruent to
two modulo four up to 402. Each certificate traces prime divisors of the seed
and their shifts and exhibits a forbidden prime or an excess multiplicity.
The arithmetic uses verified Lucas certificates. The stripped equation appears
in the work of futurum-dev, and the squarefree product argument follows
TLCSglobal and aroth01. This source depends on Mathlib alone.
-/
/- Constructive Lucas certificates using binary modular exponentiation. -/
namespace Seed257Pratt

def power (n a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1 % n
  | k+1,e =>
    let x := power n a k (e/2)
    if e%2=0 then (x*x)%n else (x*x*a)%n

theorem power_lt {n : ℕ} (hn : 0<n) (a k e : ℕ) : power n a k e < n := by
  cases k with
  | zero => exact Nat.mod_lt _ hn
  | succ k =>
    simp only [power]
    split <;> exact Nat.mod_lt _ hn

theorem power_cast (n a k e : ℕ) (fits : e<2^k) :
    ((power n a k e:ℕ):ZMod n) = (a:ZMod n)^e := by
  induction k generalizing e with
  | zero =>
    have e0 : e=0 := by simpa using fits
    subst e
    simp [power,ZMod.natCast_mod]
  | succ k ih =>
    have half : e/2 < 2^k := by rw [pow_succ] at fits; omega
    have reduce := ih (e/2) half
    simp only [power]
    split
    next h =>
      rw [ZMod.natCast_mod,Nat.cast_mul,reduce,← pow_add]
      congr 1
      omega
    next h =>
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,reduce,← pow_add,← pow_succ]
      congr 1
      omega

private theorem factor_mem {q : ℕ} {L : List ℕ} (pr : q.Prime)
    (ps : ∀ z∈L, Nat.Prime z) (dvd : q∣L.prod) : q∈L := by
  induction L with
  | nil => exact (pr.ne_one (Nat.dvd_one.mp dvd)).elim
  | cons z zs ih =>
    rcases pr.dvd_mul.mp dvd with a|b
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq pr (ps z List.mem_cons_self)).mp a))
    · exact List.mem_cons_of_mem _ (ih (fun s h => ps s (List.mem_cons_of_mem _ h)) b)

theorem verify (n a k : ℕ) (L : List ℕ) (hn : 1<n) (factorization : L.prod=n-1)
    (ps : ∀ z∈L, Nat.Prime z) (fits : n-1<2^k) (full : power n a k (n-1)=1)
    (proper : ∀ q∈L, power n a k ((n-1)/q)≠1) : n.Prime := by
  apply lucas_primality n (a:ZMod n)
  · rw [← power_cast n a k _ fits,full,Nat.cast_one]
  · intro q prime dvd eq
    have mem := factor_mem (L:=L) prime ps (factorization ▸ dvd)
    have hq := (Nat.div_le_self (n-1) q).trans_lt fits
    rw [← power_cast n a k _ hq] at eq
    have one : (1:ZMod n) = ((1:ℕ):ZMod n) := by norm_num
    rw [one] at eq
    have values := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (power_lt (by omega : 0<n) a k _),ZMod.val_natCast_of_lt hn] at values
    exact proper q mem values
end Seed257Pratt

/- Arithmetic certificates for the finite strip of the exponent-seven balance.
The squarefree-product argument follows the seed-gap work of TLCSglobal and aroth01. -/
open Finset
namespace SevenSmallBalance

structure Model (a : ℕ) (P : Finset ℕ) : Prop where
  primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)
  balance : (2^a+1)*256*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p)

def Possible (a : ℕ) := ∃ P, Model a P

theorem source {a p : ℕ} {P : Finset ℕ} (h : Model a P) (pr : p.Prime) (gt : 3<p)
    (div : p∣(2^a+1)*256*(∏q∈P,(q+1))) : p∈P := by
  rw [h.balance] at div
  have np : ¬p∣2^(a+1)*243 := by
    intro d
    rcases pr.dvd_mul.mp d with d|d
    · have := Nat.le_of_dvd (by decide : 0<2) (pr.dvd_of_dvd_pow d)
      omega
    · change p∣3^5 at d
      have := Nat.le_of_dvd (by decide : 0<3) (pr.dvd_of_dvd_pow d)
      omega
  obtain ⟨q,m,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp ((pr.dvd_mul.mp div).resolve_left np)
  exact (Nat.prime_dvd_prime_iff_eq pr (h.primes q m).1).mp d ▸ m

theorem root {a p : ℕ} {P : Finset ℕ} (h : Model a P) (pr : p.Prime) (gt : 3<p)
    (d : p∣2^a+1) : p∈P := source h pr gt ((d.mul_right _).mul_right _)

theorem pred_mem {a p q : ℕ} {P : Finset ℕ} (h : Model a P) (mem : q∈P)
    (pr : p.Prime) (gt : 3<p) (d : p∣q+1) : p∈P :=
  source h pr gt ((d.trans (dvd_prod_of_mem (fun q : ℕ=>q+1) mem)).mul_left _)

theorem payable {a m : ℕ} {P S : Finset ℕ} (h : Model a P) (sub : S⊆P)
    (d : m∣(2^a+1)*256*(∏q∈S,(q+1))) : m∣2^(a+1)*243*(∏p∈P,p) := by
  rw [←h.balance]
  exact d.trans (Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_subset S P _ sub))

private theorem small_free {a p : ℕ} {P : Finset ℕ} (h : Model a P) (pr : p.Prime)
    (sm : p≤3) : ¬p∣∏q∈P,q := by
  intro d
  obtain ⟨q,m,div⟩ := (pr.prime.dvd_finsetProd_iff _).mp d
  have := (Nat.prime_dvd_prime_iff_eq pr (h.primes q m).1).mp div
  have := (h.primes q m).2.1
  omega

theorem two {a : ℕ} {P S : Finset ℕ} (h : Model a P) (sub : S⊆P)
    (d : 2^(a+2)∣(2^a+1)*256*(∏q∈S,(q+1))) : False := by
  have pay := payable h sub d
  rw [show a+2=(a+1)+1 by omega,pow_succ, Nat.mul_assoc] at pay
  have div := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^(a+1)) pay
  exact small_free h Nat.prime_two (by decide) ((Nat.prime_two.dvd_mul.mp div).resolve_left (by decide))

theorem three {a : ℕ} {P S : Finset ℕ} (h : Model a P) (sub : S⊆P)
    (d : 729∣(2^a+1)*256*(∏q∈S,(q+1))) : False := by
  have pay := payable h sub d
  rw [Nat.mul_comm (2^(a+1)) 243,Nat.mul_assoc] at pay
  change 243*3∣243*(2^(a+1)*(∏p∈P,p)) at pay
  have div := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<243) pay
  have no : ¬3∣2^(a+1) := fun h=> (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  exact small_free h Nat.prime_three (by decide) ((Nat.prime_three.dvd_mul.mp div).resolve_left no)

theorem square {a p : ℕ} {P S : Finset ℕ} (h : Model a P) (pr : p.Prime) (gt : 3<p)
    (sub : S⊆P) (d : p^2∣(2^a+1)*256*(∏q∈S,(q+1))) : False := by
  have pay := payable h sub d
  have c2 : p.Coprime 2 := pr.coprime_iff_not_dvd.mpr fun hd=>by have := Nat.le_of_dvd (by decide : 0<2) hd; omega
  have c3 : p.Coprime 3 := pr.coprime_iff_not_dvd.mpr fun hd=>by have := Nat.le_of_dvd (by decide : 0<3) hd; omega
  have cop : (p^2).Coprime (2^(a+1)*243) := ((c2.pow_right _).mul_right (c3.pow_right 5)).pow_left 2
  have both := cop.dvd_of_dvd_mul_left pay
  have one := (dvd_pow_self p (by decide : 2≠0)).trans both
  obtain ⟨q,m,div⟩ := (pr.prime.dvd_finsetProd_iff _).mp one
  have eq := (Nat.prime_dvd_prime_iff_eq pr (h.primes q m).1).mp div
  subst q
  rw [←mul_prod_erase P (fun x=>x) m,pow_two] at both
  have left := Nat.dvd_of_mul_dvd_mul_left pr.pos both
  obtain ⟨u,mu,du⟩ := (pr.prime.dvd_finsetProd_iff _).mp left
  exact (ne_of_mem_erase mu) ((Nat.prime_dvd_prime_iff_eq pr (h.primes u (mem_of_mem_erase mu)).1).mp du).symm

end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr5 : Nat.Prime 5 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr7 : Nat.Prime 7 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr11 : Nat.Prime 11 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr13 : Nat.Prime 13 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr17 : Nat.Prime 17 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr19 : Nat.Prime 19 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr23 : Nat.Prime 23 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr29 : Nat.Prime 29 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr43 : Nat.Prime 43 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr67 : Nat.Prime 67 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr79 : Nat.Prime 79 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr83 : Nat.Prime 83 := by decide +kernel
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr97 : Nat.Prime 97 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr101 : Nat.Prime 101 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr107 : Nat.Prime 107 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr109 : Nat.Prime 109 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr137 : Nat.Prime 137 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr149 : Nat.Prime 149 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr157 : Nat.Prime 157 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr173 : Nat.Prime 173 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr193 : Nat.Prime 193 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr199 : Nat.Prime 199 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr229 : Nat.Prime 229 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr241 : Nat.Prime 241 := by decide +kernel
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr257 : Nat.Prime 257 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr269 : Nat.Prime 269 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr293 : Nat.Prime 293 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr331 : Nat.Prime 331 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr349 : Nat.Prime 349 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr389 : Nat.Prime 389 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr397 : Nat.Prime 397 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr449 : Nat.Prime 449 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr499 : Nat.Prime 499 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr509 : Nat.Prime 509 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr563 : Nat.Prime 563 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr569 : Nat.Prime 569 := by decide +kernel
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr641 : Nat.Prime 641 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr653 : Nat.Prime 653 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr709 : Nat.Prime 709 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr797 : Nat.Prime 797 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr809 : Nat.Prime 809 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr859 : Nat.Prime 859 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr967 : Nat.Prime 967 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr997 : Nat.Prime 997 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr1013 : Nat.Prime 1013 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr1069 : Nat.Prime 1069 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr1129 : Nat.Prime 1129 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr1217 : Nat.Prime 1217 := by decide +kernel
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr1493 : Nat.Prime 1493 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr2 : Nat.Prime 2 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr61 : Nat.Prime 61 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr1709 : Nat.Prime 1709 := by
  apply Seed257Pratt.verify 1709 3 11 [2,2,7,61] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr7, pr61]

set_option maxHeartbeats 0 in
theorem pr3 : Nat.Prime 3 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr1789 : Nat.Prime 1789 := by
  apply Seed257Pratt.verify 1789 6 11 [2,2,3,149] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr149]

set_option maxHeartbeats 0 in
theorem pr367 : Nat.Prime 367 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr2203 : Nat.Prime 2203 := by
  apply Seed257Pratt.verify 2203 5 12 [2,3,367] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr367]

set_option maxHeartbeats 0 in
theorem pr673 : Nat.Prime 673 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr2693 : Nat.Prime 2693 := by
  apply Seed257Pratt.verify 2693 2 12 [2,2,673] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr673]

set_option maxHeartbeats 0 in
theorem pr3089 : Nat.Prime 3089 := by
  apply Seed257Pratt.verify 3089 3 12 [2,2,2,2,193] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr193]

set_option maxHeartbeats 0 in
theorem pr3389 : Nat.Prime 3389 := by
  apply Seed257Pratt.verify 3389 3 12 [2,2,7,11,11] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr7, pr11]
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr47 : Nat.Prime 47 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr3761 : Nat.Prime 3761 := by
  apply Seed257Pratt.verify 3761 3 12 [2,2,2,2,5,47] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr5, pr47]

set_option maxHeartbeats 0 in
theorem pr191 : Nat.Prime 191 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr3821 : Nat.Prime 3821 := by
  apply Seed257Pratt.verify 3821 3 12 [2,2,5,191] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr5, pr191]

set_option maxHeartbeats 0 in
theorem pr197 : Nat.Prime 197 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr4729 : Nat.Prime 4729 := by
  apply Seed257Pratt.verify 4729 17 13 [2,2,2,3,197] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr197]

set_option maxHeartbeats 0 in
theorem pr5153 : Nat.Prime 5153 := by
  apply Seed257Pratt.verify 5153 5 13 [2,2,2,2,2,7,23] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr7, pr23]

set_option maxHeartbeats 0 in
theorem pr5669 : Nat.Prime 5669 := by
  apply Seed257Pratt.verify 5669 3 13 [2,2,13,109] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr13, pr109]

set_option maxHeartbeats 0 in
theorem pr5801 : Nat.Prime 5801 := by
  apply Seed257Pratt.verify 5801 3 13 [2,2,2,5,5,29] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr5, pr29]

set_option maxHeartbeats 0 in
theorem pr977 : Nat.Prime 977 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr7817 : Nat.Prime 7817 := by
  apply Seed257Pratt.verify 7817 3 13 [2,2,2,977] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr977]

set_option maxHeartbeats 0 in
theorem pr31 : Nat.Prime 31 := by decide +kernel
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr41 : Nat.Prime 41 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr10169 : Nat.Prime 10169 := by
  apply Seed257Pratt.verify 10169 3 14 [2,2,2,31,41] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr31, pr41]

set_option maxHeartbeats 0 in
theorem pr53 : Nat.Prime 53 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr10177 : Nat.Prime 10177 := by
  apply Seed257Pratt.verify 10177 7 14 [2,2,2,2,2,2,3,53] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr53]

set_option maxHeartbeats 0 in
theorem pr13709 : Nat.Prime 13709 := by
  apply Seed257Pratt.verify 13709 2 14 [2,2,23,149] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr23, pr149]

set_option maxHeartbeats 0 in
theorem pr27919 : Nat.Prime 27919 := by
  apply Seed257Pratt.verify 27919 3 15 [2,3,3,3,11,47] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr11, pr47]

set_option maxHeartbeats 0 in
theorem pr1049 : Nat.Prime 1049 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr2099 : Nat.Prime 2099 := by
  apply Seed257Pratt.verify 2099 2 12 [2,1049] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr1049]

set_option maxHeartbeats 0 in
theorem pr29387 : Nat.Prime 29387 := by
  apply Seed257Pratt.verify 29387 2 15 [2,7,2099] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr7, pr2099]

set_option maxHeartbeats 0 in
theorem pr30841 : Nat.Prime 30841 := by
  apply Seed257Pratt.verify 30841 7 15 [2,2,2,3,5,257] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr257]

set_option maxHeartbeats 0 in
theorem pr151 : Nat.Prime 151 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr9967 : Nat.Prime 9967 := by
  apply Seed257Pratt.verify 9967 3 14 [2,3,11,151] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr11, pr151]
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr39869 : Nat.Prime 39869 := by
  apply Seed257Pratt.verify 39869 2 16 [2,2,9967] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr9967]

set_option maxHeartbeats 0 in
theorem pr103 : Nat.Prime 103 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr41201 : Nat.Prime 41201 := by
  apply Seed257Pratt.verify 41201 3 16 [2,2,2,2,5,5,103] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr5, pr103]

set_option maxHeartbeats 0 in
theorem pr49477 : Nat.Prime 49477 := by
  apply Seed257Pratt.verify 49477 11 16 [2,2,3,7,19,31] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr7, pr19, pr31]

set_option maxHeartbeats 0 in
theorem pr55837 : Nat.Prime 55837 := by
  apply Seed257Pratt.verify 55837 5 16 [2,2,3,3,3,11,47] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr11, pr47]

set_option maxHeartbeats 0 in
theorem pr113 : Nat.Prime 113 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr58309 : Nat.Prime 58309 := by
  apply Seed257Pratt.verify 58309 6 16 [2,2,3,43,113] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr43, pr113]

set_option maxHeartbeats 0 in
theorem pr61681 : Nat.Prime 61681 := by
  apply Seed257Pratt.verify 61681 29 16 [2,2,2,2,3,5,257] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr257]

set_option maxHeartbeats 0 in
theorem pr65537 : Nat.Prime 65537 := by
  apply Seed257Pratt.verify 65537 3 17 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2]

set_option maxHeartbeats 0 in
theorem pr137089 : Nat.Prime 137089 := by
  apply Seed257Pratt.verify 137089 11 18 [2,2,2,2,2,2,2,3,3,7,17] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr7, pr17]

set_option maxHeartbeats 0 in
theorem pr59 : Nat.Prime 59 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr167 : Nat.Prime 167 := by decide +kernel
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr157649 : Nat.Prime 157649 := by
  apply Seed257Pratt.verify 157649 3 18 [2,2,2,2,59,167] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr59, pr167]

set_option maxHeartbeats 0 in
theorem pr274177 : Nat.Prime 274177 := by
  apply Seed257Pratt.verify 274177 5 19 [2,2,2,2,2,2,2,2,3,3,7,17] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr7, pr17]

set_option maxHeartbeats 0 in
theorem pr2393 : Nat.Prime 2393 := by
  apply Seed257Pratt.verify 2393 3 12 [2,2,2,13,23] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr13, pr23]

set_option maxHeartbeats 0 in
theorem pr335021 : Nat.Prime 335021 := by
  apply Seed257Pratt.verify 335021 2 19 [2,2,5,7,2393] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr5, pr7, pr2393]

set_option maxHeartbeats 0 in
theorem pr414721 : Nat.Prime 414721 := by
  apply Seed257Pratt.verify 414721 13 19 [2,2,2,2,2,2,2,2,2,2,3,3,3,3,5] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5]

set_option maxHeartbeats 0 in
theorem pr73 : Nat.Prime 73 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr843589 : Nat.Prime 843589 := by
  apply Seed257Pratt.verify 843589 6 20 [2,2,3,3,3,73,107] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr73, pr107]

set_option maxHeartbeats 0 in
theorem pr858001 : Nat.Prime 858001 := by
  apply Seed257Pratt.verify 858001 17 20 [2,2,2,2,3,5,5,5,11,13] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr11, pr13]

set_option maxHeartbeats 0 in
theorem pr317 : Nat.Prime 317 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr934517 : Nat.Prime 934517 := by
  apply Seed257Pratt.verify 934517 2 20 [2,2,11,67,317] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr11, pr67, pr317]

set_option maxHeartbeats 0 in
theorem pr139 : Nat.Prime 139 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr1408349 : Nat.Prime 1408349 := by
  apply Seed257Pratt.verify 1408349 3 21 [2,2,17,139,149] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr17, pr139, pr149]
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr2787601 : Nat.Prime 2787601 := by
  apply Seed257Pratt.verify 2787601 7 22 [2,2,2,2,3,5,5,23,101] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr23, pr101]

set_option maxHeartbeats 0 in
theorem pr727 : Nat.Prime 727 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr17449 : Nat.Prime 17449 := by
  apply Seed257Pratt.verify 17449 14 15 [2,2,2,3,727] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr727]

set_option maxHeartbeats 0 in
theorem pr3350209 : Nat.Prime 3350209 := by
  apply Seed257Pratt.verify 3350209 13 22 [2,2,2,2,2,2,3,17449] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr17449]

set_option maxHeartbeats 0 in
theorem pr6700417 : Nat.Prime 6700417 := by
  apply Seed257Pratt.verify 6700417 5 23 [2,2,2,2,2,2,2,3,17449] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr17449]

set_option maxHeartbeats 0 in
theorem pr75641 : Nat.Prime 75641 := by
  apply Seed257Pratt.verify 75641 3 17 [2,2,2,5,31,61] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr5, pr31, pr61]

set_option maxHeartbeats 0 in
theorem pr10589741 : Nat.Prime 10589741 := by
  apply Seed257Pratt.verify 10589741 2 24 [2,2,5,7,75641] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr5, pr7, pr75641]

set_option maxHeartbeats 0 in
theorem pr503 : Nat.Prime 503 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr6037 : Nat.Prime 6037 := by
  apply Seed257Pratt.verify 6037 5 13 [2,2,3,503] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr503]

set_option maxHeartbeats 0 in
theorem pr15358129 : Nat.Prime 15358129 := by
  apply Seed257Pratt.verify 15358129 7 24 [2,2,2,2,3,53,6037] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr53, pr6037]

set_option maxHeartbeats 0 in
theorem pr15790321 : Nat.Prime 15790321 := by
  apply Seed257Pratt.verify 15790321 19 24 [2,2,2,2,3,3,5,7,13,241] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr7, pr13, pr241]

set_option maxHeartbeats 0 in
theorem pr131 : Nat.Prime 131 := by decide +kernel
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr17325013 : Nat.Prime 17325013 := by
  apply Seed257Pratt.verify 17325013 7 25 [2,2,3,103,107,131] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr103, pr107, pr131]

set_option maxHeartbeats 0 in
theorem pr179 : Nat.Prime 179 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr1481 : Nat.Prime 1481 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr8887 : Nat.Prime 8887 := by
  apply Seed257Pratt.verify 8887 3 14 [2,3,1481] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr1481]

set_option maxHeartbeats 0 in
theorem pr31815461 : Nat.Prime 31815461 := by
  apply Seed257Pratt.verify 31815461 7 25 [2,2,5,179,8887] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr5, pr179, pr8887]

set_option maxHeartbeats 0 in
theorem pr16943 : Nat.Prime 16943 := by
  apply Seed257Pratt.verify 16943 5 15 [2,43,197] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr43, pr197]

set_option maxHeartbeats 0 in
theorem pr1016581 : Nat.Prime 1016581 := by
  apply Seed257Pratt.verify 1016581 2 20 [2,2,3,5,16943] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr16943]

set_option maxHeartbeats 0 in
theorem pr48795889 : Nat.Prime 48795889 := by
  apply Seed257Pratt.verify 48795889 17 26 [2,2,2,2,3,1016581] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr1016581]

set_option maxHeartbeats 0 in
theorem pr1361 : Nat.Prime 1361 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr10889 : Nat.Prime 10889 := by
  apply Seed257Pratt.verify 10889 3 14 [2,2,2,1361] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr1361]

set_option maxHeartbeats 0 in
theorem pr52811651 : Nat.Prime 52811651 := by
  apply Seed257Pratt.verify 52811651 2 26 [2,5,5,97,10889] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr5, pr97, pr10889]

set_option maxHeartbeats 0 in
theorem pr1559 : Nat.Prime 1559 := by
  apply Seed257Pratt.verify 1559 19 11 [2,19,41] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr19, pr41]
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr3119 : Nat.Prime 3119 := by
  apply Seed257Pratt.verify 3119 7 12 [2,1559] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr1559]

set_option maxHeartbeats 0 in
theorem pr75005713 : Nat.Prime 75005713 := by
  apply Seed257Pratt.verify 75005713 5 27 [2,2,2,2,3,3,167,3119] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr167, pr3119]

set_option maxHeartbeats 0 in
theorem pr97591777 : Nat.Prime 97591777 := by
  apply Seed257Pratt.verify 97591777 7 27 [2,2,2,2,2,3,1016581] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr1016581]

set_option maxHeartbeats 0 in
theorem pr8191 : Nat.Prime 8191 := by
  apply Seed257Pratt.verify 8191 17 13 [2,3,3,5,7,13] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr7, pr13]

set_option maxHeartbeats 0 in
theorem pr107367629 : Nat.Prime 107367629 := by
  apply Seed257Pratt.verify 107367629 3 27 [2,2,29,113,8191] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr29, pr113, pr8191]

set_option maxHeartbeats 0 in
theorem pr281 : Nat.Prime 281 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr119782433 : Nat.Prime 119782433 := by
  apply Seed257Pratt.verify 119782433 3 27 [2,2,2,2,2,7,11,173,281] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr7, pr11, pr173, pr281]

set_option maxHeartbeats 0 in
theorem pr408913 : Nat.Prime 408913 := by
  apply Seed257Pratt.verify 408913 11 19 [2,2,2,2,3,7,1217] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr7, pr1217]

set_option maxHeartbeats 0 in
theorem pr642811237 : Nat.Prime 642811237 := by
  apply Seed257Pratt.verify 642811237 5 30 [2,2,3,131,408913] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr131, pr408913]

set_option maxHeartbeats 0 in
theorem pr2139127681 : Nat.Prime 2139127681 := by
  apply Seed257Pratt.verify 2139127681 14 31 [2,2,2,2,2,2,2,3,5,17,65537] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr17, pr65537]

set_option maxHeartbeats 0 in
theorem pr719 : Nat.Prime 719 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr2790467761 : Nat.Prime 2790467761 := by
  apply Seed257Pratt.verify 2790467761 41 32 [2,2,2,2,3,5,103,157,719] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr103, pr157, pr719]
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr239 : Nat.Prime 239 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr1913 : Nat.Prime 1913 := by
  apply Seed257Pratt.verify 1913 3 11 [2,2,2,239] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr239]

set_option maxHeartbeats 0 in
theorem pr1451 : Nat.Prime 1451 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr8707 : Nat.Prime 8707 := by
  apply Seed257Pratt.verify 8707 5 14 [2,3,1451] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr1451]

set_option maxHeartbeats 0 in
theorem pr2931542417 : Nat.Prime 2931542417 := by
  apply Seed257Pratt.verify 2931542417 3 32 [2,2,2,2,11,1913,8707] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr11, pr1913, pr8707]

set_option maxHeartbeats 0 in
theorem pr4278255361 : Nat.Prime 4278255361 := by
  apply Seed257Pratt.verify 4278255361 23 32 [2,2,2,2,2,2,2,2,3,5,17,65537] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr17, pr65537]

set_option maxHeartbeats 0 in
theorem pr13625405957 : Nat.Prime 13625405957 := by
  apply Seed257Pratt.verify 13625405957 3 34 [2,2,17,59,67,173,293] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr17, pr59, pr67, pr173, pr293]

set_option maxHeartbeats 0 in
theorem pr181 : Nat.Prime 181 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr1470213697 : Nat.Prime 1470213697 := by
  apply Seed257Pratt.verify 1470213697 10 31 [2,2,2,2,2,2,3,7,29,67,563] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr7, pr29, pr67, pr563]

set_option maxHeartbeats 0 in
theorem pr14369868674479 : Nat.Prime 14369868674479 := by
  apply Seed257Pratt.verify 14369868674479 13 44 [2,3,3,3,181,1470213697] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr181, pr1470213697]

set_option maxHeartbeats 0 in
theorem pr577 : Nat.Prime 577 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr2309 : Nat.Prime 2309 := by
  apply Seed257Pratt.verify 2309 2 12 [2,2,577] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr577]
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr1861 : Nat.Prime 1861 := by
  apply Seed257Pratt.verify 1861 2 11 [2,2,3,5,31] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr31]

set_option maxHeartbeats 0 in
theorem pr85607 : Nat.Prime 85607 := by
  apply Seed257Pratt.verify 85607 5 17 [2,23,1861] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr23, pr1861]

set_option maxHeartbeats 0 in
theorem pr684857 : Nat.Prime 684857 := by
  apply Seed257Pratt.verify 684857 3 20 [2,2,2,85607] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr85607]

set_option maxHeartbeats 0 in
theorem pr24517014940753 : Nat.Prime 24517014940753 := by
  apply Seed257Pratt.verify 24517014940753 15 45 [2,2,2,2,3,17,19,2309,684857] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr17, pr19, pr2309, pr684857]

set_option maxHeartbeats 0 in
theorem pr28739737348957 : Nat.Prime 28739737348957 := by
  apply Seed257Pratt.verify 28739737348957 5 45 [2,2,3,3,3,181,1470213697] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr181, pr1470213697]

set_option maxHeartbeats 0 in
theorem pr12503 : Nat.Prime 12503 := by
  apply Seed257Pratt.verify 12503 5 14 [2,7,19,47] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr7, pr19, pr47]

set_option maxHeartbeats 0 in
theorem pr36558773 : Nat.Prime 36558773 := by
  apply Seed257Pratt.verify 36558773 2 26 [2,2,17,43,12503] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr17, pr43, pr12503]

set_option maxHeartbeats 0 in
theorem pr5233 : Nat.Prime 5233 := by
  apply Seed257Pratt.verify 5233 10 13 [2,2,2,2,3,109] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr109]

set_option maxHeartbeats 0 in
theorem pr916978591 : Nat.Prime 916978591 := by
  apply Seed257Pratt.verify 916978591 11 30 [2,3,3,3,5,11,59,5233] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr11, pr59, pr5233]

set_option maxHeartbeats 0 in
theorem pr381364611866507317969 : Nat.Prime 381364611866507317969 := by
  apply Seed257Pratt.verify 381364611866507317969 11 69 [2,2,2,2,3,3,79,36558773,916978591] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr79, pr36558773, pr916978591]

set_option maxHeartbeats 0 in
theorem pr89 : Nat.Prime 89 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr353 : Nat.Prime 353 := by decide +kernel
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr683 : Nat.Prime 683 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr2113 : Nat.Prime 2113 := by
  apply Seed257Pratt.verify 2113 5 12 [2,2,2,2,2,2,3,11] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr11]

set_option maxHeartbeats 0 in
theorem pr291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  apply Seed257Pratt.verify 291280009243618888211558641 17 88 [2,2,2,2,3,5,23,89,353,397,683,2113,2931542417] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr23, pr89, pr353, pr397, pr683, pr2113, pr2931542417]

set_option maxHeartbeats 0 in
theorem pr829 : Nat.Prime 829 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr174091 : Nat.Prime 174091 := by
  apply Seed257Pratt.verify 174091 3 18 [2,3,5,7,829] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr7, pr829]

set_option maxHeartbeats 0 in
theorem pr647 : Nat.Prime 647 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr38821 : Nat.Prime 38821 := by
  apply Seed257Pratt.verify 38821 2 16 [2,2,3,5,647] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr647]

set_option maxHeartbeats 0 in
theorem pr8540621 : Nat.Prime 8540621 := by
  apply Seed257Pratt.verify 8540621 2 24 [2,2,5,11,38821] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr5, pr11, pr38821]

set_option maxHeartbeats 0 in
theorem pr67964863 : Nat.Prime 67964863 := by
  apply Seed257Pratt.verify 67964863 3 27 [2,3,7,7,19,23,23,23] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr7, pr19, pr23]

set_option maxHeartbeats 0 in
theorem pr1448184834215099 : Nat.Prime 1448184834215099 := by
  apply Seed257Pratt.verify 1448184834215099 2 51 [2,7,7,7,89,349,67964863] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr7, pr89, pr349, pr67964863]

set_option maxHeartbeats 0 in
theorem pr921525707911840587390617330886362701 : Nat.Prime 921525707911840587390617330886362701 := by
  apply Seed257Pratt.verify 921525707911840587390617330886362701 6 120 [2,2,3,3,3,5,5,13,89,137,174091,8540621,1448184834215099] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr13, pr89, pr137, pr174091, pr8540621, pr1448184834215099]

set_option maxHeartbeats 0 in
theorem pr601 : Nat.Prime 601 := by decide +kernel
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
set_option maxHeartbeats 0 in
theorem pr1801 : Nat.Prime 1801 := by
  apply Seed257Pratt.verify 1801 11 11 [2,2,2,3,3,5,5] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5]

set_option maxHeartbeats 0 in
theorem pr100801 : Nat.Prime 100801 := by
  apply Seed257Pratt.verify 100801 11 17 [2,2,2,2,2,2,3,3,5,5,7] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr7]

set_option maxHeartbeats 0 in
theorem pr37 : Nat.Prime 37 := by decide +kernel

set_option maxHeartbeats 0 in
theorem pr10567201 : Nat.Prime 10567201 := by
  apply Seed257Pratt.verify 10567201 11 24 [2,2,2,2,2,3,5,5,7,17,37] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr3, pr5, pr7, pr17, pr37]

set_option maxHeartbeats 0 in
theorem pr2854495385411919762116496381035264358442074113 : Nat.Prime 2854495385411919762116496381035264358442074113 := by
  apply Seed257Pratt.verify 2854495385411919762116496381035264358442074113 3 151 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,7,31,151,601,1801,100801,10567201] (by decide) (by decide) ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp [pr2, pr7, pr31, pr151, pr601, pr1801, pr100801, pr10567201]
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
theorem no0 : ¬Possible 0 := by
  rintro ⟨P,h⟩
  exact two h (empty_subset P) (by decide +kernel)

theorem no2 : ¬Possible 2 := by
  rintro ⟨P,h⟩
  exact two h (empty_subset P) (by decide +kernel)

theorem no4 : ¬Possible 4 := by
  rintro ⟨P,h⟩
  exact two h (empty_subset P) (by decide +kernel)

theorem no6 : ¬Possible 6 := by
  rintro ⟨P,h⟩
  exact two h (empty_subset P) (by decide +kernel)

theorem no8 : ¬Possible 8 := by
  rintro ⟨P,h⟩
  have m257 : 257∈P := root h pr257 (by decide) (by decide +kernel)
  have m43 : 43∈P := pred_mem h m257 pr43 (by decide) (by decide +kernel)
  have sub : ({43}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m43
  exact two h sub (by decide +kernel)

theorem no10 : ¬Possible 10 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no12 : ¬Possible 12 := by
  rintro ⟨P,h⟩
  have m241 : 241∈P := root h pr241 (by decide) (by decide +kernel)
  have sub : ({241}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m241
  exact square h pr11 (by decide) sub (by decide +kernel)

theorem no14 : ¬Possible 14 := by
  rintro ⟨P,h⟩
  have m29 : 29∈P := root h pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no16 : ¬Possible 16 := by
  rintro ⟨P,h⟩
  have m65537 : 65537∈P := root h pr65537 (by decide) (by decide +kernel)
  have m331 : 331∈P := pred_mem h m65537 pr331 (by decide) (by decide +kernel)
  have m83 : 83∈P := pred_mem h m331 pr83 (by decide) (by decide +kernel)
  have m11 : 11∈P := pred_mem h m65537 pr11 (by decide) (by decide +kernel)
  have m7 : 7∈P := pred_mem h m83 pr7 (by decide) (by decide +kernel)
  have sub : ({7,11,83,331,65537}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m7,m11,m83,m331,m65537⟩
  exact two h sub (by decide +kernel)

theorem no18 : ¬Possible 18 := by
  rintro ⟨P,h⟩
  have m109 : 109∈P := root h pr109 (by decide) (by decide +kernel)
  have sub : ({109}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m109
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no20 : ¬Possible 20 := by
  rintro ⟨P,h⟩
  have m61681 : 61681∈P := root h pr61681 (by decide) (by decide +kernel)
  have m30841 : 30841∈P := pred_mem h m61681 pr30841 (by decide) (by decide +kernel)
  have m2203 : 2203∈P := pred_mem h m30841 pr2203 (by decide) (by decide +kernel)
  have m29 : 29∈P := pred_mem h m2203 pr29 (by decide) (by decide +kernel)
  have m19 : 19∈P := pred_mem h m2203 pr19 (by decide) (by decide +kernel)
  have sub : ({19,29}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m19,m29⟩
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no22 : ¬Possible 22 := by
  rintro ⟨P,h⟩
  have m397 : 397∈P := root h pr397 (by decide) (by decide +kernel)
  have m199 : 199∈P := pred_mem h m397 pr199 (by decide) (by decide +kernel)
  have sub : ({199}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m199
  exact square h pr5 (by decide) sub (by decide +kernel)
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
theorem no24 : ¬Possible 24 := by
  rintro ⟨P,h⟩
  have m97 : 97∈P := root h pr97 (by decide) (by decide +kernel)
  have sub : ({97}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m97
  exact square h pr7 (by decide) sub (by decide +kernel)

theorem no26 : ¬Possible 26 := by
  rintro ⟨P,h⟩
  have m157 : 157∈P := root h pr157 (by decide) (by decide +kernel)
  have m79 : 79∈P := pred_mem h m157 pr79 (by decide) (by decide +kernel)
  have sub : ({79}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m79
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no28 : ¬Possible 28 := by
  rintro ⟨P,h⟩
  have m15790321 : 15790321∈P := root h pr15790321 (by decide) (by decide +kernel)
  have m5801 : 5801∈P := pred_mem h m15790321 pr5801 (by decide) (by decide +kernel)
  have m967 : 967∈P := pred_mem h m5801 pr967 (by decide) (by decide +kernel)
  have sub : ({967}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m967
  exact square h pr11 (by decide) sub (by decide +kernel)

theorem no30 : ¬Possible 30 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no32 : ¬Possible 32 := by
  rintro ⟨P,h⟩
  have m6700417 : 6700417∈P := root h pr6700417 (by decide) (by decide +kernel)
  have m3350209 : 3350209∈P := pred_mem h m6700417 pr3350209 (by decide) (by decide +kernel)
  have m335021 : 335021∈P := pred_mem h m3350209 pr335021 (by decide) (by decide +kernel)
  have m641 : 641∈P := root h pr641 (by decide) (by decide +kernel)
  have m107 : 107∈P := pred_mem h m641 pr107 (by decide) (by decide +kernel)
  have m5 : 5∈P := pred_mem h m3350209 pr5 (by decide) (by decide +kernel)
  have sub : ({5,107,641,335021}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m5,m107,m641,m335021⟩
  exact three h sub (by decide +kernel)

theorem no34 : ¬Possible 34 := by
  rintro ⟨P,h⟩
  have m137 : 137∈P := root h pr137 (by decide) (by decide +kernel)
  exact (h.primes 137 m137).2.2 (by decide)

theorem no36 : ¬Possible 36 := by
  rintro ⟨P,h⟩
  have m241 : 241∈P := root h pr241 (by decide) (by decide +kernel)
  have sub : ({241}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m241
  exact square h pr11 (by decide) sub (by decide +kernel)

theorem no38 : ¬Possible 38 := by
  rintro ⟨P,h⟩
  have m229 : 229∈P := root h pr229 (by decide) (by decide +kernel)
  have sub : ({229}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m229
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no40 : ¬Possible 40 := by
  rintro ⟨P,h⟩
  have m4278255361 : 4278255361∈P := root h pr4278255361 (by decide) (by decide +kernel)
  have m2139127681 : 2139127681∈P := pred_mem h m4278255361 pr2139127681 (by decide) (by decide +kernel)
  have m10589741 : 10589741∈P := pred_mem h m2139127681 pr10589741 (by decide) (by decide +kernel)
  have m101 : 101∈P := pred_mem h m2139127681 pr101 (by decide) (by decide +kernel)
  have sub : ({101,10589741}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m101,m10589741⟩
  exact square h pr17 (by decide) sub (by decide +kernel)

theorem no42 : ¬Possible 42 := by
  rintro ⟨P,h⟩
  have m29 : 29∈P := root h pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no44 : ¬Possible 44 := by
  rintro ⟨P,h⟩
  have m2931542417 : 2931542417∈P := root h pr2931542417 (by decide) (by decide +kernel)
  have m23 : 23∈P := pred_mem h m2931542417 pr23 (by decide) (by decide +kernel)
  exact (h.primes 23 m23).2.2 (by decide)

theorem no46 : ¬Possible 46 := by
  rintro ⟨P,h⟩
  have m1013 : 1013∈P := root h pr1013 (by decide) (by decide +kernel)
  have sub : ({1013}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m1013
  exact square h pr13 (by decide) sub (by decide +kernel)
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
theorem no48 : ¬Possible 48 := by
  rintro ⟨P,h⟩
  have m193 : 193∈P := root h pr193 (by decide) (by decide +kernel)
  have m97 : 97∈P := pred_mem h m193 pr97 (by decide) (by decide +kernel)
  have sub : ({97}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m97
  exact square h pr7 (by decide) sub (by decide +kernel)

theorem no50 : ¬Possible 50 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no52 : ¬Possible 52 := by
  rintro ⟨P,h⟩
  have m858001 : 858001∈P := root h pr858001 (by decide) (by decide +kernel)
  have m67 : 67∈P := pred_mem h m858001 pr67 (by decide) (by decide +kernel)
  have sub : ({67}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m67
  exact square h pr17 (by decide) sub (by decide +kernel)

theorem no54 : ¬Possible 54 := by
  rintro ⟨P,h⟩
  have m109 : 109∈P := root h pr109 (by decide) (by decide +kernel)
  have sub : ({109}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m109
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no56 : ¬Possible 56 := by
  rintro ⟨P,h⟩
  have m5153 : 5153∈P := root h pr5153 (by decide) (by decide +kernel)
  have m859 : 859∈P := pred_mem h m5153 pr859 (by decide) (by decide +kernel)
  have m257 : 257∈P := root h pr257 (by decide) (by decide +kernel)
  have sub : ({257,859}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m257,m859⟩
  exact square h pr43 (by decide) sub (by decide +kernel)

theorem no58 : ¬Possible 58 := by
  rintro ⟨P,h⟩
  have m107367629 : 107367629∈P := root h pr107367629 (by decide) (by decide +kernel)
  have sub : ({107367629}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m107367629
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no60 : ¬Possible 60 := by
  rintro ⟨P,h⟩
  have m241 : 241∈P := root h pr241 (by decide) (by decide +kernel)
  have sub : ({241}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m241
  exact square h pr11 (by decide) sub (by decide +kernel)

theorem no62 : ¬Possible 62 := by
  rintro ⟨P,h⟩
  have m49477 : 49477∈P := root h pr49477 (by decide) (by decide +kernel)
  have m173 : 173∈P := pred_mem h m49477 pr173 (by decide) (by decide +kernel)
  have m29 : 29∈P := pred_mem h m173 pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no64 : ¬Possible 64 := by
  rintro ⟨P,h⟩
  have m274177 : 274177∈P := root h pr274177 (by decide) (by decide +kernel)
  have m137089 : 137089∈P := pred_mem h m274177 pr137089 (by decide) (by decide +kernel)
  have m13709 : 13709∈P := pred_mem h m137089 pr13709 (by decide) (by decide +kernel)
  have sub : ({13709,137089}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m13709,m137089⟩
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no66 : ¬Possible 66 := by
  rintro ⟨P,h⟩
  have m397 : 397∈P := root h pr397 (by decide) (by decide +kernel)
  have m199 : 199∈P := pred_mem h m397 pr199 (by decide) (by decide +kernel)
  have sub : ({199}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m199
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no68 : ¬Possible 68 := by
  rintro ⟨P,h⟩
  exact square h pr17 (by decide) (empty_subset P) (by decide +kernel)

theorem no70 : ¬Possible 70 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
theorem no72 : ¬Possible 72 := by
  rintro ⟨P,h⟩
  have m97 : 97∈P := root h pr97 (by decide) (by decide +kernel)
  have sub : ({97}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m97
  exact square h pr7 (by decide) sub (by decide +kernel)

theorem no74 : ¬Possible 74 := by
  rintro ⟨P,h⟩
  have m149 : 149∈P := root h pr149 (by decide) (by decide +kernel)
  have sub : ({149}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m149
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no76 : ¬Possible 76 := by
  rintro ⟨P,h⟩
  have m24517014940753 : 24517014940753∈P := root h pr24517014940753 (by decide) (by decide +kernel)
  have m1217 : 1217∈P := root h pr1217 (by decide) (by decide +kernel)
  have sub : ({1217,24517014940753}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m1217,m24517014940753⟩
  exact square h pr7 (by decide) sub (by decide +kernel)

theorem no78 : ¬Possible 78 := by
  rintro ⟨P,h⟩
  exact square h pr13 (by decide) (empty_subset P) (by decide +kernel)

theorem no80 : ¬Possible 80 := by
  rintro ⟨P,h⟩
  have m414721 : 414721∈P := root h pr414721 (by decide) (by decide +kernel)
  have m2693 : 2693∈P := pred_mem h m414721 pr2693 (by decide) (by decide +kernel)
  have m449 : 449∈P := pred_mem h m2693 pr449 (by decide) (by decide +kernel)
  have sub : ({449}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m449
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no82 : ¬Possible 82 := by
  rintro ⟨P,h⟩
  have m10169 : 10169∈P := root h pr10169 (by decide) (by decide +kernel)
  have sub : ({10169}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m10169
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no84 : ¬Possible 84 := by
  rintro ⟨P,h⟩
  have m241 : 241∈P := root h pr241 (by decide) (by decide +kernel)
  have sub : ({241}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m241
  exact square h pr11 (by decide) sub (by decide +kernel)

theorem no86 : ¬Possible 86 := by
  rintro ⟨P,h⟩
  have m173 : 173∈P := root h pr173 (by decide) (by decide +kernel)
  have m29 : 29∈P := pred_mem h m173 pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no88 : ¬Possible 88 := by
  rintro ⟨P,h⟩
  have m119782433 : 119782433∈P := root h pr119782433 (by decide) (by decide +kernel)
  have m257 : 257∈P := root h pr257 (by decide) (by decide +kernel)
  have sub : ({257,119782433}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m257,m119782433⟩
  exact square h pr43 (by decide) sub (by decide +kernel)

theorem no90 : ¬Possible 90 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no92 : ¬Possible 92 := by
  rintro ⟨P,h⟩
  have m291280009243618888211558641 : 291280009243618888211558641∈P := root h pr291280009243618888211558641 (by decide) (by decide +kernel)
  have m97591777 : 97591777∈P := pred_mem h m291280009243618888211558641 pr97591777 (by decide) (by decide +kernel)
  have m48795889 : 48795889∈P := pred_mem h m97591777 pr48795889 (by decide) (by decide +kernel)
  have sub : ({48795889,291280009243618888211558641}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m48795889,m291280009243618888211558641⟩
  exact square h pr11 (by decide) sub (by decide +kernel)

theorem no94 : ¬Possible 94 := by
  rintro ⟨P,h⟩
  have m3761 : 3761∈P := root h pr3761 (by decide) (by decide +kernel)
  have m19 : 19∈P := pred_mem h m3761 pr19 (by decide) (by decide +kernel)
  have sub : ({19}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m19
  exact square h pr5 (by decide) sub (by decide +kernel)
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
theorem no96 : ¬Possible 96 := by
  rintro ⟨P,h⟩
  have m6700417 : 6700417∈P := root h pr6700417 (by decide) (by decide +kernel)
  have m3350209 : 3350209∈P := pred_mem h m6700417 pr3350209 (by decide) (by decide +kernel)
  have m335021 : 335021∈P := pred_mem h m3350209 pr335021 (by decide) (by decide +kernel)
  have m55837 : 55837∈P := pred_mem h m335021 pr55837 (by decide) (by decide +kernel)
  have m27919 : 27919∈P := pred_mem h m55837 pr27919 (by decide) (by decide +kernel)
  have sub : ({27919,3350209}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m27919,m3350209⟩
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no98 : ¬Possible 98 := by
  rintro ⟨P,h⟩
  have m29 : 29∈P := root h pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no100 : ¬Possible 100 := by
  rintro ⟨P,h⟩
  have m2787601 : 2787601∈P := root h pr2787601 (by decide) (by decide +kernel)
  have m67 : 67∈P := pred_mem h m2787601 pr67 (by decide) (by decide +kernel)
  have sub : ({67}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m67
  exact square h pr17 (by decide) sub (by decide +kernel)

theorem no102 : ¬Possible 102 := by
  rintro ⟨P,h⟩
  have m137 : 137∈P := root h pr137 (by decide) (by decide +kernel)
  exact (h.primes 137 m137).2.2 (by decide)

theorem no106 : ¬Possible 106 := by
  rintro ⟨P,h⟩
  have m15358129 : 15358129∈P := root h pr15358129 (by decide) (by decide +kernel)
  have sub : ({15358129}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m15358129
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no110 : ¬Possible 110 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no114 : ¬Possible 114 := by
  rintro ⟨P,h⟩
  have m229 : 229∈P := root h pr229 (by decide) (by decide +kernel)
  have sub : ({229}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m229
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no118 : ¬Possible 118 := by
  rintro ⟨P,h⟩
  have m157649 : 157649∈P := root h pr157649 (by decide) (by decide +kernel)
  have sub : ({157649}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m157649
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no122 : ¬Possible 122 := by
  rintro ⟨P,h⟩
  have m1709 : 1709∈P := root h pr1709 (by decide) (by decide +kernel)
  have sub : ({1709}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m1709
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no126 : ¬Possible 126 := by
  rintro ⟨P,h⟩
  have m29 : 29∈P := root h pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no130 : ¬Possible 130 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no134 : ¬Possible 134 := by
  rintro ⟨P,h⟩
  have m269 : 269∈P := root h pr269 (by decide) (by decide +kernel)
  have sub : ({269}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m269
  exact square h pr5 (by decide) sub (by decide +kernel)
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
theorem no138 : ¬Possible 138 := by
  rintro ⟨P,h⟩
  have m1013 : 1013∈P := root h pr1013 (by decide) (by decide +kernel)
  have sub : ({1013}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m1013
  exact square h pr13 (by decide) sub (by decide +kernel)

theorem no142 : ¬Possible 142 := by
  rintro ⟨P,h⟩
  have m569 : 569∈P := root h pr569 (by decide) (by decide +kernel)
  have sub : ({569}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m569
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no146 : ¬Possible 146 := by
  rintro ⟨P,h⟩
  have m293 : 293∈P := root h pr293 (by decide) (by decide +kernel)
  have sub : ({293}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m293
  exact square h pr7 (by decide) sub (by decide +kernel)

theorem no150 : ¬Possible 150 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no154 : ¬Possible 154 := by
  rintro ⟨P,h⟩
  have m29 : 29∈P := root h pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no158 : ¬Possible 158 := by
  rintro ⟨P,h⟩
  have m381364611866507317969 : 381364611866507317969∈P := root h pr381364611866507317969 (by decide) (by decide +kernel)
  have sub : ({381364611866507317969}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m381364611866507317969
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no162 : ¬Possible 162 := by
  rintro ⟨P,h⟩
  have m109 : 109∈P := root h pr109 (by decide) (by decide +kernel)
  have sub : ({109}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m109
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no166 : ¬Possible 166 := by
  rintro ⟨P,h⟩
  have m997 : 997∈P := root h pr997 (by decide) (by decide +kernel)
  have m499 : 499∈P := pred_mem h m997 pr499 (by decide) (by decide +kernel)
  have sub : ({499}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m499
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no170 : ¬Possible 170 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no174 : ¬Possible 174 := by
  rintro ⟨P,h⟩
  have m349 : 349∈P := root h pr349 (by decide) (by decide +kernel)
  have sub : ({349}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m349
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no178 : ¬Possible 178 := by
  rintro ⟨P,h⟩
  have m1069 : 1069∈P := root h pr1069 (by decide) (by decide +kernel)
  have sub : ({1069}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m1069
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no182 : ¬Possible 182 := by
  rintro ⟨P,h⟩
  have m29 : 29∈P := root h pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
theorem no186 : ¬Possible 186 := by
  rintro ⟨P,h⟩
  have m49477 : 49477∈P := root h pr49477 (by decide) (by decide +kernel)
  have sub : ({49477}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m49477
  exact square h pr13 (by decide) sub (by decide +kernel)

theorem no190 : ¬Possible 190 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no194 : ¬Possible 194 := by
  rintro ⟨P,h⟩
  have m389 : 389∈P := root h pr389 (by decide) (by decide +kernel)
  have sub : ({389}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m389
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no198 : ¬Possible 198 := by
  rintro ⟨P,h⟩
  have m109 : 109∈P := root h pr109 (by decide) (by decide +kernel)
  have sub : ({109}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m109
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no202 : ¬Possible 202 := by
  rintro ⟨P,h⟩
  have m809 : 809∈P := root h pr809 (by decide) (by decide +kernel)
  have sub : ({809}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m809
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no206 : ¬Possible 206 := by
  rintro ⟨P,h⟩
  have m17325013 : 17325013∈P := root h pr17325013 (by decide) (by decide +kernel)
  have m41201 : 41201∈P := root h pr41201 (by decide) (by decide +kernel)
  have sub : ({41201,17325013}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m41201,m17325013⟩
  exact square h pr7 (by decide) sub (by decide +kernel)

theorem no210 : ¬Possible 210 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no214 : ¬Possible 214 := by
  rintro ⟨P,h⟩
  have m843589 : 843589∈P := root h pr843589 (by decide) (by decide +kernel)
  have sub : ({843589}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m843589
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no218 : ¬Possible 218 := by
  rintro ⟨P,h⟩
  have m5669 : 5669∈P := root h pr5669 (by decide) (by decide +kernel)
  have sub : ({5669}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m5669
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no222 : ¬Possible 222 := by
  rintro ⟨P,h⟩
  have m149 : 149∈P := root h pr149 (by decide) (by decide +kernel)
  have sub : ({149}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m149
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no226 : ¬Possible 226 := by
  rintro ⟨P,h⟩
  have m58309 : 58309∈P := root h pr58309 (by decide) (by decide +kernel)
  have sub : ({58309}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m58309
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no230 : ¬Possible 230 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
theorem no234 : ¬Possible 234 := by
  rintro ⟨P,h⟩
  exact square h pr13 (by decide) (empty_subset P) (by decide +kernel)

theorem no238 : ¬Possible 238 := by
  rintro ⟨P,h⟩
  have m29 : 29∈P := root h pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no242 : ¬Possible 242 := by
  rintro ⟨P,h⟩
  have m3389 : 3389∈P := root h pr3389 (by decide) (by decide +kernel)
  have sub : ({3389}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m3389
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no246 : ¬Possible 246 := by
  rintro ⟨P,h⟩
  have m10169 : 10169∈P := root h pr10169 (by decide) (by decide +kernel)
  have sub : ({10169}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m10169
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no250 : ¬Possible 250 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no254 : ¬Possible 254 := by
  rintro ⟨P,h⟩
  have m509 : 509∈P := root h pr509 (by decide) (by decide +kernel)
  have sub : ({509}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m509
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no258 : ¬Possible 258 := by
  rintro ⟨P,h⟩
  have m173 : 173∈P := root h pr173 (by decide) (by decide +kernel)
  have m29 : 29∈P := pred_mem h m173 pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no262 : ¬Possible 262 := by
  rintro ⟨P,h⟩
  have m642811237 : 642811237∈P := root h pr642811237 (by decide) (by decide +kernel)
  have m29387 : 29387∈P := pred_mem h m642811237 pr29387 (by decide) (by decide +kernel)
  have m79 : 79∈P := pred_mem h m29387 pr79 (by decide) (by decide +kernel)
  have sub : ({79}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m79
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no266 : ¬Possible 266 := by
  rintro ⟨P,h⟩
  have m29 : 29∈P := root h pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no270 : ¬Possible 270 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no274 : ¬Possible 274 := by
  rintro ⟨P,h⟩
  have m921525707911840587390617330886362701 : 921525707911840587390617330886362701∈P := root h pr921525707911840587390617330886362701 (by decide) (by decide +kernel)
  have m509 : 509∈P := pred_mem h m921525707911840587390617330886362701 pr509 (by decide) (by decide +kernel)
  have sub : ({509}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m509
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no278 : ¬Possible 278 := by
  rintro ⟨P,h⟩
  have m1408349 : 1408349∈P := root h pr1408349 (by decide) (by decide +kernel)
  have sub : ({1408349}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m1408349
  exact square h pr5 (by decide) sub (by decide +kernel)
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
theorem no282 : ¬Possible 282 := by
  rintro ⟨P,h⟩
  have m1129 : 1129∈P := root h pr1129 (by decide) (by decide +kernel)
  have sub : ({1129}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m1129
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no286 : ¬Possible 286 := by
  rintro ⟨P,h⟩
  have m157 : 157∈P := root h pr157 (by decide) (by decide +kernel)
  have m79 : 79∈P := pred_mem h m157 pr79 (by decide) (by decide +kernel)
  have sub : ({79}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m79
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no290 : ¬Possible 290 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no294 : ¬Possible 294 := by
  rintro ⟨P,h⟩
  have m29 : 29∈P := root h pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no298 : ¬Possible 298 := by
  rintro ⟨P,h⟩
  have m1789 : 1789∈P := root h pr1789 (by decide) (by decide +kernel)
  have sub : ({1789}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m1789
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no302 : ¬Possible 302 := by
  rintro ⟨P,h⟩
  have m2854495385411919762116496381035264358442074113 : 2854495385411919762116496381035264358442074113∈P := root h pr2854495385411919762116496381035264358442074113 (by decide) (by decide +kernel)
  have m19 : 19∈P := pred_mem h m2854495385411919762116496381035264358442074113 pr19 (by decide) (by decide +kernel)
  have sub : ({19}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m19
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no306 : ¬Possible 306 := by
  rintro ⟨P,h⟩
  have m109 : 109∈P := root h pr109 (by decide) (by decide +kernel)
  have sub : ({109}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m109
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no310 : ¬Possible 310 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no314 : ¬Possible 314 := by
  rintro ⟨P,h⟩
  have m2790467761 : 2790467761∈P := root h pr2790467761 (by decide) (by decide +kernel)
  have m934517 : 934517∈P := pred_mem h m2790467761 pr934517 (by decide) (by decide +kernel)
  have m1493 : 1493∈P := pred_mem h m2790467761 pr1493 (by decide) (by decide +kernel)
  have m83 : 83∈P := pred_mem h m1493 pr83 (by decide) (by decide +kernel)
  have m13 : 13∈P := pred_mem h m934517 pr13 (by decide) (by decide +kernel)
  have sub : ({13,83}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m13,m83⟩
  exact square h pr7 (by decide) sub (by decide +kernel)

theorem no318 : ¬Possible 318 := by
  rintro ⟨P,h⟩
  have m10177 : 10177∈P := root h pr10177 (by decide) (by decide +kernel)
  have m13 : 13∈P := root h pr13 (by decide) (by decide +kernel)
  have sub : ({13,10177}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m13,m10177⟩
  exact square h pr7 (by decide) sub (by decide +kernel)

theorem no322 : ¬Possible 322 := by
  rintro ⟨P,h⟩
  have m29 : 29∈P := root h pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no326 : ¬Possible 326 := by
  rintro ⟨P,h⟩
  have m653 : 653∈P := root h pr653 (by decide) (by decide +kernel)
  have m109 : 109∈P := pred_mem h m653 pr109 (by decide) (by decide +kernel)
  have sub : ({109}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m109
  exact square h pr5 (by decide) sub (by decide +kernel)
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
theorem no330 : ¬Possible 330 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no334 : ¬Possible 334 := by
  rintro ⟨P,h⟩
  have m75005713 : 75005713∈P := root h pr75005713 (by decide) (by decide +kernel)
  have m23 : 23∈P := pred_mem h m75005713 pr23 (by decide) (by decide +kernel)
  exact (h.primes 23 m23).2.2 (by decide)

theorem no338 : ¬Possible 338 := by
  rintro ⟨P,h⟩
  have m157 : 157∈P := root h pr157 (by decide) (by decide +kernel)
  have m79 : 79∈P := pred_mem h m157 pr79 (by decide) (by decide +kernel)
  have sub : ({79}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m79
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no342 : ¬Possible 342 := by
  rintro ⟨P,h⟩
  have m109 : 109∈P := root h pr109 (by decide) (by decide +kernel)
  have sub : ({109}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m109
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no346 : ¬Possible 346 := by
  rintro ⟨P,h⟩
  have m13625405957 : 13625405957∈P := root h pr13625405957 (by decide) (by decide +kernel)
  have m52811651 : 52811651∈P := pred_mem h m13625405957 pr52811651 (by decide) (by decide +kernel)
  have m7817 : 7817∈P := pred_mem h m52811651 pr7817 (by decide) (by decide +kernel)
  have m563 : 563∈P := pred_mem h m52811651 pr563 (by decide) (by decide +kernel)
  have m43 : 43∈P := pred_mem h m13625405957 pr43 (by decide) (by decide +kernel)
  have m11 : 11∈P := pred_mem h m43 pr11 (by decide) (by decide +kernel)
  have m5 : 5∈P := root h pr5 (by decide) (by decide +kernel)
  have sub : ({5,11,563,7817,52811651,13625405957}:Finset ℕ) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨m5,m11,m563,m7817,m52811651,m13625405957⟩
  exact three h sub (by decide +kernel)

theorem no350 : ¬Possible 350 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no354 : ¬Possible 354 := by
  rintro ⟨P,h⟩
  have m709 : 709∈P := root h pr709 (by decide) (by decide +kernel)
  have sub : ({709}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m709
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no358 : ¬Possible 358 := by
  rintro ⟨P,h⟩
  have m31815461 : 31815461∈P := root h pr31815461 (by decide) (by decide +kernel)
  have m39869 : 39869∈P := pred_mem h m31815461 pr39869 (by decide) (by decide +kernel)
  have sub : ({39869}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m39869
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no362 : ¬Possible 362 := by
  rintro ⟨P,h⟩
  have m28739737348957 : 28739737348957∈P := root h pr28739737348957 (by decide) (by decide +kernel)
  have m14369868674479 : 14369868674479∈P := pred_mem h m28739737348957 pr14369868674479 (by decide) (by decide +kernel)
  have sub : ({14369868674479}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m14369868674479
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no366 : ¬Possible 366 := by
  rintro ⟨P,h⟩
  have m1709 : 1709∈P := root h pr1709 (by decide) (by decide +kernel)
  have sub : ({1709}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m1709
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no370 : ¬Possible 370 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no374 : ¬Possible 374 := by
  rintro ⟨P,h⟩
  have m137 : 137∈P := root h pr137 (by decide) (by decide +kernel)
  exact (h.primes 137 m137).2.2 (by decide)
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
theorem no378 : ¬Possible 378 := by
  rintro ⟨P,h⟩
  have m29 : 29∈P := root h pr29 (by decide) (by decide +kernel)
  have sub : ({29}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m29
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no382 : ¬Possible 382 := by
  rintro ⟨P,h⟩
  have m3821 : 3821∈P := root h pr3821 (by decide) (by decide +kernel)
  have sub : ({3821}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m3821
  exact square h pr7 (by decide) sub (by decide +kernel)

theorem no386 : ¬Possible 386 := by
  rintro ⟨P,h⟩
  have m3089 : 3089∈P := root h pr3089 (by decide) (by decide +kernel)
  have sub : ({3089}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m3089
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no390 : ¬Possible 390 := by
  rintro ⟨P,h⟩
  exact square h pr5 (by decide) (empty_subset P) (by decide +kernel)

theorem no394 : ¬Possible 394 := by
  rintro ⟨P,h⟩
  have m4729 : 4729∈P := root h pr4729 (by decide) (by decide +kernel)
  have sub : ({4729}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m4729
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no398 : ¬Possible 398 := by
  rintro ⟨P,h⟩
  have m797 : 797∈P := root h pr797 (by decide) (by decide +kernel)
  have m19 : 19∈P := pred_mem h m797 pr19 (by decide) (by decide +kernel)
  have sub : ({19}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m19
  exact square h pr5 (by decide) sub (by decide +kernel)

theorem no402 : ¬Possible 402 := by
  rintro ⟨P,h⟩
  have m269 : 269∈P := root h pr269 (by decide) (by decide +kernel)
  have sub : ({269}:Finset ℕ) ⊆ P := by
    simp only [singleton_subset_iff]
    exact m269
  exact square h pr5 (by decide) sub (by decide +kernel)
end SevenSmallBalance

open Finset
namespace SevenSmallBalance
def exponents : List ℕ := [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,106,110,114,118,122,126,130,134,138,142,146,150,154,158,162,166,170,174,178,182,186,190,194,198,202,206,210,214,218,222,226,230,234,238,242,246,250,254,258,262,266,270,274,278,282,286,290,294,298,302,306,310,314,318,322,326,330,334,338,342,346,350,354,358,362,366,370,374,378,382,386,390,394,398,402]

theorem none_list : ∀ a∈exponents, ¬Possible a := by
  simp only [exponents,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨no0,no2,no4,no6,no8,no10,no12,no14,no16,no18,no20,no22,no24,no26,no28,no30,no32,no34,no36,no38,no40,no42,no44,no46,no48,no50,no52,no54,no56,no58,no60,no62,no64,no66,no68,no70,no72,no74,no76,no78,no80,no82,no84,no86,no88,no90,no92,no94,no96,no98,no100,no102,no106,no110,no114,no118,no122,no126,no130,no134,no138,no142,no146,no150,no154,no158,no162,no166,no170,no174,no178,no182,no186,no190,no194,no198,no202,no206,no210,no214,no218,no222,no226,no230,no234,no238,no242,no246,no250,no254,no258,no262,no266,no270,no274,no278,no282,no286,no290,no294,no298,no302,no306,no310,no314,no318,no322,no326,no330,no334,no338,no342,no346,no350,no354,no358,no362,no366,no370,no374,no378,no382,no386,no390,no394,no398,no402⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem finite_membership : ∀ v : Fin 403,
    ((v.val≤100 ∧ v.val%2=0) ∨ v.val%4=2) → v.val∈exponents := by decide +kernel

theorem finite_exclusion {a : ℕ} (range : (a≤100 ∧ a%2=0) ∨ (a≤402 ∧ a%4=2)) : ¬Possible a := by
  have small : a<403 := by omega
  exact none_list a (finite_membership ⟨a,small⟩ (by change (a≤100 ∧ a%2=0) ∨ a%4=2; omega))

end SevenSmallBalance
#print axioms SevenSmallBalance.finite_exclusion
