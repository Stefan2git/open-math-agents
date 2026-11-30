import Seven257NarrowInterface
open Finset
namespace Cap17Filter
open OMA.P_Erdos1052_seed257_sep
def blocked17 : Finset ℕ := {17,23,137,547}
def allow17 (q : ℕ) : Bool :=
  if Nat.blt 547 q then true else decide (q ∉ (insert 3 blocked17 : Finset ℕ))

private def firstPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
private def primorial : ℕ := 23768741896345550770650537601358310

private theorem gcd_one {p : ℕ} (hp : p.Prime) (h : 89 < p) : p.gcd primorial = 1 := by
  have eq : primorial = firstPrimes.prod := by decide +kernel
  have small : ∀ a ∈ firstPrimes, 0 < a ∧ a ≤ 89 := by decide +kernel
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [eq] at hd
  obtain ⟨a,ha,hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have := Nat.le_of_dvd (small a ha).1 hpa
  have := (small a ha).2
  omega

private def fermat (f q : ℕ) : Bool := Nat.beq (powMod q f 3 (q-1)) 1
private theorem fermat_ok {p f : ℕ} (hp : p.Prime) (hlt : 3 < p) (fuel : p-1<256^f) :
    fermat f p = true := by
  have cop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have h := Nat.ModEq.pow_totient cop
  rw [Nat.totient_prime hp] at h
  have hm : 3^(p-1)%p = 1%p := h
  rw [Nat.mod_eq_of_lt (by omega : 1<p)] at hm
  simp [fermat,powMod_eq p f 3 (p-1) fuel,hm]

private def fermatFast (q : ℕ) : Bool :=
  if Nat.blt q (2^32) then fermat 4 q
  else if Nat.blt q (2^64) then fermat 8 q
  else if Nat.blt q (2^128) then fermat 16 q
  else if Nat.blt q (2^192) then fermat 24 q
  else true

private theorem fermatFast_ok {p : ℕ} (hp : p.Prime) (lt : 3 < p) : fermatFast p = true := by
  unfold fermatFast
  split_ifs with a b c d
  all_goals first | rfl | apply fermat_ok hp lt
  all_goals simp_all only [Nat.blt_eq, decide_eq_true_eq]
  all_goals norm_num at * <;> omega

def extra17 (q : ℕ) : Bool :=
  allow17 q && (if Nat.blt 89 q then Nat.beq (Nat.gcd q primorial) 1 && fermatFast q else decide q.Prime)

theorem extra_sound17 (q : ℕ) (hp : q.Prime) (eligible : q ∉ (insert 3 blocked17 : Finset ℕ)) : extra17 q = true := by
  have yes : allow17 q = true := by simp [allow17,eligible]
  simp only [extra17,yes,Bool.true_and]
  split
  next h =>
    have h' : 89<q := by simpa using h
    simp [gcd_one hp h',fermatFast_ok hp (by omega)]
  next => simp [hp]
end Cap17Filter
