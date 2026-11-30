import Seed257MergedPart3
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenSearch
def powMod (b e m : Nat) : Nat :=
  if e = 0 then 1%m else
    let h := powMod b (e/2) m
    let t := (h*h)%m
    if e%2 == 1 then (t*b)%m else t
termination_by e

def possiblePrime (p : Nat) : Bool := Id.run do
  if p ≤ 1 then return false
  for t in [2,3,5,7,11,13,17,19,23,29,31] do
    if p%t == 0 then return p == t
  return [2,3,5,7,11].all (fun t => powMod t p p == t%p)


theorem powMod_correct (b e m : ℕ) : powMod b e m = b^e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split
    · rename_i h
      simp [h]
    · rename_i ne
      have small : e/2<e := by omega
      rw [ih _ small]
      by_cases parity : e%2=1
      · simp only [parity,beq_self_eq_true,ite_true]
        have ex : e = e/2+e/2+1 := by omega
        conv_rhs => rw [ex,pow_succ,pow_add]
        simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]
      · have ex : e=e/2+e/2 := by omega
        have eq : (e%2==1)=false := by simpa using parity
        simp only [eq,Bool.false_eq_true,ite_false]
        conv_rhs => rw [ex,pow_add]
        simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]

theorem fermat_necessary {p : ℕ} (hp : p.Prime) (b : ℕ) :
    powMod b p p = b % p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [powMod_correct]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card _

set_option maxHeartbeats 1000000 in
theorem prime_passes {p : ℕ} (hp : p.Prime) : possiblePrime p = true := by
  have big : ¬p≤1 := by have := hp.two_le; omega
  have test (b : ℕ) : (powMod b p p == b%p)=true := by simp [fermat_necessary hp]
  have trial (t : ℕ) (ht:t.Prime) (d : p%t=0) : (p==t)=true := by
    have h := (Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero d)
    simp [h]
  by_cases tiny : p≤31
  · interval_cases p <;> first | decide +kernel | norm_num at hp
  have nd (t : ℕ) (ht : t.Prime) (lt : t≤31) : p%t≠0 := by
    intro dv
    have e := (Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero dv)
    omega
  have v2 := nd 2 (by norm_num) (by decide)
  have v3 := nd 3 (by norm_num) (by decide)
  have v5 := nd 5 (by norm_num) (by decide)
  have v7 := nd 7 (by norm_num) (by decide)
  have v11 := nd 11 (by norm_num) (by decide)
  have v13 := nd 13 (by norm_num) (by decide)
  have v17 := nd 17 (by norm_num) (by decide)
  have v19 := nd 19 (by norm_num) (by decide)
  have v23 := nd 23 (by norm_num) (by decide)
  have v29 := nd 29 (by norm_num) (by decide)
  have v31 := nd 31 (by norm_num) (by decide)
  simp [possiblePrime,big,List.forIn_cons,List.forIn_nil,test,v2,v3,v5,v7,v11,v13,v17,v19,v23,v29,v31]

end SevenSearch

