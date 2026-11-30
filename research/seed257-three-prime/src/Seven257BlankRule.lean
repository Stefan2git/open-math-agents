import Seven257Cache
/-! A whole dyadic window can be discarded when all seven exponent bits are certified. -/
namespace CapacityRowCache
def blank (t b : ℕ) : Bool :=
  match lookup t with
  | none => false
  | some e => (t == e.t) && decide (b+7 ≤ Bound) && (((e.ban >>> b) % 128) == 127)

theorem blank_rejects {t b j : ℕ} (isBlank : blank t b = true) (jSmall : j < 7) (q : ℕ) :
    cached t (b+j) q = false := by
  cases h : lookup t with
  | none => simp [blank,h] at isBlank
  | some e =>
    have conditions : (t=e.t ∧ b+7 ≤ Bound) ∧ (e.ban >>> b) % 128 = 127 := by
      simpa [blank,h] using isBlank
    obtain ⟨⟨same,within⟩,bits⟩ := conditions
    have identity : ((e.ban >>> b) % (2^7)) = (2^7-1) := bits
    have bit := congrArg (fun n : ℕ => n.testBit j) identity
    change ((e.ban >>> b) % (2^7)).testBit j = (2^7-1).testBit j at bit
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
      decide_eq_true jSmall,Bool.true_and] at bit
    have small : b+j < Bound := by omega
    have test : Nat.blt (b+j) Bound = true := by simpa using small
    change permits (lookup t) t (b+j) q = false
    rw [h]
    simp [permits,same,permit,test,bit]
end CapacityRowCache