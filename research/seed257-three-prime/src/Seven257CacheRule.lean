import Seven257Oracle
/-! Certified exclusions of dyadic exponents for recurring odd donor products. -/
namespace CapacityRowCache
open CapacityFrontier CapacityOracle Finset

abbrev Bound : ℕ := 72

def verified (t ban : ℕ) : Bool :=
  (List.range Bound).all fun b =>
    !(ban.testBit b) || !oracle ((2^b)*t-1)

structure Entry where
  t : ℕ
  ban : ℕ
  valid : verified t ban = true

def permit (e : Entry) (b : ℕ) : Bool :=
  if Nat.blt b Bound then !e.ban.testBit b else true

theorem permits_prime {q b : ℕ} (e : Entry) (hp : q.Prime)
    (he : q ∉ (insert 3 blocked : Finset ℕ)) (eq : q+1=2^b*e.t) : permit e b = true := by
  unfold permit
  split
  next h =>
    have bnd : b < Bound := by simpa using h
    have v := e.valid
    unfold verified at v
    have yes := List.all_eq_true.mp v b (List.mem_range.mpr bnd)
    have pe := oracle_ok q hp he
    have sub : 2^b*e.t-1=q := by omega
    simpa [sub,pe] using yes
  next => rfl

def permits (found : Option Entry) (t b q : ℕ) : Bool :=
  match found with
  | none => oracle q
  | some e => if Nat.beq t e.t then permit e b else oracle q

theorem permits_sound (found : Option Entry) (t b q : ℕ) (hp : q.Prime)
    (he : q ∉ (insert 3 blocked : Finset ℕ)) (eq : q+1=2^b*t) : permits found t b q = true := by
  cases found with
  | none => exact oracle_ok q hp he
  | some e =>
    simp only [permits]
    split
    next h =>
      have et : t=e.t := by simpa using h
      exact permits_prime e hp he (et ▸ eq)
    next => exact oracle_ok q hp he
end CapacityRowCache