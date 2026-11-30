import Seven257Eight
open Finset

namespace CapacityFrontier
abbrev S := ℕ × List ℕ × ℕ
abbrev Hit := ℕ × ℕ × ℕ
abbrev Result := Sum Bool (Sum S (Hit × S × S))

def Moves (step : S → Result) (M : S → Prop) := ∀ s, M s →
  match step s with
  | .inl _ => False
  | .inr (.inl t) => M t
  | .inr (.inr (_,v,w)) => M v ∨ M w

def Closed (step : S → Result) (s : S) : Prop := ∀ M : S → Prop, Moves step M → ¬ M s

def leaves (step : S → Result) : ℕ → S → List S
  | 0,s => [s]
  | n+1,s => match step s with
    | .inl _ => []
    | .inr (.inl t) => leaves step n t
    | .inr (.inr (_,v,w)) => leaves step n v ++ leaves step n w

theorem cut {step : S → Result} (n : ℕ) (s : S) (xs : List S)
    (calcEq : leaves step n s = xs) (doneAll : ∀ t ∈ xs, Closed step t) : Closed step s := by
  subst xs
  intro M move
  induction n generalizing s with
  | zero => exact doneAll s (by simp [leaves]) M move
  | succ n ih =>
    intro present
    have run := move s present
    cases h : step s with
    | inl b => simpa only [h] using run
    | inr rest =>
      cases rest with
      | inl t =>
        rw [h] at run
        exact ih t (by simpa only [leaves,h] using doneAll) run
      | inr pair =>
        obtain ⟨hit,v,w⟩ := pair
        rw [h] at run
        simp only [leaves,h,List.mem_append] at doneAll
        exact run.elim (ih v fun t ht => doneAll t (Or.inl ht)) (ih w fun t ht => doneAll t (Or.inr ht))

def covers (step : S → Result) (marks : List S) : ℕ → S → Bool
  | 0,_ => false
  | n+1,s => if s ∈ marks then true else match step s with
    | .inl _ => true
    | .inr (.inl t) => covers step marks n t
    | .inr (.inr (_,v,w)) => covers step marks n v && covers step marks n w

theorem certify {step : S → Result} (n : ℕ) (s : S) (marks : List S)
    (ok : covers step marks n s = true) (known : ∀ t ∈ marks, Closed step t) : Closed step s := by
  intro M move
  induction n generalizing s with
  | zero => simp [covers] at ok
  | succ n ih =>
    by_cases hit : s ∈ marks
    · exact known s hit M move
    · intro present
      have run := move s present
      rw [covers,if_neg hit] at ok
      cases h : step s with
      | inl v => simpa only [h] using run
      | inr action =>
        cases action with
        | inl t =>
          rw [h] at run ok
          exact ih t ok run
        | inr pair =>
          obtain ⟨hit,v,w⟩ := pair
          rw [h] at run ok
          obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
          exact run.elim (ih v a) (ih w b)

end CapacityFrontier

namespace CapacityFrontier
open OMA.P_Erdos1052_seed257_sep


def blocked : Finset ℕ := {11,23,43,137,257,547}
def allow (q : ℕ) : Bool :=
  if Nat.blt 547 q then true else decide (q ∉ (insert 3 blocked : Finset ℕ))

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

def extra (q : ℕ) : Bool :=
  allow q && (if Nat.blt 89 q then Nat.beq (Nat.gcd q primorial) 1 && fermatFast q else decide q.Prime)

theorem extra_sound (q : ℕ) (hp : q.Prime) (eligible : q ∉ (insert 3 blocked : Finset ℕ)) : extra q = true := by
  have yes : allow q = true := by simp [allow,eligible]
  simp only [extra,yes,Bool.true_and]
  split
  next h =>
    have h' : 89<q := by simpa using h
    simp [gcd_one hp h',fermatFast_ok hp (by omega)]
  next => simp [hp]
def transition : S → Result :=
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ (insert 3 blocked : Finset ℕ)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let precision : ℕ := 90
  let initialL : List ℕ := [3,3,3]
  let target : ℚ := (27*257)/4096
  let coefficient : ℕ := 2^102
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ)  := 257*(2^precision-1)*D
  let high (D : ℕ)  := 257*2^precision*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
  let screen (q : ℕ) : Bool := extra q
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  step
end CapacityFrontier
