import Seven257StopDynamics
import Seven257TraceQuad
import Seven257OracleWrapper
/-! Exact seed-257 semantics with narrow branching windows and a full terminal bound. -/
open Finset
namespace CapacityStopQuad
open CapacityFrontier
def width (i : ℕ) : ℕ := if i=0 then 2 else if i=1 then 8 else if i=2 then 16 else 64

def branch (factor : ℕ) (useMass : Bool) : S → Result :=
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
  let screen (q b t : ℕ) : Bool := CapacityRowCache.cached t b q
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if factor*N+1 < 2*t then [] else if CapacityRowCache.blank t (start N t) then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if screen q b t = true ∧ N ≤ q ∧ q ≤ factor*N then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (CapacityPruning.bounded ((factor*N+1)/2) L).flatMap (fun t => CapacityStop.firstRow CapacityRowCache.cached CapacityRowCache.blank factor N t (start N t))
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (factor*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((factor*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if useMass && below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (factor*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  step

def advance (i : ℕ) : S → Result := branch (width i) (decide (2 ≤ i))
def possible : S → Prop := Seed257StopDynamics.feasible blocked

private theorem eligibility (q b t : ℕ) (hp : q.Prime) (he : q ∉ (insert 3 blocked : Finset ℕ))
    (eq : q+1=2^b*t) : CapacityRowCache.cached t b q = true :=
  CapacityRowCache.permits_sound _ t b q hp he eq

theorem laws (i : ℕ) : Moves (advance i) possible := by
  have hp : 0 < width i := by unfold width; split_ifs <;> decide
  have hb : width i ≤ 64 := by unfold width; split_ifs <;> decide
  exact (Seed257StopDynamics.sound (width i) hp hb (decide (2 ≤ i)) blocked CapacityRowCache.cached CapacityRowCache.blank
    (fun _ _ _ _ h hj => CapacityRowCache.blank_rejects h hj _) eligibility).1

theorem cut (n code : ℕ) (s : S) (marks : List S) (checked : CapacityQuadTrace.run advance marks n code s = some 0)
    (covered : ∀ t ∈ marks, ¬possible t) : ¬possible s :=
  CapacityQuadTrace.sound advance possible laws marks covered n code s 0 checked
theorem from_root (h : ¬possible (3,[3,3,3],0)) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1.H2 := by
  intro U _ hp hcap hhi
  by_contra! hlo
  have prime := fun p hpU => (hp p hpU).1
  have fp : ∀q∈U,q.Prime ∧ q≠2 := fun q h => ⟨prime _ h, by have := (hp _ h).2.1; omega⟩
  have fe : ∀q∈U,q∉({3,11,23,43,137,257,547}:Finset ℕ) := by
    intro q h hb
    rcases mem_insert.mp hb with rfl | hx
    · have := (hp _ h).2.1; omega
    · exact (hp _ h).2.2 hx
  obtain ⟨lo,hi⟩ := Seed257Residual.interval prime hhi hlo
  exact h ((Seed257StopDynamics.sound 64 (by decide) (by decide) true blocked CapacityRowCache.cached CapacityRowCache.blank
    (fun _ _ _ _ h hj => CapacityRowCache.blank_rejects h hj _) eligibility).2 fp fe hcap lo hi)
end CapacityStopQuad

#print axioms CapacityStopQuad.from_root
