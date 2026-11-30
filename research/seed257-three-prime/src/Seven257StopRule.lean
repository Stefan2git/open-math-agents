import Seven257BlankRule
/-! The first eligible exponent of a donor row supplies the minima needed by the search. -/
namespace CapacityStop
open CapacityFrontier

def seek (allow : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0,_ => none
  | n+1,b => if allow b then some b else seek allow n (b+1)

theorem seek_spec {allow : ℕ → Bool} (n b k : ℕ) (h : seek allow n b = some k) :
    b ≤ k ∧ k < b+n ∧ allow k = true := by
  induction n generalizing b with
  | zero => simp [seek] at h
  | succ n ih =>
    by_cases good : allow b = true
    · simp [seek,good] at h
      subst k
      exact ⟨le_rfl,by omega,good⟩
    · have hx : seek allow n (b+1) = some k := by simpa [seek,good] using h
      obtain ⟨a,e,ok⟩ := ih (b+1) hx
      exact ⟨by omega,by omega,ok⟩

theorem seek_earlier {allow : ℕ → Bool} (n b k : ℕ) (lo : b ≤ k) (hi : k < b+n) (h : allow k = true) :
    ∃ j, seek allow n b = some j ∧ j ≤ k := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    by_cases good : allow b = true
    · exact ⟨b,by simp [seek,good],lo⟩
    · have ne : b ≠ k := fun e => good (e ▸ h)
      obtain ⟨j,hj,le⟩ := ih (b+1) (by omega) (by omega)
      exact ⟨j,by simpa [seek,good] using hj,le⟩

def candidate (screen : ℕ → ℕ → ℕ → Bool) (fac N t b : ℕ) : Bool :=
  let q := 2^b*t-1
  screen t b q && Nat.ble N q && Nat.ble q (fac*N)

theorem stopped {screen : ℕ → ℕ → ℕ → Bool} (fac N t n b : ℕ) (large : fac*N < 2^b*t-1) :
    seek (candidate screen fac N t) n b = none := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have hb : Nat.ble (2^b*t-1) (fac*N) = false := by
      cases h : Nat.ble (2^b*t-1) (fac*N) with
      | false => rfl
      | true =>
        have le : 2^b*t-1 ≤ fac*N := by simpa using h
        omega
    have more : 2^b*t ≤ 2^(b+1)*t := Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ b))
    have later := ih (b+1) (by omega)
    simp [seek,candidate,hb,later]

def scan (screen : ℕ → ℕ → ℕ → Bool) (fac N t : ℕ) : ℕ → ℕ → Option ℕ
  | 0,_ => none
  | n+1,b =>
    let q := 2^b*t-1
    if fac*N < q then none else
      if screen t b q && Nat.ble N q then some b else scan screen fac N t n (b+1)

theorem scan_eq (screen : ℕ → ℕ → ℕ → Bool) (fac N t n b : ℕ) :
    scan screen fac N t n b = seek (candidate screen fac N t) n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    by_cases large : fac*N < 2^b*t-1
    · rw [stopped fac N t (n+1) b large]
      simp [scan,large]
    · have hb : Nat.ble (2^b*t-1) (fac*N) = true := by simpa using le_of_not_gt large
      simpa only [scan,if_neg large,seek,candidate,hb,Bool.and_true] using
        congrArg (fun rest : Option ℕ => if screen t b (2^b*t-1) && Nat.ble N (2^b*t-1) then some b else rest) (ih (b+1))

def firstRow (screen : ℕ → ℕ → ℕ → Bool) (blank : ℕ → ℕ → Bool) (fac N t base : ℕ) : List Hit :=
  if fac*N+1 < 2*t then [] else if blank t base then [] else
    match scan screen fac N t 7 base with
    | none => []
    | some k => [(2^k*t-1,t,k)]

theorem row_earlier {screen : ℕ → ℕ → ℕ → Bool} {blank : ℕ → ℕ → Bool} {fac N t base b q : ℕ}
    (range : base ≤ b ∧ b < base+7) (good : screen t b q = true)
    (form : q+1=2^b*t) (lo : N ≤ q) (hi : q ≤ fac*N)
    (possible : ¬fac*N+1<2*t) (live : ¬blank t base = true) :
    ∃ h ∈ firstRow screen blank fac N t base, h.1 ≤ q ∧ h.2.1=t := by
  have sub : 2^b*t-1=q := by omega
  have ok : candidate screen fac N t b = true := by simp [candidate,sub,good,lo,hi]
  obtain ⟨j,found,le⟩ := seek_earlier 7 base b range.1 range.2 ok
  have exp := Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0<2) le)
  exact ⟨(2^j*t-1,t,j),by simp [firstRow,scan_eq,possible,live,found],by dsimp only; omega,rfl⟩

theorem row_spec {screen : ℕ → ℕ → ℕ → Bool} {blank : ℕ → ℕ → Bool} {fac N t base : ℕ}
    {h : Hit} (tpos : 0<t) (bpos : 1≤base) (inside : h ∈ firstRow screen blank fac N t base) :
    N ≤ h.1 ∧ h.1 ≤ fac*N ∧ h.2.1=t ∧ 1≤h.2.2 ∧ h.1+1=2^h.2.2*t := by
  unfold firstRow at inside
  simp only [scan_eq] at inside
  split at inside
  · simp at inside
  · split at inside
    · simp at inside
    · cases hf : seek (candidate screen fac N t) 7 base with
      | none => simp [hf] at inside
      | some b =>
        have e : h=(2^b*t-1,t,b) := by simpa [hf] using inside
        subst h
        have ⟨br,_,tested⟩ := seek_spec 7 base b hf
        have bounds : (screen t b (2^b*t-1)=true ∧ N≤2^b*t-1) ∧ 2^b*t-1≤fac*N := by
          simpa [candidate] using tested
        have pos := Nat.mul_pos (Nat.two_pow_pos b) tpos
        exact ⟨bounds.1.2,bounds.2,rfl,bpos.trans br,by dsimp only; omega⟩
end CapacityStop