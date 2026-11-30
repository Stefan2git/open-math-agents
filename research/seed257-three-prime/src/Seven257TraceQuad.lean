import Seven257CacheRule
/-! A finite trace can choose a separately sound transition at every search state. -/
namespace CapacityQuadTrace
open CapacityFrontier
def run (step : ℕ → S → Result) (marks : List S) : ℕ → ℕ → S → Option ℕ
  | 0,_,_ => none
  | n+1,code,s =>
    let op := code % 4
    let rest := code / 4
    if s ∈ marks then some code
    else match step op s with
      | .inl _ => some rest
      | .inr (.inl t) => run step marks n rest t
      | .inr (.inr (_,v,w)) =>
        (run step marks n rest v).bind fun after => run step marks n after w

theorem sound (step : ℕ → S → Result) (P : S → Prop) (laws : ∀ i, Moves (step i) P)
    (marks : List S) (doneAll : ∀ t ∈ marks, ¬P t)
    (n code : ℕ) (s : S) (rest : ℕ) (checked : run step marks n code s = some rest) : ¬P s := by
  induction n generalizing code s rest with
  | zero => simp [run] at checked
  | succ n ih =>
    rw [run] at checked
    by_cases stop : s ∈ marks
    · exact doneAll s stop
    · rw [if_neg stop] at checked
      intro hs
      have mv := laws (code%4) s hs
      cases e : step (code%4) s with
      | inl _ => simpa only [e] using mv
      | inr alt =>
        cases alt with
        | inl t =>
          rw [e] at checked mv
          exact ih _ t _ checked mv
        | inr payload =>
          obtain ⟨h,v,w⟩ := payload
          rw [e] at checked mv
          cases left : run step marks n (code/4) v with
          | none => simp [left] at checked
          | some remaining =>
            have right : run step marks n remaining w = some rest := by simpa [left] using checked
            exact mv.elim (ih _ v _ left) (ih _ w _ right)
end CapacityQuadTrace