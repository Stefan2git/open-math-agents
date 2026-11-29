import Seven257QuickInterface
/-! Truncating the donor-product enumeration preserves every possible prime in a finite window. -/
namespace CapacityPruning
def full (L : List ℕ) : List ℕ :=
  L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]

def bounded (C : ℕ) : List ℕ → List ℕ
  | [] => if 1 ≤ C then [1] else []
  | p :: ps =>
    if C < p then bounded C ps
    else bounded C ps ++ (bounded (C/p) ps).map (p * ·)

theorem positive_full {L : List ℕ} (h : ∀ p ∈ L, 0 < p) {t : ℕ} (ht : t ∈ full L) : 0 < t := by
  induction L generalizing t with
  | nil =>
    have h1 : t = 1 := by simpa [full] using ht
    omega
  | cons p ps ih =>
    have tail : ∀ x ∈ ps, 0<x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    change t ∈ full ps ++ (full ps).map (p * ·) at ht
    rcases List.mem_append.mp ht with ht|ht
    · exact ih tail ht
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact Nat.mul_pos (h p List.mem_cons_self) (ih tail hz)

theorem mem_bounded {L : List ℕ} (positive : ∀ p ∈ L, 0 < p) (C t : ℕ) :
    t ∈ bounded C L ↔ t ∈ full L ∧ t ≤ C := by
  induction L generalizing C t with
  | nil =>
    by_cases h : 1 ≤ C <;> simp [bounded,full,h] <;> omega
  | cons p ps ih =>
    have pp := positive p List.mem_cons_self
    have tail : ∀ x ∈ ps, 0<x := fun x hx => positive x (List.mem_cons_of_mem _ hx)
    change t ∈ bounded C (p::ps) ↔ t ∈ full ps ++ (full ps).map (p * ·) ∧ t ≤ C
    by_cases h : C < p
    · rw [bounded,if_pos h,ih tail]
      constructor
      · rintro ⟨ht,hc⟩
        exact ⟨List.mem_append_left _ ht,hc⟩
      · rintro ⟨ht,hc⟩
        rcases List.mem_append.mp ht with ht|ht
        · exact ⟨ht,hc⟩
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
          have enough : p ≤ p*z := Nat.le_mul_of_pos_right p (positive_full tail hz)
          omega
    · rw [bounded,if_neg h]
      constructor
      · intro ht
        rcases List.mem_append.mp ht with ht|ht
        · obtain ⟨hf,hc⟩ := (ih tail _ _).mp ht
          exact ⟨List.mem_append_left _ hf,hc⟩
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
          obtain ⟨hf,hc⟩ := (ih tail _ _).mp hz
          exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨z,hf,rfl⟩),by
            simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le pp).mp hc⟩
      · rintro ⟨ht,hc⟩
        rcases List.mem_append.mp ht with ht|ht
        · exact List.mem_append_left _ ((ih tail _ _).mpr ⟨ht,hc⟩)
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
          apply List.mem_append_right
          apply List.mem_map.mpr
          exact ⟨z,(ih tail _ _).mpr ⟨hz,(Nat.le_div_iff_mul_le pp).mpr (by simpa [Nat.mul_comm] using hc)⟩,rfl⟩

end CapacityPruning