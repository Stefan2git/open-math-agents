import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3
import Mathlib.Algebra.Order.Chebyshev

/-!
# A 24-vertex extension problem in the middle-density band

The two tails use the density ranges in Balogh, Clemen and Lidický, Max Cuts
in Triangle-free Graphs (arXiv:2103.14179, Theorem 2). The middle band on
25 vertices has 78 through 99 unordered edges. Remove a vertex of degree at
most seven. Its neighbors are independent. A homomorphism from the remaining
graph to the Clebsch graph already suffices: choose one of its five coordinate
cuts and test both colors of the removed vertex. All that remains in this band
is the second hypothesis, on 24 vertices with a specified attachment set.
The neighborhood-cut averaging identity also handles every 25-vertex graph
with at least 125 edges. This file proves the reduction implication.
Stefan2git. The Clebsch coordinate-cut observation is also recorded in the
open Erdős Problem 23 middle-density research notes.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2

/-- The sparse and dense sides of the published density split, restricted to
the parent case, fewer than 125 edges, and graphs without a folded-cube map. -/
def H1 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ x : Fin 25, ¬∃ f : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
       f u + 1 = f v ∨ f v + 1 = f u) →
    (¬∃ g : Fin 25 → Fin 16, ∀ u v, G.Adj u v → ((g u).val ^^^ (g v).val) ∈ ([1,2,4,8,15] : List ℕ)) →
    (let D := (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ)
     D < 250 ∧ (D ≤ 155 ∨ 200 ≤ D)) →
    ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 50

/-- A 24-vertex graph in the middle band, with at most seven mutually nonadjacent
neighbors of the removed vertex. That vertex may be put on either side. -/
def H2 : Prop := ∀ (B : SimpleGraph (Fin 24)) (A : Finset (Fin 24)), B.CliqueFree 3 →
    (∀ a ∈ A, ∀ b ∈ A, ¬B.Adj a b) → A.card ≤ 7 →
    (¬∃ g : Fin 24 → Fin 16, ∀ u v, B.Adj u v → ((g u).val ^^^ (g v).val) ∈ ([1,2,4,8,15] : List ℕ)) →
    156 ≤ (∑ u, ∑ v, if B.Adj u v then 1 else 0 : ℕ) + 2*A.card →
    (∑ u, ∑ v, if B.Adj u v then 1 else 0 : ℕ) + 2*A.card ≤ 199 →
    ∃ (c : Fin 24 → Bool) (b : Bool),
      (∑ u, ∑ v, if B.Adj u v ∧ c u = c v then 1 else 0 : ℕ) +
      2*(A.filter (fun u => c u = b)).card ≤ 50

theorem triangle {V : Type*} (G : SimpleGraph V) (ht : G.CliqueFree 3) {u v x : V} (huv : G.Adj u v) (hxu : G.Adj x u) :
    ¬ G.Adj x v := by
  classical
  have e : G.IsNClique 2 {u,v} := ⟨by simp [huv], card_pair huv.ne⟩
  obtain ⟨y,hy,hny⟩ := e.exists_not_adj_of_cliqueFree_succ ht x
  simp at hy
  rcases hy with rfl | rfl
  · contradiction
  · exact hny

set_option maxHeartbeats 1200000 in
theorem dense_cut (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hd : 250 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ)) : ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 50 := by
  let bit (u v : Fin 25) : ℕ := if G.Adj u v then 1 else 0
  let deg (u : Fin 25) : ℕ := ∑ v, bit u v
  let total : ℕ := ∑ u, deg u
  let mono (c : Fin 25 → Bool) : ℕ := ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0
  let near (x u : Fin 25) : Bool := decide (G.Adj x u)
  change 250 ≤ total at hd
  change ∃ c, mono c ≤ 50
  have near_count (x : Fin 25) : mono (near x) + 2 * (∑ u, bit x u * deg u) = total := by
    let a (u v : Fin 25) := bit x u * bit u v
    let h (u v : Fin 25) : ℕ := if G.Adj u v ∧ near x u = near x v then 1 else 0
    have per (u v : Fin 25) : h u v + a u v + a v u = bit u v := by
      by_cases he : G.Adj u v
      · by_cases hu : G.Adj x u
        · have hv := triangle G ht he hu
          simp [a,h,near,bit,he,he.symm,hu,hv]
        · by_cases hv : G.Adj x v <;> simp [a,h,near,bit,he,he.symm,hu,hv]
      · have her : ¬G.Adj v u := fun hv => he hv.symm
        simp [a,h,bit,he,her]
    have summed := Finset.sum_congr (s₁ := (univ : Finset (Fin 25))) rfl (fun u _ =>
      Finset.sum_congr (s₁ := (univ : Finset (Fin 25))) rfl (fun v _ => per u v))
    simp_rw [sum_add_distrib] at summed
    have sw := Finset.sum_comm (s := (univ : Finset (Fin 25))) (t := (univ : Finset (Fin 25))) (f := fun u v => a v u)
    rw [sw] at summed
    have sc : (∑ u, ∑ v, a u v) = ∑ u, bit x u * deg u := by
      simp [a,deg,mul_sum]
    change (∑ u, ∑ v, h u v) + 2 * _ = ∑ u, ∑ v, bit u v
    rw [← sc, two_mul, ← add_assoc]
    exact summed
  have all_near : (∑ x, mono (near x)) + 2*(∑ u, (deg u)^2) = Fintype.card (Fin 25)*total := by
    have all := Finset.sum_congr (s₁ := (univ : Finset (Fin 25))) rfl (fun x _ => near_count x)
    rw [sum_add_distrib, ← mul_sum, sum_comm (f := fun x u => bit x u * deg u)] at all
    have h (u : Fin 25) : (∑ x, bit x u * deg u) = (deg u)^2 := by
      rw [← sum_mul, sq]
      apply congrArg (fun z => z * deg u)
      change (∑ x, bit x u) = ∑ x, bit u x
      apply sum_congr rfl
      intro x _
      simp [bit, G.adj_comm x u]
    simpa [h] using all
  by_contra! bad
  have av := all_near
  simp only [Fintype.card_fin] at av
  have lo := Finset.sum_le_sum (s := (univ : Finset (Fin 25))) (fun x _ =>
    show 51 ≤ mono (near x) from bad _)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lo
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 25))) (f := deg)
  change (total)^2 ≤ _ at cs
  simp only [card_univ, Fintype.card_fin] at cs
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hk] at av cs
  nlinarith

theorem folded_cuts : ∃ f : Fin 5 → Fin 16 → Bool, ∀ x y : Fin 16,
    (x.val ^^^ y.val) ∈ ([1,2,4,8,15] : List ℕ) →
    (∑ i, if f i x = f i y then 1 else 0 : ℕ) ≤ 1 := by
  let f (i : Fin 5) (x : Fin 16) : Bool :=
    let parity := (List.range 4).foldl (fun b j => xor b (x.val.testBit j)) false
    xor parity (if i.val < 4 then x.val.testBit i.val else false)
  refine ⟨f,?_⟩
  decide

theorem choose_five (G : SimpleGraph (Fin 25)) (f : Fin 5 → Fin 25 → Bool)
    (cover : ∀ u v, G.Adj u v → (∑ i, if f i u = f i v then 1 else 0 : ℕ) ≤ 1) :
    ∃ i, 5 * (∑ u, ∑ v, if G.Adj u v ∧ f i u = f i v then 1 else 0 : ℕ) ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) := by
  let bit (u v : Fin 25) : ℕ := if G.Adj u v then 1 else 0
  let deg (u : Fin 25) : ℕ := ∑ v, bit u v
  let total : ℕ := ∑ u, deg u
  let mono (c : Fin 25 → Bool) : ℕ := ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0
  change ∃ i, 5 * mono (f i) ≤ total
  have five_count : ∑ i, mono (f i) ≤ total := by
    unfold mono total deg
    rw [sum_comm]
    apply sum_le_sum
    intro u _
    rw [sum_comm]
    apply sum_le_sum
    intro v _
    by_cases huv : G.Adj u v
    · simpa [huv,bit] using cover u v huv
    · simp [huv,bit]
  have hc := five_count
  by_contra! bad
  have lt := Finset.sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin 5)).Nonempty)
    (fun i _ => bad i)
  rw [← mul_sum] at lt
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lt
  omega

theorem choose_five_delete (G : SimpleGraph (Fin 25)) (x : Fin 25) (f : Fin 5 → Fin 25 → Bool)
    (cover : ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      (∑ i, if f i u = f i v then 1 else 0 : ℕ) ≤ 1) :
    ∃ c : Fin 25 → Bool, 5 * (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) + 3 * (∑ v, if G.Adj x v then 1 else 0 : ℕ) := by
  let bit (u v : Fin 25) : ℕ := if G.Adj u v then 1 else 0
  let deg (u : Fin 25) : ℕ := ∑ v, bit u v
  let total : ℕ := ∑ u, deg u
  let mono (c : Fin 25 → Bool) : ℕ := ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0
  change ∃ c, 5 * mono c ≤ total + 3*deg x
  let c (i : Fin 5) (b : Bool) (u : Fin 25) := if u = x then b else f i u
  let w (i : Fin 5) (b : Bool) (u v : Fin 25) : ℕ := if G.Adj u v ∧ c i b u = c i b v then 1 else 0
  let inc (u v : Fin 25) : ℕ := if u = x then bit u v else 0
  have bound (u v : Fin 25) : (∑ i, (w i false u v + w i true u v)) ≤
      2 * bit u v + 3 * inc u v + 3 * inc v u := by
    by_cases he : G.Adj u v
    · by_cases hu : u = x
      · subst u
        have hv := he.ne.symm
        have each (i : Fin 5) : w i false x v + w i true x v = 1 := by
          cases h : f i v <;> simp [w,c,he,hv,h]
        simp [each,inc,bit,he,hv]
      · by_cases hv : v = x
        · subst v
          have each (i : Fin 5) : w i false u x + w i true u x = 1 := by
            cases h : f i u <;> simp [w,c,he,hu,h]
          simp [each,inc,bit,he,he.symm,hu]
        · have hc := cover u v hu hv he
          simp only [w,c,if_neg hu,if_neg hv,he,true_and,inc,bit,if_true,
            Nat.mul_zero,Nat.add_zero,Finset.sum_add_distrib]
          omega
    · have her : ¬G.Adj v u := fun h => he h.symm
      simp [he,her,w,inc,bit,ite_self]
  have si : (∑ u, ∑ v, inc u v) = deg x := by
    simp [inc,deg]
  have sr : (∑ u, ∑ v, inc v u) = deg x := (sum_comm ..).trans si
  have agg := sum_le_sum (s := (univ : Finset (Fin 25)))
    (fun u _ => sum_le_sum (s := (univ : Finset (Fin 25))) (fun v _ => bound u v))
  have left : (∑ u, ∑ v, ∑ i, (w i false u v + w i true u v)) =
      ∑ i, (mono (c i false) + mono (c i true)) := by
    simp_rw [sum_comm (s := (univ : Finset (Fin 25))) (t := (univ : Finset (Fin 5)))
      (f := fun v i => w i false _ v + w i true _ v)]
    rw [sum_comm]
    simp_rw [sum_add_distrib]
    rfl
  rw [left] at agg
  simp_rw [sum_add_distrib, ← mul_sum] at agg
  rw [si,sr] at agg
  change _ ≤ 2*total + 3*deg x + 3*deg x at agg
  by_contra! bad
  have low := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin 5)).Nonempty)
    (fun i _ => Nat.add_lt_add (bad (c i false)) (bad (c i true)))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at low agg
  omega

theorem sum_remove {n : ℕ} (x : Fin (n+1)) (w : Fin (n+1) → Fin (n+1) → ℕ)
    (diag : w x x = 0) (sym : ∀ i, w i x = w x i) :
    (∑ i, ∑ j, w i j) = (∑ i : Fin n, ∑ j : Fin n, w (x.succAbove i) (x.succAbove j)) +
      2 * (∑ i : Fin n, w x (x.succAbove i)) := by
  rw [Fin.sum_univ_succAbove (fun i => ∑ j, w i j) x]
  simp_rw [Fin.sum_univ_succAbove (w _) x]
  simp [diag, sym, sum_add_distrib, two_mul,add_assoc,add_comm]

set_option maxHeartbeats 1200000 in
theorem middle_case (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hL : 156 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ)) (hU : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 199) (residual : H2) :
    ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 50 := by
  let bit (u v : Fin 25) : ℕ := if G.Adj u v then 1 else 0
  let deg (u : Fin 25) : ℕ := ∑ v, bit u v
  let total : ℕ := ∑ u, deg u
  let mono (c : Fin 25 → Bool) : ℕ := ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0
  change 156 ≤ total at hL
  change total ≤ 199 at hU
  change ∃ c, mono c ≤ 50
  obtain ⟨x,hx⟩ : ∃ x, deg x ≤ 7 := by
    by_contra! h
    have lo := sum_le_sum (s := (univ : Finset (Fin 25))) (fun i _ => show 8 ≤ deg i from h i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lo
    change _ ≤ total at lo
    omega
  let B := G.comap x.succAbove
  let A := univ.filter (fun i : Fin 24 => G.Adj x (x.succAbove i))
  have extc (c : Fin 24 → Bool) (b : Bool) :
      mono (Fin.insertNth (α := fun _ : Fin 25 => Bool) x b c) = (∑ u, ∑ v, if B.Adj u v ∧ c u = c v then 1 else 0 : ℕ) +
      2*(A.filter (fun u => c u = b)).card := by
    let f := Fin.insertNth (α := fun _ : Fin 25 => Bool) x b c
    let w (u v : Fin 25) : ℕ := if G.Adj u v ∧ f u = f v then 1 else 0
    have sw (u : Fin 25) : w u x = w x u := by
      simp only [w, G.adj_comm u x, (eq_comm : f u = f x ↔ f x = f u)]
    have e := sum_remove x w (by simp [w]) sw
    change (∑ u, ∑ v, w u v) = _
    rw [e]
    refine congrArg₂ Nat.add ?_ (congrArg (2 * ·) ?_)
    · simp [w,f,B,SimpleGraph.comap_adj]
    · simp [w,f,A,filter_filter,(eq_comm : b = _ ↔ _ = b), -sum_boole,card_filter]
  have degA : deg x = A.card := by
    unfold deg
    rw [Fin.sum_univ_succAbove _ x]
    simp [bit,A]
  have tot : total = (∑ u, ∑ v, if B.Adj u v then 1 else 0 : ℕ) + 2*A.card := by
    have e := extc (fun _ => true) true
    have he : Fin.insertNth (α := fun _ : Fin 25 => Bool) x true (fun _ : Fin 24 => true) = (fun _ => true) := by
      funext j
      by_cases hj : j = x
      · subst j; simp
      · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hj
        simp
    rw [he] at e
    simpa [total,deg,bit,mono] using e
  by_cases hm : ∃ g : Fin 24 → Fin 16, ∀ u v, B.Adj u v → ((g u).val ^^^ (g v).val) ∈ ([1,2,4,8,15] : List ℕ)
  · obtain ⟨g,hg⟩ := hm
    obtain ⟨cutBit,folded_cover⟩ := folded_cuts
    let g' := Fin.insertNth (α := fun _ : Fin 25 => Fin 16) x 0 g
    have lift : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → ((g' u).val ^^^ (g' v).val) ∈ ([1,2,4,8,15] : List ℕ) := by
      intro u v hu hv h
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hu
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hv
      simpa [g'] using hg i j h
    obtain ⟨c,hc⟩ := choose_five_delete G x (fun i v => cutBit i (g' v))
      (fun u v hu hv huv => folded_cover _ _ (lift u v hu hv huv))
    change 5 * mono c ≤ total + 3 * deg x at hc
    exact ⟨c,by omega⟩
  · have embed : B ↪g G := ⟨x.succAboveEmb, Iff.rfl⟩
    have ind (u) (hu : u ∈ A) (v) (hv : v ∈ A) : ¬ B.Adj u v := by
      intro he
      exact triangle G ht he (mem_filter.mp hu).2 (mem_filter.mp hv).2
    obtain ⟨c,b,h⟩ := residual B A (ht.comap ⟨embed.toCopy⟩) ind (degA ▸ hx) hm
      (tot ▸ hL) (tot ▸ hU)
    exact ⟨Fin.insertNth (α := fun _ : Fin 25 => Bool) x b c, (extc c b).le.trans h⟩

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3.H2 := by
  intro tails residual G ht hno
  let D := (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ)
  by_cases hd : 250 ≤ D
  · exact dense_cut G ht hd
  by_cases middle : 156 ≤ D ∧ D ≤ 199
  · exact middle_case G ht middle.1 middle.2 residual
  by_cases hom : ∃ g : Fin 25 → Fin 16, ∀ u v, G.Adj u v → ((g u).val ^^^ (g v).val) ∈ ([1,2,4,8,15] : List ℕ)
  · obtain ⟨g,hg⟩ := hom
    obtain ⟨f,hf⟩ := folded_cuts
    obtain ⟨i,h⟩ := choose_five G (fun i u => f i (g u)) (fun u v e => hf _ _ (hg u v e))
    let c := fun u => f i (g u)
    change 5 * (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ D at h
    exact ⟨c,by omega⟩
  · exact tails G ht hno hom (show D < 250 ∧ (D ≤ 155 ∨ 200 ≤ D) by omega)

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2
