import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Data.Finset.Max

/-! Canonical labellings for Ramsey search in the column order of
Duggan–Li–Bright–Ganesh, IJCAI 2025, §5. Read the entries (i,j) in
increasing j, then increasing i<j, with false < true. -/
namespace RamseyCanonical
abbrev MatrixBits (n : ℕ) := Fin n → Fin n → Bool

def col (a : ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => 2*col a j i + (a i j).toNat

def code (a : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => code a j * 2^j + col a j j

def entry {n : ℕ} (A : MatrixBits n) (i j : ℕ) : Bool :=
  if h : i<n ∧ j<n then A ⟨i,h.1⟩ ⟨j,h.2⟩ else false

def relabel {n} (A : MatrixBits n) (σ : Equiv.Perm (Fin n)) : MatrixBits n :=
  fun i j => A (σ i) (σ j)

def submatrix {m n} (A : MatrixBits n) (h : m≤n) : MatrixBits m :=
  fun i j => A (Fin.castLEEmb h i) (Fin.castLEEmb h j)

def canonical {n} (A : MatrixBits n) := ∀ σ : Equiv.Perm (Fin n),
  code (entry A) n ≤ code (entry (relabel A σ)) n

theorem col_bound (a : ℕ → ℕ → Bool) (j k : ℕ) : col a j k < 2^k := by
  induction k with
  | zero => simp [col]
  | succ k ih => cases hv : a k j <;> simp [col,hv,pow_succ] <;> omega

theorem code_strict {a b : ℕ → ℕ → Bool} {m n : ℕ} (h : m≤n)
    (hlt : code a m < code b m) : code a n < code b n := by
  induction n, h using Nat.le_induction with
  | base => exact hlt
  | succ n _ ih =>
    calc
      code a (n+1) < (code a n+1)*2^n := by
        rw [code,Nat.add_mul,one_mul]
        exact Nat.add_lt_add_left (col_bound _ _ _) _
      _ ≤ code b n*2^n := Nat.mul_le_mul_right _ ih
      _ ≤ code b (n+1) := by simp [code]

theorem col_congr {a b : ℕ → ℕ → Bool} (j k : ℕ) (h : ∀ i<k, a i j=b i j) :
    col a j k = col b j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [col,ih (fun i hi => h i (by omega)),h k (by omega)]

theorem code_congr {a b : ℕ → ℕ → Bool} (m : ℕ)
    (h : ∀ (i j : ℕ), (i < j) → (j < m) → a i j = b i j) : code a m=code b m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [code,code,ih (fun i j hij hj => h i j hij (by omega)),col_congr m m (fun i hi => h i m hi (by omega))]

theorem prefix_code {m n} (A : MatrixBits n) (h : m≤n) :
    code (entry (submatrix A h)) m = code (entry A) m := by
  apply code_congr
  intro i j hij hj
  have hi := hij.trans hj
  simp [entry,hi,hj,hi.trans_le h,hj.trans_le h,submatrix,Fin.castLEEmb]

theorem exists_canonical {n} (A : MatrixBits n) :
    ∃ σ : Equiv.Perm (Fin n), canonical (relabel A σ) := by
  classical
  let f := fun σ : Equiv.Perm (Fin n) => code (entry (relabel A σ)) n
  obtain ⟨σ,_,h⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  exact ⟨σ,fun τ => h (τ.trans σ) (Finset.mem_univ _)⟩

theorem canonical_prefix {m n} (A : MatrixBits n) (h : m≤n) (hc : canonical A) :
    canonical (submatrix A h) := by
  intro τ
  let σ := τ.viaEmbedding (Fin.castLEEmb h)
  have comm : submatrix (relabel A σ) h = relabel (submatrix A h) τ := by
    funext i j
    exact congrArg₂ A (τ.viaEmbedding_apply (Fin.castLEEmb h) i) (τ.viaEmbedding_apply (Fin.castLEEmb h) j)
  by_contra! smaller
  rw [←comm,prefix_code,prefix_code] at smaller
  exact (hc σ).not_gt (code_strict h smaller)

open SimpleGraph RamseyNumbers

noncomputable def graphBits {n} (G : SimpleGraph (Fin n)) : MatrixBits n :=
  fun i j => @decide (G.Adj i j) (Classical.propDecidable _)

/-- It suffices to rule out canonical counterexamples to the project's exact
Ramsey predicate. This applies to all clique and independent-set sizes. -/
theorem graphRamsey_iff_canonical (n k l : ℕ) :
    IsGraphRamsey n k l ↔ ∀ G : SimpleGraph (Fin n), canonical (graphBits G) →
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  constructor
  · exact fun h G _ => h G
  · intro h G bad
    obtain ⟨σ,hs⟩ := exists_canonical (graphBits G)
    let H := G.comap σ
    let e : H ↪g G := SimpleGraph.Embedding.comap σ.toEmbedding G
    let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
    apply h H hs
    exact ⟨CliqueFree.comap e.isContained bad.1,CliqueFree.comap ec.isContained bad.2⟩

#print axioms code_strict
#print axioms exists_canonical
#print axioms canonical_prefix
#print axioms graphRamsey_iff_canonical
end RamseyCanonical

namespace RamseyCanonical

/-- A sparse adjacency entry is either a fixed bit or a named variable.
Two occurrences of one variable have the same value in every completion. -/
inductive Cell (α : Type) where
  | fixed (b : Bool)
  | unknown (label : α)
  deriving DecidableEq, Repr

def Cell.read {α} (v : α → Bool) : Cell α → Bool
  | .fixed b => b
  | .unknown e => v e

/-- The strict symbolic comparison in MathCheckRamsey's check-perm.py. -/
def sparseLess {α} [DecidableEq α] : List (Cell α) → List (Cell α) → Bool
  | u::us, v::vs =>
    if u = .fixed false ∧ v = .fixed true then true
    else if u = .fixed false ∨ v = .fixed true ∨ u = v then sparseLess us vs
    else false
  | _, _ => false

def wordValue : List Bool → ℕ
  | [] => 0
  | b::bs => b.toNat * 2^bs.length + wordValue bs

theorem wordValue_bound (bs : List Bool) : wordValue bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [wordValue,pow_succ] <;> omega

theorem wordValue_append (bs ds : List Bool) :
    wordValue (bs++ds) = wordValue bs * 2^ds.length + wordValue ds := by
  induction bs with
  | nil => simp [wordValue]
  | cons b bs ih => simp only [List.cons_append,wordValue,List.length_append,pow_add,ih]; ring

/-- Acceptance implies a strict numerical decrease under every assignment to
the shared symbolic entries, including after any number of one-sided bounds. -/
theorem sparseLess_sound {α} [DecidableEq α] (v : α → Bool) (xs ys : List (Cell α))
    (size : xs.length = ys.length) (ok : sparseLess xs ys = true) :
    wordValue (xs.map (Cell.read v)) < wordValue (ys.map (Cell.read v)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [sparseLess] at ok
  | cons a xs ih =>
    cases ys with
    | nil => simp [sparseLess] at ok
    | cons b ys =>
      have len : xs.length=ys.length := by simpa using size
      simp only [sparseLess] at ok
      split at ok
      · rename_i h
        obtain ⟨rfl,rfl⟩ := h
        have bound := wordValue_bound (xs.map (Cell.read v))
        simp only [List.length_map,len] at bound
        simp only [List.map_cons,wordValue,Cell.read,Bool.toNat_false,Bool.toNat_true,
          zero_mul,one_mul,zero_add,List.length_map]
        omega
      · split at ok
        · rename_i weak
          have hd : (a.read v).toNat ≤ (b.read v).toNat := by
            rcases weak with rfl | rfl | rfl
            · simp [Cell.read]
            · cases ha : a.read v <;> simp [Cell.read]
            · rfl
          have stronger := ih _ len ok
          simp only [List.map_cons,wordValue,List.length_map,len]
          exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hd) stronger
        · contradiction

/-- Above-diagonal entries ordered by column, then by row. -/
def positions : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j+1 => positions j ++ (List.range j).map (fun i => (i,j))

def entries {α} (a : ℕ → ℕ → α) (n : ℕ) := (positions n).map (fun p => a p.1 p.2)

theorem value_column (a : ℕ → ℕ → Bool) (j k : ℕ) :
    wordValue ((List.range k).map (fun i => a i j)) = col a j k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.range_succ,List.map_append,wordValue_append,ih,wordValue,col,Nat.mul_comm]

theorem value_entries (a : ℕ → ℕ → Bool) (n : ℕ) : wordValue (entries a n) = code a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change wordValue (((positions n ++ _).map _)) = _
    rw [List.map_append,wordValue_append]
    simp only [List.map_map,List.length_map,List.length_range]
    change wordValue (entries a n)*2^n + wordValue ((List.range n).map (fun i => a i n)) = _
    rw [ih,value_column,code]

def cellEntry {α n} (P : Fin n → Fin n → Cell α) (i j : ℕ) : Cell α :=
  if h : i<n ∧ j<n then P ⟨i,h.1⟩ ⟨j,h.2⟩ else .fixed false

def witness {α n} [DecidableEq α] (P : Fin n → Fin n → Cell α) (σ : Equiv.Perm (Fin n)) : Bool :=
  sparseLess (entries (cellEntry (fun i j => P (σ i) (σ j))) n) (entries (cellEntry P) n)

private theorem read_entries {α n} (P : Fin n → Fin n → Cell α) (v : α → Bool) :
    (entries (cellEntry P) n).map (Cell.read v) =
      entries (entry (fun i j => (P i j).read v)) n := by
  simp only [entries,List.map_map]
  apply List.map_congr_left
  intro ij _
  simp only [Function.comp_apply,cellEntry,entry]
  split <;> rfl

theorem witness_blocks {α n} [DecidableEq α] (P : Fin n → Fin n → Cell α)
    (σ : Equiv.Perm (Fin n)) (ok : witness P σ = true) (v : α → Bool) :
    ¬ canonical (fun i j => (P i j).read v) := by
  intro canon
  have decrease := sparseLess_sound v _ _ (by simp [entries] : (entries (cellEntry (fun i j => P (σ i) (σ j))) n).length =
      (entries (cellEntry P) n).length) ok
  rw [read_entries,read_entries,value_entries,value_entries] at decrease
  exact (canon σ).not_gt decrease

#print axioms sparseLess_sound
#print axioms value_entries
#print axioms witness_blocks
end RamseyCanonical


namespace RamseyCanonical
open SimpleGraph RamseyNumbers

/-- One-based DIMACS numbering, in column order above the diagonal. -/
def edgeId (i j : ℕ) := (max i j).choose 2 + min i j + 1

theorem positions_length (j : ℕ) : (positions j).length = j.choose 2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [positions,ih,Nat.choose_succ_succ,Nat.add_comm]

theorem edgeId_order {i j : ℕ} (h : i<j) :
    edgeId i j = (positions j).length+i+1 := by
  simp [edgeId,positions_length,min_eq_left h.le,max_eq_right h.le]

/-- Literal polarity is true for a positive literal and false for a negative
literal. The partial assignment falsifying the clause fixes the opposite bit.
Unmentioned edges retain an identifier shared by their two orientations. -/
def clauseCells (n : ℕ) (cl : List (ℕ × Bool)) (i j : Fin n) : Cell (Fin n × Fin n) :=
  if i = j then .fixed false else
    match cl.find? (fun lit => lit.1 == edgeId i j) with
    | some lit => .fixed (!lit.2)
    | none => .unknown (min i j,max i j)

def satisfies {n} (G : SimpleGraph (Fin n)) (cl : List (ℕ × Bool)) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ ∃ b : Bool, (edgeId i j,b) ∈ cl ∧ graphBits G i j = b

private theorem bits_symm {n} (G : SimpleGraph (Fin n)) (i j) : graphBits G i j = graphBits G j i :=
  congrArg (fun p : Prop => @decide p (Classical.propDecidable p)) (propext (G.adj_comm i j))

/-- Every canonical graph satisfies every sparse clause with an accepted
permutation witness. No external solver or graph census is assumed. -/
theorem clause_sound {n} (cl : List (ℕ × Bool)) (σ : Equiv.Perm (Fin n))
    (ok : witness (clauseCells n cl) σ = true) (G : SimpleGraph (Fin n))
    (hc : canonical (graphBits G)) : satisfies G cl := by
  classical
  by_contra miss
  let val := fun p : Fin n × Fin n => graphBits G p.1 p.2
  have realize : (fun i j => ((clauseCells n cl i j).read val)) = graphBits G := by
    funext i j
    by_cases same : i=j
    · subst j
      simp [clauseCells,Cell.read,graphBits]
    · cases hfind : cl.find? (fun lit => lit.1 == edgeId i j) with
      | none =>
        by_cases hij : i≤j
        · simp [clauseCells,same,hfind,Cell.read,val,min_eq_left hij,max_eq_right hij]
        · have hji := le_of_not_ge hij
          simpa [clauseCells,same,hfind,Cell.read,val,min_eq_right hji,max_eq_left hji] using bits_symm G j i
      | some lit =>
        have mem := List.mem_of_find?_eq_some hfind
        have test : (lit.1 == edgeId i j) = true := List.find?_some (p := fun t : ℕ × Bool => t.1 == edgeId i j) hfind
        have key : lit.1 = edgeId i j := beq_iff_eq.mp test
        have different : graphBits G i j ≠ lit.2 := by
          intro he
          apply miss
          exact ⟨i,j,same,lit.2,by simpa [←key] using mem,he⟩
        simp only [clauseCells,if_neg same,hfind,Cell.read]
        cases hb : graphBits G i j <;> cases hp : lit.2 <;> simp_all
  exact witness_blocks _ _ ok val (realize ▸ hc)

/-- A finite collection of independently checked CAS clauses can be included
when ruling out remaining Ramsey counterexamples. -/
theorem graphRamsey_iff_witnessed (n k l : ℕ)
    (certs : List (List (ℕ × Bool) × Equiv.Perm (Fin n)))
    (checks : ∀ c ∈ certs, witness (clauseCells n c.1) c.2 = true) :
    IsGraphRamsey n k l ↔ ∀ G : SimpleGraph (Fin n), canonical (graphBits G) →
      (∀ c ∈ certs, satisfies G c.1) → ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  rw [graphRamsey_iff_canonical]
  constructor
  · exact fun h G hc _ => h G hc
  · exact fun h G hc => h G hc (fun c hm => clause_sound _ _ (checks c hm) G hc)

/-- Swapping vertices 0 and 1 preserves their unknown common edge, then
changes the first differing bit in column 2 from 1 to 0. -/
example : witness (clauseCells 4 [(2,false),(3,true)]) (Equiv.swap (0 : Fin 4) 1) = true := by
  decide +kernel
example : witness (clauseCells 4 [(2,false)]) (Equiv.swap (0 : Fin 4) 1) = false := by
  decide +kernel

#print axioms edgeId_order
#print axioms clause_sound
#print axioms graphRamsey_iff_witnessed
end RamseyCanonical