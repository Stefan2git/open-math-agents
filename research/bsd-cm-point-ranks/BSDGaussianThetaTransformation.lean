import BSDGaussianFrickeCriterion
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd

/-!
# Signed Poisson inversion for the Gaussian theta series of conductor 800

For each integer norm n, sum the real parts of primary Gaussian integers of that
norm with the quadratic character modulo 5. The resulting theta series satisfies
the weight-two Fricke identity with sign -1 and scale 2π/√800.

The proof computes the 20-by-20 finite Fourier transform, applies Mathlib's
shifted odd and even Gaussian kernel identities, and reindexes the dual lattice.
The finite shell formula below isolates the remaining arithmetic identification
with the elliptic coefficients of y² = x³ − 25x. The identification is checked
through n = 12 and is an explicit hypothesis in the two final BSD consequences.

The primary-generator description is motivated by Guo, Ye and Yin, §2,
https://arxiv.org/abs/2505.13133. All transformation and convergence statements
in this file are proved from the imported Lean definitions.
-/

namespace BSDGaussianTheta

def chi4 (n : ℕ) : ℤ :=
  match n % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

def eta4 (n : ℕ) : ℤ :=
  match n % 4 with
  | 0 => 1
  | 2 => -1
  | _ => 0

def chi5 (n : ℕ) : ℤ :=
  match n % 5 with
  | 1 | 4 => 1
  | 2 | 3 => -1
  | _ => 0

def oddMask (n : ℕ) : ℤ := if n % 2 = 1 then 1 else 0

theorem pow_mod_period {z : ℂ} {n : ℕ} (h : z ^ n = 1) (k : ℕ) :
    z ^ (k % n) = z ^ k := by
  calc
    z ^ (k % n) = z ^ (k % n) * (z ^ n) ^ (k / n) := by simp [h]
    _ = z ^ (k % n + n * (k / n)) := by rw [pow_add, pow_mul]
    _ = z ^ k := by rw [Nat.mod_add_div]

def fourierBlock (m : ℕ) (weight : ℕ → ℤ) (z : ℂ) (k : ℕ) : ℂ :=
  ∑ a : Fin m, (weight a.val : ℂ) * z ^ ((a.val * (k % m)) % m)

theorem fourierBlock_eq_sum (m : ℕ) (weight : ℕ → ℤ) (z : ℂ)
    (hz : z ^ m = 1) (k : ℕ) :
    fourierBlock m weight z k = ∑ a : Fin m, (weight a.val : ℂ) * z ^ (a.val * k) := by
  unfold fourierBlock
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.mul_mod_mod, pow_mod_period hz]

theorem fourier_chi5 (w : ℂ) (k : ℕ) :
    fourierBlock 5 chi5 w k = (chi5 k : ℂ) * (w - w^2 - w^3 + w^4) := by
  have b := Nat.mod_lt k (by decide : 0 < 5)
  unfold fourierBlock chi5
  generalize k % 5 = r at *
  interval_cases r <;> norm_num [Fin.sum_univ_succ] <;> ring

theorem gauss5_square (w : ℂ) (h : w^4 + w^3 + w^2 + w + 1 = 0) :
    (w - w^2 - w^3 + w^4)^2 = 5 := by
  linear_combination (w^4 - 3*w^3 + w^2 + 5*w - 5) * h

theorem fourier_chi4 (k : ℕ) :
    fourierBlock 4 chi4 Complex.I k = (2 * Complex.I) * (chi4 k : ℂ) := by
  have b := Nat.mod_lt k (by decide : 0 < 4)
  unfold fourierBlock chi4
  generalize k % 4 = r at *
  interval_cases r <;> norm_num [Fin.sum_univ_succ, Complex.I_pow_three] <;> ring

theorem fourier_eta4 (k : ℕ) :
    fourierBlock 4 eta4 Complex.I k = 2 * (oddMask k : ℂ) := by
  have b := Nat.mod_lt k (by decide : 0 < 4)
  have b' : k % 2 = k % 4 % 2 := by omega
  unfold fourierBlock eta4 oddMask
  rw [b']
  generalize k % 4 = r at *
  interval_cases r <;> norm_num [Fin.sum_univ_succ, Complex.I_sq]

abbrev Residues := (Fin 4 × Fin 4) × (Fin 5 × Fin 5)
abbrev Frequencies := Fin 20 × Fin 20

def decode (p : Residues) : Frequencies :=
  (⟨(5 * p.1.1.val + 48 * p.2.1.val + 48 * p.2.2.val) % 20, Nat.mod_lt _ (by decide)⟩,
   ⟨(5 * p.1.2.val + 64 * p.2.1.val + 16 * p.2.2.val) % 20, Nat.mod_lt _ (by decide)⟩)

def encode (q : Frequencies) : Residues :=
  ((⟨q.1.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨q.2.val % 4, Nat.mod_lt _ (by decide)⟩),
   (⟨(q.1.val + 2 * q.2.val) % 5, Nat.mod_lt _ (by decide)⟩,
    ⟨(q.1.val + 3 * q.2.val) % 5, Nat.mod_lt _ (by decide)⟩))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def residueEquiv : Residues ≃ Frequencies where
  toFun := decode
  invFun := encode
  left_inv := by decide
  right_inv := by decide

def weight (a b : ℕ) : ℤ := chi4 a * eta4 b * chi5 (a^2 + b^2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem weight_decode : ∀ p : Residues,
    weight (decode p).1.val (decode p).2.val =
      chi4 p.1.1.val * eta4 p.1.2.val * chi5 p.2.1.val * chi5 p.2.2.val := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem dual_norm : ∀ q : Frequencies,
    chi5 (12*q.1.val + 16*q.2.val) * chi5 (12*q.1.val + 4*q.2.val) =
      chi5 (q.1.val^2 + q.2.val^2) := by decide

end BSDGaussianTheta

open scoped BigOperators
namespace BSDGaussianTheta

theorem phase_decode (z : ℂ) (hz : z ^ 20 = 1) (p : Residues) (k l : ℕ) :
    z ^ ((decode p).1.val * k + (decode p).2.val * l) =
      ((z^5) ^ (p.1.1.val * k) * (z^5) ^ (p.1.2.val * l)) *
      ((z^4) ^ (p.2.1.val * (12*k + 16*l)) * (z^4) ^ (p.2.2.val * (12*k + 4*l))) := by
  unfold decode
  dsimp only
  rw [pow_add, pow_mul, pow_mul, pow_mod_period hz, pow_mod_period hz]
  simp only [← pow_mul, ← pow_add]
  congr 1
  ring

theorem separated_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → ℂ) (g : β → ℂ) :
    (∑ p : α × β, f p.1 * g p.2) = (∑ a, f a) * ∑ b, g b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

def phaseTerm {m : ℕ} (f : ℕ → ℤ) (z : ℂ) (k : ℕ) (a : Fin m) : ℂ :=
  (f a.val : ℂ) * z ^ (a.val * k)

def dft (z : ℂ) (k l : ℕ) : ℂ :=
  ∑ q : Frequencies, (weight q.1.val q.2.val : ℂ) * z ^ (q.1.val * k + q.2.val * l)

theorem dft_blocks (z : ℂ) (hz : z^20 = 1) (k l : ℕ) :
    dft z k l =
      (fourierBlock 4 chi4 (z^5) k * fourierBlock 4 eta4 (z^5) l) *
      (fourierBlock 5 chi5 (z^4) (12*k+16*l) * fourierBlock 5 chi5 (z^4) (12*k+4*l)) := by
  have h4 : (z^5)^4 = 1 := by rw [← pow_mul]; exact hz
  have h5 : (z^4)^5 = 1 := by rw [← pow_mul]; exact hz
  let A : Fin 4 → ℂ := phaseTerm chi4 (z^5) k
  let B : Fin 4 → ℂ := phaseTerm eta4 (z^5) l
  let C : Fin 5 → ℂ := phaseTerm chi5 (z^4) (12*k+16*l)
  let D : Fin 5 → ℂ := phaseTerm chi5 (z^4) (12*k+4*l)
  unfold dft
  rw [← residueEquiv.sum_comp]
  calc
    _ = ∑ p : Residues, (A p.1.1 * B p.1.2) * (C p.2.1 * D p.2.2) := by
      apply Finset.sum_congr rfl
      intro p _
      change (weight (decode p).1.val (decode p).2.val : ℂ) *
        z ^ ((decode p).1.val * k + (decode p).2.val * l) = _
      rw [weight_decode, phase_decode z hz]
      dsimp [A, B, C, D, phaseTerm]
      push_cast
      ring
    _ = ((∑ a, A a) * ∑ b, B b) * ((∑ c, C c) * ∑ d, D d) := by
      rw [← separated_sum A B, ← separated_sum C D]
      exact separated_sum (fun p : Fin 4 × Fin 4 => A p.1 * B p.2)
        (fun p : Fin 5 × Fin 5 => C p.1 * D p.2)
    _ = _ := by
      simp only [fourierBlock_eq_sum _ _ _ h4, fourierBlock_eq_sum _ _ _ h5]
      rfl

noncomputable def root20 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 20)

theorem root20_twentieth : root20^20 = 1 :=
  (Complex.isPrimitiveRoot_exp 20 (by decide)).pow_eq_one

theorem root20_fifth : root20^5 = Complex.I := by
  unfold root20
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_pi_div_two_mul_I using 1
  congr 1
  push_cast
  ring

theorem root20_fourth_cyclotomic :
    let w := root20^4
    w^4 + w^3 + w^2 + w + 1 = 0 := by
  have hp : root20^4 = Complex.exp (2 * Real.pi * Complex.I / 5) := by
    unfold root20
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h := (Complex.isPrimitiveRoot_exp 5 (by decide)).geom_sum_eq_zero (by decide)
  dsimp only
  rw [hp]
  norm_num [Finset.sum_range_succ] at h
  linear_combination h

/-- Exact positive-exponent Fourier transform of the conductor-20 lattice weight. -/
theorem dft_formula (q : Frequencies) :
    dft root20 q.1.val q.2.val = 20 * Complex.I * (chi4 q.1.val : ℂ) *
      (oddMask q.2.val : ℂ) * (chi5 (q.1.val^2 + q.2.val^2) : ℂ) := by
  rw [dft_blocks _ root20_twentieth, root20_fifth, fourier_chi4, fourier_eta4,
    fourier_chi5, fourier_chi5]
  let G := root20^4 - (root20^4)^2 - (root20^4)^3 + (root20^4)^4
  have hg : G^2 = 5 := gauss5_square _ root20_fourth_cyclotomic
  have hc := congrArg (fun n : ℤ => (n : ℂ)) (dual_norm q)
  push_cast at hc
  calc
    _ = 4 * Complex.I * (chi4 q.1.val : ℂ) * (oddMask q.2.val : ℂ) *
        ((chi5 (12*q.1.val + 16*q.2.val) : ℂ) * (chi5 (12*q.1.val + 4*q.2.val) : ℂ)) * G^2 := by
      dsimp [G]
      ring
    _ = _ := by rw [hg, hc]; ring

#print axioms dft_formula
end BSDGaussianTheta

open HurwitzZeta
namespace BSDGaussianTheta

def residue (k : ℤ) : Fin 20 :=
  ⟨(k % 20).toNat, by omega⟩

theorem residue_decomposition (k : ℤ) :
    k = ((residue k).val : ℤ) + 20 * (k / 20) := by
  change k = ((k % 20).toNat : ℤ) + 20 * (k / 20)
  omega

def dualWeight (k l : ℤ) : ℤ :=
  chi4 (residue k).val * oddMask (residue l).val *
    chi5 ((residue k).val^2 + (residue l).val^2)

def latticeWeight (a b : ℤ) : ℤ := weight (residue a).val (residue b).val

noncomputable def shift (a : Fin 20) : ℝ := (a.val : ℝ) / 20
noncomputable def phase (a : Fin 20) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (shift a : ℂ) * k)

theorem phase_eq (a : Fin 20) (k : ℤ) : phase a k = root20 ^ (a.val * (residue k).val) := by
  have hk : (k : ℂ) = ((residue k).val : ℂ) + 20 * ((k / 20 : ℤ) : ℂ) := by
    exact_mod_cast residue_decomposition k
  unfold phase shift root20
  rw [← Complex.exp_nat_mul]
  calc
    _ = Complex.exp (((a.val * (residue k).val : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 20) +
      (((a.val : ℤ) * (k / 20) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      congr 1
      rw [hk]
      push_cast
      ring
    _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem phase_sum (k l : ℤ) :
    (∑ q : Frequencies, (weight q.1.val q.2.val : ℂ) * (phase q.1 k * phase q.2 l)) =
      20 * Complex.I * (dualWeight k l : ℂ) := by
  calc
    _ = dft root20 (residue k).val (residue l).val := by
      unfold dft
      simp only [phase_eq, pow_add]
    _ = _ := by
      rw [dft_formula (residue k, residue l)]
      dsimp [dualWeight]
      push_cast
      ring

noncomputable def directBlocks (x : ℝ) : ℝ :=
  ∑ q : Frequencies, weight q.1.val q.2.val *
    (oddKernel (shift q.1) x * evenKernel (shift q.2) x)

noncomputable def dualBlocks (x : ℝ) : ℝ :=
  ∑ q : Frequencies, weight q.1.val q.2.val *
    (sinKernel (shift q.1) x * cosKernel (shift q.2) x)

/-- Shifted Poisson inversion on the residue classes, with total weight two. -/
theorem block_inversion {x : ℝ} (hx : 0 < x) : directBlocks x = (1/x^2) * dualBlocks (1/x) := by
  unfold directBlocks dualBlocks
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [oddKernel_functional_equation, evenKernel_functional_equation]
  have h : x ^ (3/2 : ℝ) * x ^ (1/2 : ℝ) = x^2 := by
    rw [← Real.rpow_add hx]
    norm_num
  have h' : (1 / x^(3/2:ℝ)) * (1 / x^(1/2:ℝ)) = 1 / x^2 := by
    rw [div_mul_div_comm, one_mul, h]
  linear_combination (norm := ring_nf) (weight q.1.val q.2.val : ℝ) *
    sinKernel (shift q.1) (1/x) * cosKernel (shift q.2) (1/x) * h'

noncomputable def gauss (k : ℤ) (u : ℝ) : ℝ := Real.exp (-Real.pi * (k:ℝ)^2 * u)

theorem complex_product_sum {α β : Type*} {f : α → ℂ} {g : β → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : α × β => f p.1 * g p.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g)
    ((summable_norm_iff (f := f)).mpr hf.summable)
    ((summable_norm_iff (f := g)).mpr hg.summable))

theorem dual_coset_hasSum (q : Frequencies) {u : ℝ} (hu : 0 < u) :
    HasSum (fun p : ℤ × ℤ => ((-Complex.I * (p.1:ℂ) * phase q.1 p.1 * (gauss p.1 u : ℂ)) *
      (phase q.2 p.2 * (gauss p.2 u : ℂ))))
      ((sinKernel (shift q.1) u : ℂ) * (cosKernel (shift q.2) u : ℂ)) := by
  apply complex_product_sum (f := fun k : ℤ => -Complex.I * (k:ℂ) * phase q.1 k * (gauss k u : ℂ))
    (g := fun l : ℤ => phase q.2 l * (gauss l u : ℂ))
  · simpa only [phase, gauss, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      hasSum_int_sinKernel (shift q.1) hu
  · simpa only [phase, gauss, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      hasSum_int_cosKernel (shift q.2) hu

theorem dual_hasSum {u : ℝ} (hu : 0 < u) :
    HasSum (fun p : ℤ × ℤ => 20 * (p.1 : ℂ) * (dualWeight p.1 p.2 : ℂ) *
        (gauss p.1 u : ℂ) * (gauss p.2 u : ℂ)) (dualBlocks u : ℂ) := by
  let term := fun (q : Frequencies) (p : ℤ × ℤ) =>
    (weight q.1.val q.2.val : ℂ) * ((-Complex.I * (p.1:ℂ) * phase q.1 p.1 * (gauss p.1 u : ℂ)) *
      (phase q.2 p.2 * (gauss p.2 u : ℂ)))
  have hq (q : Frequencies) : HasSum (term q)
      ((weight q.1.val q.2.val : ℂ) *
        ((sinKernel (shift q.1) u : ℂ) * (cosKernel (shift q.2) u : ℂ))) :=
    (dual_coset_hasSum q hu).mul_left _
  unfold dualBlocks
  push_cast
  apply (hasSum_sum (s := Finset.univ) (fun q _ => hq q)).congr_fun
  intro p
  symm
  calc
    _ = (-Complex.I * (p.1 : ℂ) * (gauss p.1 u : ℂ) * (gauss p.2 u : ℂ)) *
        (∑ q : Frequencies, (weight q.1.val q.2.val : ℂ) * (phase q.1 p.1 * phase q.2 p.2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      dsimp [term]
      ring
    _ = _ := by
      rw [phase_sum]
      linear_combination (norm := ring_nf) -(20:ℂ) * (p.1:ℂ) * (gauss p.1 u : ℂ) *
        (gauss p.2 u : ℂ) * (dualWeight p.1 p.2 : ℂ) * Complex.I_sq

#print axioms block_inversion
#print axioms dual_hasSum
end BSDGaussianTheta

open HurwitzZeta
namespace BSDGaussianTheta

abbrev Lattice := ℤ × ℤ

def residuePair (p : Lattice) : Frequencies := (residue p.1, residue p.2)
def cosetMap (q : Frequencies) (p : Lattice) : Lattice :=
  (20 * p.1 + q.1.val, 20 * p.2 + q.2.val)

theorem residue_coset (m : ℤ) (a : Fin 20) : residue (20*m + a.val) = a := by
  apply Fin.ext
  change ((20*m + a.val) % 20).toNat = a.val
  have := a.isLt
  omega

theorem pair_coset (q : Frequencies) (p : Lattice) : residuePair (cosetMap q p) = q :=
  Prod.ext (residue_coset _ _) (residue_coset _ _)

theorem coset_injective (q : Frequencies) : Function.Injective (cosetMap q) := by
  rintro ⟨m,n⟩ ⟨k,l⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
  simp only [cosetMap] at h₁ h₂
  exact Prod.ext (by omega) (by omega)

theorem mem_coset (p : Lattice) : p ∈ Set.range (cosetMap (residuePair p)) := by
  refine ⟨(p.1/20, p.2/20), Prod.ext ?_ ?_⟩
  · change 20*(p.1/20) + ((residue p.1).val : ℤ) = p.1
    linarith [residue_decomposition p.1]
  · change 20*(p.2/20) + ((residue p.2).val : ℤ) = p.2
    linarith [residue_decomposition p.2]

noncomputable def directTerm (v : ℝ) (p : Lattice) : ℝ :=
  (p.1:ℝ) * latticeWeight p.1 p.2 * gauss p.1 v * gauss p.2 v

noncomputable def theta (v : ℝ) : ℝ := ∑' p, directTerm v p

theorem gauss_coset (a : Fin 20) (m : ℤ) (v : ℝ) : gauss (20*m + a.val) v =
    Real.exp (-Real.pi * ((m:ℝ) + shift a)^2 * (400*v)) := by
  unfold gauss shift
  congr 1
  push_cast
  ring

theorem direct_coset_hasSum (q : Frequencies) {v : ℝ} (hv : 0 < v) :
    HasSum (fun p : Lattice => if residuePair p = q then directTerm v p else 0)
      (20 * (weight q.1.val q.2.val : ℝ) *
        (oddKernel (shift q.1) (400*v) * evenKernel (shift q.2) (400*v))) := by
  let f := fun (k : ℤ) => ((k:ℝ) + shift q.1) *
    Real.exp (-Real.pi * ((k:ℝ) + shift q.1)^2 * (400*v))
  let g := fun (l : ℤ) => Real.exp (-Real.pi * ((l:ℝ) + shift q.2)^2 * (400*v))
  have hu : 0 < 400*v := by positivity
  have h₁ : HasSum f (oddKernel (shift q.1) (400*v)) := hasSum_int_oddKernel _ hu
  have h₂ : HasSum g (evenKernel (shift q.2) (400*v)) := hasSum_int_evenKernel _ hu
  have hp := h₁.mul h₂ (summable_mul_of_summable_norm (f := f) (g := g)
    (summable_norm_iff.mpr h₁.summable) (summable_norm_iff.mpr h₂.summable))
  apply ((coset_injective q).hasSum_iff (f := fun p =>
    if residuePair p = q then directTerm v p else 0) ?_).mp
  · apply (hp.mul_left (20 * (weight q.1.val q.2.val : ℝ))).congr_fun
    intro p
    simp only [Function.comp_apply, pair_coset, if_true]
    simp only [directTerm, cosetMap, latticeWeight, residue_coset, gauss_coset]
    dsimp [f, g]
    unfold shift
    push_cast
    ring
  · intro p h
    split_ifs with he
    · exact (h (he ▸ mem_coset p)).elim
    · rfl

theorem direct_hasSum {v : ℝ} (hv : 0 < v) :
    HasSum (directTerm v) (20 * directBlocks (400*v)) := by
  have h := hasSum_sum (s := (Finset.univ : Finset Frequencies))
    (fun q _ => direct_coset_hasSum q hv)
  unfold directBlocks
  rw [Finset.mul_sum]
  simpa only [mul_assoc, Finset.sum_ite_eq, Finset.mem_univ, if_true] using h

theorem theta_eq_blocks {v : ℝ} (hv : 0 < v) :
    theta v = 20 * directBlocks (400*v) := (direct_hasSum hv).tsum_eq

#print axioms direct_hasSum
end BSDGaussianTheta

namespace BSDGaussianTheta

theorem residue_of_mod {a b : ℤ} (h : a % 20 = b % 20) : residue a = residue b := by
  apply Fin.ext
  exact congrArg Int.toNat h

theorem residue_val (k : ℤ) : ((residue k).val : ℤ) = k % 20 := by
  change ((k % 20).toNat : ℤ) = k % 20
  omega

theorem residue_sum (a b : ℤ) : residue (a+b) =
    residue (((residue a).val : ℤ) + (residue b).val) := by
  apply residue_of_mod
  rw [residue_val, residue_val]
  omega

theorem residue_diff (a b : ℤ) : residue (a-b) =
    residue (((residue a).val : ℤ) - (residue b).val) := by
  apply residue_of_mod
  rw [residue_val, residue_val]
  omega

theorem residue_neg (a : ℤ) : residue (-a) = residue (-((residue a).val : ℤ)) := by
  apply residue_of_mod
  rw [residue_val]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem rotation_table : ∀ a b : Fin 20,
    dualWeight ((a.val:ℤ) + b.val) ((a.val:ℤ) - b.val) =
      -(weight a.val b.val + weight b.val a.val) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem reflection_table : ∀ a b : Fin 20,
    weight a.val (residue (-(b.val:ℤ))).val = weight a.val b.val ∧
    weight (residue (-(b.val:ℤ))).val a.val = -weight b.val a.val := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem parity_table : ∀ a b : Fin 20,
    chi4 a.val * oddMask b.val * chi5 (a.val^2+b.val^2) ≠ 0 →
      a.val % 2 = b.val % 2 := by decide

theorem rotate_weight (x y : ℤ) :
    dualWeight (x+y) (x-y) = -(latticeWeight x y + latticeWeight y x) := by
  have h := rotation_table (residue x) (residue y)
  unfold dualWeight latticeWeight
  rw [residue_sum x y, residue_diff x y]
  exact h

theorem reflect_weight (x y : ℤ) :
    latticeWeight x (-y) = latticeWeight x y ∧ latticeWeight (-y) x = -latticeWeight y x := by
  unfold latticeWeight
  rw [residue_neg y]
  exact reflection_table _ _

def rotate (p : Lattice) : Lattice := (p.1+p.2, p.1-p.2)

theorem rotate_injective : Function.Injective rotate := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
  simp only [rotate] at h₁ h₂
  exact Prod.ext (by omega) (by omega)

theorem in_rotate_range {p : Lattice} (h : dualWeight p.1 p.2 ≠ 0) : p ∈ Set.range rotate := by
  have he := parity_table (residue p.1) (residue p.2) h
  have h₁ := residue_val p.1
  have h₂ := residue_val p.2
  refine ⟨((p.1+p.2)/2,(p.1-p.2)/2), Prod.ext ?_ ?_⟩ <;> dsimp [rotate] <;> omega

noncomputable def dualTerm (u : ℝ) (p : Lattice) : ℝ :=
  (p.1:ℝ) * dualWeight p.1 p.2 * gauss p.1 u * gauss p.2 u

theorem dualTerm_hasSum {u : ℝ} (hu : 0 < u) : HasSum (dualTerm u) (dualBlocks u / 20) := by
  have hc := dual_hasSum hu
  have hr : HasSum (fun p : Lattice => 20 * dualTerm u p) (dualBlocks u) := by
    apply Complex.hasSum_ofReal.mp
    simpa only [dualTerm, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
      mul_assoc] using hc
  rw [show dualBlocks u / 20 = (1/20:ℝ) * dualBlocks u by ring]
  apply (hr.mul_left (1/20:ℝ)).congr_fun
  intro p
  ring

def flip : Lattice ≃ Lattice where
  toFun p := (p.1,-p.2)
  invFun p := (p.1,-p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem rotate_gauss (x y : ℤ) (u : ℝ) :
    gauss (x+y) u * gauss (x-y) u = gauss x (2*u) * gauss y (2*u) := by
  unfold gauss
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem gauss_neg (y : ℤ) (v : ℝ) : gauss (-y) v = gauss y v := by simp [gauss]

theorem rotate_term_pair (p : Lattice) (u : ℝ) :
    dualTerm u (rotate p) + dualTerm u (rotate (flip p)) =
      -2 * (directTerm (2*u) p + directTerm (2*u) p.swap) := by
  obtain ⟨x,y⟩ := p
  change ((x+y:ℤ):ℝ) * dualWeight (x+y) (x-y) * gauss (x+y) u * gauss (x-y) u +
      ((x+ -y:ℤ):ℝ) * dualWeight (x+ -y) (x- -y) * gauss (x+ -y) u * gauss (x- -y) u = _
  rw [mul_assoc (_ * _) (gauss _ _) (gauss _ _), rotate_gauss,
    mul_assoc (_ * _) (gauss _ _) (gauss _ _), rotate_gauss, gauss_neg,
    rotate_weight, rotate_weight, (reflect_weight x y).1, (reflect_weight x y).2]
  dsimp [directTerm]
  push_cast
  ring

theorem dualBlocks_eq_theta {u : ℝ} (hu : 0 < u) : dualBlocks u = -40 * theta (2*u) := by
  have hd := dualTerm_hasSum hu
  have hr : HasSum (dualTerm u ∘ rotate) (dualBlocks u/20) :=
    (rotate_injective.hasSum_iff (fun p hp => by
      have hz : dualWeight p.1 p.2 = 0 := by
        by_contra h
        exact hp (in_rotate_range h)
      simp [dualTerm, hz])).mpr hd
  have hf := (flip.hasSum_iff).mpr hr
  have hθ : HasSum (directTerm (2*u)) (theta (2*u)) :=
    (direct_hasSum (v := 2*u) (by positivity)).summable.hasSum
  have hs := ((Equiv.prodComm ℤ ℤ).hasSum_iff).mpr hθ
  have hpair := (hθ.add hs).mul_left (-2:ℝ)
  have hh : HasSum (fun p : Lattice => dualTerm u (rotate p) + dualTerm u (rotate (flip p)))
      (-2 * (theta (2*u) + theta (2*u))) := by
    apply hpair.congr_fun
    exact fun p => rotate_term_pair p u
  have he := (hr.add hf).unique hh
  linarith

theorem theta_inversion {v : ℝ} (hv : 0 < v) :
    theta v = -(1/(200*v^2)) * theta (1/(200*v)) := by
  rw [theta_eq_blocks hv, block_inversion (by positivity), dualBlocks_eq_theta (by positivity)]
  have he : 2 * (1/(400*v)) = 1/(200*v) := by ring
  rw [he]
  ring

noncomputable def scale : ℝ := 1 / (10 * Real.sqrt 2)

theorem lattice_fricke {t : ℝ} (ht : 0 < t) :
    theta (scale / t) = -t^2 * theta (scale * t) := by
  have hs : 0 < scale := by unfold scale; positivity
  have hs₂ : scale^2 = 1/200 := by
    unfold scale
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [theta_inversion (div_pos hs ht)]
  have h₁ : 1 / (200*(scale/t)) = scale*t := by
    field_simp [hs.ne', ht.ne']
    nlinarith [congrArg (fun x : ℝ => x*t) hs₂]
  have h₂ : 1 / (200*(scale/t)^2) = t^2 := by
    rw [div_pow, hs₂]
    field_simp [ht.ne']
  rw [h₁,h₂]

#print axioms lattice_fricke
end BSDGaussianTheta

namespace BSDGaussianTheta

def normIndex (p : Lattice) : ℕ := (p.1^2 + p.2^2).toNat

theorem normIndex_cast (p : Lattice) : (normIndex p : ℤ) = p.1^2 + p.2^2 :=
  Int.toNat_of_nonneg (by positivity)

def axis (n : ℕ) : Finset ℤ := (Finset.range (2*n+1)).image (fun k : ℕ => (k:ℤ) - n)

theorem mem_axis (x : ℤ) (n : ℕ) : x ∈ axis n ↔ -(n:ℤ) ≤ x ∧ x ≤ n := by
  simp only [axis, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩
    omega
  · intro h
    exact ⟨(x+n).toNat, by omega, by omega⟩

def normShell (n : ℕ) : Finset Lattice :=
  ((axis n).product (axis n)).filter (fun p => normIndex p = n)

theorem mem_normShell (p : Lattice) (n : ℕ) : p ∈ normShell n ↔ normIndex p = n := by
  simp only [normShell, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have he := normIndex_cast p
  rw [h] at he
  have h₁ := Int.le_self_sq p.1
  have h₂ := Int.le_self_sq (-p.1)
  have h₃ := Int.le_self_sq p.2
  have h₄ := Int.le_self_sq (-p.2)
  apply Finset.mem_product.mpr
  rw [mem_axis, mem_axis]
  constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- The integral coefficient of the unhalved lattice sum at norm n. -/
def shellWeight (n : ℕ) : ℤ :=
  ∑ p ∈ normShell n, p.1 * latticeWeight p.1 p.2

theorem directTerm_shell {n : ℕ} (p : Lattice) (hp : normIndex p = n) (v : ℝ) :
    directTerm v p = ((p.1 * latticeWeight p.1 p.2 : ℤ) : ℝ) * Real.exp (-Real.pi * n * v) := by
  have he : (n:ℝ) = (p.1:ℝ)^2 + (p.2:ℝ)^2 := by
    exact_mod_cast hp ▸ normIndex_cast p
  unfold directTerm gauss
  rw [mul_assoc (_ * _) (Real.exp _) (Real.exp _), ← Real.exp_add, he]
  push_cast
  congr 1
  congr 1
  ring

theorem grouped_theta {v : ℝ} (hv : 0 < v) :
    HasSum (fun n : ℕ => (shellWeight n : ℝ) * Real.exp (-Real.pi * n * v)) (theta v) := by
  classical
  have h : HasSum (directTerm v) (theta v) := (direct_hasSum hv).summable.hasSum
  apply (h.tsum_fiberwise normIndex).congr_fun
  intro n
  let S : Set Lattice := normIndex ⁻¹' {n}
  have hS (p : Lattice) : p ∈ normShell n ↔ p ∈ S := mem_normShell p n
  let : Fintype S := Fintype.ofFinset (normShell n) hS
  let f := fun p : Lattice => ((p.1 * latticeWeight p.1 p.2 : ℤ) : ℝ) * Real.exp (-Real.pi * n * v)
  change (shellWeight n : ℝ) * Real.exp (-Real.pi * n * v) = ∑' p : S, directTerm v p
  rw [tsum_fintype]
  simp_rw [show ∀ p : S, directTerm v p = f p from fun p => directTerm_shell p.1 p.2 v]
  calc
    _ = ∑ p ∈ normShell n, f p := by
      unfold shellWeight f
      push_cast
      rw [Finset.sum_mul]
    _ = _ := by
      exact Finset.sum_subtype (normShell n) hS f


/-- This chooses the primary generator in each pair of opposite Gaussian integers. -/
def primaryMask (a b : Fin 20) : ℤ :=
  if a.val % 2 = 1 ∧ b.val % 2 = 0 ∧ (a.val+b.val) % 4 = 1 then
    chi5 (a.val^2 + b.val^2)
  else 0

def primaryPart (p : Lattice) : ℤ := p.1 * primaryMask (residue p.1) (residue p.2)

def primaryCoefficient (n : ℕ) : ℤ := ∑ p ∈ normShell n, primaryPart p

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem primary_table : ∀ a b : Fin 20, weight a.val b.val =
    primaryMask a b - primaryMask (residue (-(a.val:ℤ))) (residue (-(b.val:ℤ))) := by decide

theorem term_primary_pair (p : Lattice) :
    p.1 * latticeWeight p.1 p.2 = primaryPart p + primaryPart (-p) := by
  change p.1 * weight (residue p.1).val (residue p.2).val =
    p.1 * primaryMask (residue p.1) (residue p.2) +
    (-p.1) * primaryMask (residue (-p.1)) (residue (-p.2))
  rw [primary_table, residue_neg p.1, residue_neg p.2]
  ring

theorem normIndex_neg (p : Lattice) : normIndex (-p) = normIndex p := by
  simp [normIndex]

theorem primary_reflection_sum (n : ℕ) :
    (∑ p ∈ normShell n, primaryPart (-p)) = primaryCoefficient n := by
  unfold primaryCoefficient
  apply Finset.sum_bij' (fun p _ => -p) (fun p _ => -p)
  all_goals intro p hp
  all_goals first | exact neg_neg p | rfl | simpa only [mem_normShell, normIndex_neg] using hp

theorem shellWeight_twice_primary (n : ℕ) : shellWeight n = 2 * primaryCoefficient n := by
  unfold shellWeight
  simp only [term_primary_pair, Finset.sum_add_distrib, primary_reflection_sum]
  change primaryCoefficient n + primaryCoefficient n = 2 * primaryCoefficient n
  ring

#print axioms shellWeight_twice_primary
#print axioms grouped_theta
end BSDGaussianTheta

namespace BSDGaussianTheta
open BSDCentralEstimate BSDCMReduction

theorem scale_eq_fiveScale : Real.pi * scale = fiveScale := by
  have h : Real.sqrt 800 = 20 * Real.sqrt 2 := by
    have h₁ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 800)
    have h₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 800, Real.sqrt_nonneg 2]
  unfold scale fiveScale
  rw [h]
  ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- The proposed primary Gaussian norm coefficients agree with the elliptic coefficients through 12. -/
theorem primary_initial (n : ℕ) (hn : n < 13) :
    primaryCoefficient n = (five ℚ).LFunction n := by
  rw [BSDRationalCoefficients.first_coefficients n hn]
  have small : ∀ k : Fin 13, primaryCoefficient k.val =
      (if k.val=1 then 1 else if k.val=9 then -3 else 0) := by decide
  exact small ⟨n,hn⟩

theorem kernel_of_primary_coefficients
    (hcoeff : ∀ n : ℕ, primaryCoefficient n = (five ℚ).LFunction n)
    {t : ℝ} (ht : 0 < t) : theta (scale*t) = 2 * fiveKernel t := by
  have hs : 0 < scale := by unfold scale; positivity
  have h := grouped_theta (mul_pos hs ht)
  have h' := (kernel_hasSum t ht).mul_left (2:ℝ)
  apply h.unique
  apply h'.congr_fun
  intro n
  rw [shellWeight_twice_primary, hcoeff]
  push_cast
  rw [show -Real.pi * n * (scale*t) = -(fiveScale*n)*t by
    rw [← scale_eq_fiveScale]; ring]
  ring

theorem fricke_of_primary_coefficients
    (hcoeff : ∀ n : ℕ, primaryCoefficient n = (five ℚ).LFunction n) (t : ℝ) (ht : 0 < t) :
    fiveKernel (1/t) = -(t^2) * fiveKernel t := by
  have a := kernel_of_primary_coefficients hcoeff (one_div_pos.mpr ht)
  have b := kernel_of_primary_coefficients hcoeff ht
  have c := lattice_fricke ht
  rw [mul_one_div] at a
  rw [a,b] at c
  linarith

/-- The concrete Gaussian weak BSD bound follows from the explicit finite
primary-generator coefficient identity over the rational field. -/
theorem gaussian_rank_of_primary_coefficients [DecidableEq (CyclotomicField 4 ℚ)]
    (hcoeff : ∀ n : ℕ, primaryCoefficient n = (five ℚ).LFunction n)
    (G : ℂ → ℂ)
    (hg : Meromorphic G ∧ ∀ z : ℂ, 3/2 < z.re → G z = (five (CyclotomicField 4 ℚ)).LSeries z) :
    meromorphicOrderAt G 1 ≤ (Module.finrank ℤ (five (CyclotomicField 4 ℚ)).toAffine.Point : WithTop ℤ) :=
  gaussian_rank_of_fricke (fricke_of_primary_coefficients hcoeff) G hg

theorem gaussian_order_of_primary_coefficients (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {4} ℚ K] (hcoeff : ∀ n : ℕ, primaryCoefficient n = (five ℚ).LFunction n)
    (G : ℂ → ℂ) (hg : Meromorphic G ∧ ∀ z : ℂ, 3/2 < z.re → G z = (five K).LSeries z) :
    meromorphicOrderAt G 1 = 2 :=
  gaussian_order_of_fricke (fricke_of_primary_coefficients hcoeff) K G hg

#print axioms primary_initial
#print axioms fricke_of_primary_coefficients
#print axioms gaussian_rank_of_primary_coefficients
#print axioms gaussian_order_of_primary_coefficients

end BSDGaussianTheta