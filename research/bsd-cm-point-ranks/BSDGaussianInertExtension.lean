import Mathlib

/-!
For F of cardinality q ≡ 3 mod 4 and its quadratic extension K, this file proves
that y² = x³ − d²x has precisely (q+1)² points on the elliptic curve over K,
for d ≠ 0 in F. The proof uses finite quadratic-character sums and the action
of Frobenius on a basis 1,i. The final theorem is BSDQuadraticCount.extension_points.
-/

namespace BSDQuadraticCount
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sq_sum (ch : ringChar F ≠ 2) (f : F → ℤ) :
    (∑ v : F,f (v^2)) = ∑ t : F,(quadraticChar F t+1)*f t := by
  classical
  calc
    _ = ∑ v : F,∑ t : F,if v^2=t then f t else 0 := by simp
    _ = ∑ t : F,∑ v : F,if v^2=t then f t else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      have card := quadraticChar_card_sqrts ch t
      simpa [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] using
        congrArg (fun n : ℤ => n*f t) card

theorem square_pair (ch : ringChar F ≠ 2) (minus : quadraticChar F (-1) = -1) (f : F → ℤ) :
    (∑ v : F,f (v^2)) + (∑ v : F,f (-(v^2))) = 2*∑ t : F,f t := by
  rw [sq_sum ch f,sq_sum ch (fun t=>f (-t))]
  have flip := Equiv.sum_comp (Equiv.neg F) (fun t => (quadraticChar F t+1)*f (-t))
  change (∑ t : F,(quadraticChar F (-t)+1)*f (- -t)) = _ at flip
  rw [←flip,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [show -t = -1*t by ring,map_mul,minus]
  simp
  ring

theorem quadratic_shift (ch : ringChar F ≠ 2) (b : F) (hb : b≠0) :
    (∑ z : F,quadraticChar F (z*(z+b))) = -1 := by
  classical
  let invE : F ≃ F := ⟨fun z => z⁻¹,fun z => z⁻¹,inv_inv,inv_inv⟩
  let e : F ≃ F := (invE.trans (Equiv.mulLeft₀ b hb)).trans (Equiv.addRight 1)
  have total := (Equiv.sum_comp e (quadraticChar F)).trans (quadraticChar_sum_zero ch)
  have one (z : F) :
      quadraticChar F (e z) = quadraticChar F (z*(z+b)) + (if z=0 then 1 else 0) := by
    change quadraticChar F (b*z⁻¹+1) = _
    by_cases nz : z=0
    · simp [nz]
    · rw [if_neg nz,add_zero]
      have eq : z*(z+b) = z^2*(b*z⁻¹+1) := by field_simp; ring
      rw [eq,map_mul,quadraticChar_sq_one' nz,one_mul]
  simp only [one,Finset.sum_add_distrib] at total
  have c1 : (∑ z:F,if z=0 then (1:ℤ) else 0) = 1 := by simp
  rw [c1] at total
  omega

theorem diff_squares (ch : ringChar F ≠ 2) (h2 : (2:F)≠0) (a : F) :
    (∑ v : F,quadraticChar F (v^2-a^2)) = (if a=0 then (Fintype.card F:ℤ) else 0) - 1 := by
  classical
  by_cases h : a=0
  · subst a
    have term (v:F) : quadraticChar F (v^2-(0:F)^2) = 1-(if v=0 then 1 else 0) := by
      by_cases z : v=0
      · simp [z]
      · simp [z,quadraticChar_sq_one' z]
    simp only [term,Finset.sum_sub_distrib]
    simp
  · rw [if_neg h,zero_sub]
    have e := Equiv.sum_comp (Equiv.addRight (-a)) (fun z:F => quadraticChar F (z*(z+2*a)))
    change (∑ v : F,quadraticChar F ((v+ -a)*(v+ -a+2*a))) = _ at e
    simpa only [show ∀ v:F,(v+ -a)*(v+ -a+2*a)=v^2-a^2 by intro v; ring] using
      e.trans (quadratic_shift ch _ (mul_ne_zero h2 h))

end BSDQuadraticCount

namespace BSDQuadraticCount
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def normCubic (d u t : F) := (u^2+t)*((u-d)^2+t)*((u+d)^2+t)
def cubic (d x : F) := x*(x-d)*(x+d)

theorem cubic_odd_sum (minus : quadraticChar F (-1) = -1) (d : F) :
    (∑ x : F,quadraticChar F (cubic d x)) = 0 := by
  have h := Equiv.sum_comp (Equiv.neg F) (fun x=>quadraticChar F (cubic d x))
  change (∑ x : F,quadraticChar F (cubic d (-x))) = _ at h
  have eq (x:F) : cubic d (-x) = -1*cubic d x := by dsimp [cubic]; ring
  have negterm (x:F) : quadraticChar F (cubic d (-x)) = -quadraticChar F (cubic d x) := by
    rw [eq x,map_mul,minus,neg_one_mul]
  simp only [negterm,Finset.sum_neg_distrib] at h
  omega

theorem minus_sum (h2 : (2:F)≠0) (minus : quadraticChar F (-1) = -1) (d:F) :
    (∑ u:F,∑ v:F,quadraticChar F (normCubic d u (-(v^2)))) = 0 := by
  let e : (F×F) ≃ (F×F) :=
    { toFun := fun z => (z.1+z.2,z.1-z.2)
      invFun := fun z => ((z.1+z.2)/2,(z.1-z.2)/2)
      left_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> field_simp <;> ring
      right_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> field_simp <;> ring }
  have eq := Equiv.sum_comp e (fun z : F×F =>
    quadraticChar F (cubic d z.1) * quadraticChar F (cubic d z.2))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  have fact (u v:F) : normCubic d u (-(v^2)) = cubic d (u+v)*cubic d (u-v) := by
    dsimp [normCubic,cubic]; ring
  simp only [fact,map_mul]
  change (∑ u:F,∑ v:F,quadraticChar F (cubic d (u+v))*quadraticChar F (cubic d (u-v))) = _ at eq
  rw [eq]
  simp only [←Finset.mul_sum,cubic_odd_sum minus,mul_zero,Finset.sum_const_zero]

theorem all_sum (ch : ringChar F≠2) (h2 : (2:F)≠0) (minus : quadraticChar F (-1) = -1)
    (d:F) (hd : d≠0) :
    (∑ u:F,∑ t:F,quadraticChar F (normCubic d u t)) = Fintype.card F := by
  classical
  let f (u t:F) := quadraticChar F (t*((t+d^2)^2-(2*d*u)^2))
  have shift (u:F) : (∑ t:F,quadraticChar F (normCubic d u t)) = ∑ t:F,f u t := by
    have eq := Equiv.sum_comp (Equiv.addRight (u^2)) (f u)
    change (∑ t:F, f u (t+u^2)) = _ at eq
    rw [←eq]
    apply Finset.sum_congr rfl
    intro t _
    unfold f normCubic
    congr 1 <;> ring
  rw [show (∑ u:F,∑ t:F,quadraticChar F (normCubic d u t)) = ∑ u:F,∑ t:F,f u t
    from Finset.sum_congr rfl (fun u _ => shift u), Finset.sum_comm]
  have inner (t:F) : (∑ u:F,f u t) =
      quadraticChar F t - (if t = -(d^2) then (Fintype.card F:ℤ)*quadraticChar F t else 0) := by
    have eq := Equiv.sum_comp (Equiv.mulLeft₀ (2*d) (mul_ne_zero h2 hd))
      (fun z:F => quadraticChar F (z^2-(t+d^2)^2))
    change (∑ u:F,quadraticChar F ((2*d*u)^2-(t+d^2)^2)) = _ at eq
    have summed := eq.trans (diff_squares ch h2 _)
    have v (u:F) : f u t = quadraticChar F t * -quadraticChar F ((2*d*u)^2-(t+d^2)^2) := by
      unfold f
      rw [show (t+d^2)^2-(2*d*u)^2 = -1*((2*d*u)^2-(t+d^2)^2) by ring,map_mul,map_mul,minus]
      ring
    simp only [v,←Finset.mul_sum,Finset.sum_neg_distrib,summed,add_eq_zero_iff_eq_neg]
    split_ifs <;> ring
  have eps : quadraticChar F (-(d^2)) = -1 := by
    rw [show -(d^2) = -1*d^2 by ring,map_mul,minus,quadraticChar_sq_one' hd]; ring
  simp only [inner,Finset.sum_sub_distrib,quadraticChar_sum_zero ch]
  change quadraticCharFun F (-(d^2)) = -1 at eps
  simp [eps]

theorem plus_sum (ch : ringChar F≠2) (h2 : (2:F)≠0) (minus : quadraticChar F (-1) = -1)
    (d:F) (hd : d≠0) :
    (∑ u:F,∑ v:F,quadraticChar F (normCubic d u (v^2))) = 2*Fintype.card F := by
  have eq := congrArg (fun h:F→ℤ => ∑ x,h x) (funext (fun u =>
    square_pair ch minus (fun t => quadraticChar F (normCubic d u t))))
  change (∑ u:F, ((∑ v:F, quadraticChar F (normCubic d u (v^2))) + (∑ v:F, quadraticChar F (normCubic d u (-(v^2)))))) = ∑ u:F,2*∑ t:F, quadraticChar F (normCubic d u t) at eq
  rw [Finset.sum_add_distrib,minus_sum h2 minus,add_zero,←Finset.mul_sum,all_sum ch h2 minus d hd] at eq
  exact eq

end BSDQuadraticCount

namespace BSDQuadraticField
variable {F K : Type*} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

theorem exponent_half {q : ℕ} (hodd : q % 4 = 3) :
    q^2/2 = (q+1)*(q/2) := by
  let k := q/2
  have h : q = 2*k+1 := by dsimp [k]; omega
  have t : q^2 = 2*((q+1)*k)+1 := by
    calc
      _ = (2*k+1)^2 := by rw [←h]
      _ = 2*((2*k+1+1)*k)+1 := by ring
      _ = _ := by rw [←h]
  change q^2/2 = (q+1)*k
  omega

theorem character_of_norm [DecidableEq F] [DecidableEq K] (chF : ringChar F≠2) (chK : ringChar K≠2)
    (inert : Fintype.card F % 4=3) (size : Fintype.card K=Fintype.card F^2)
    {z : K} {m : F} (norm : algebraMap F K m = z^(Fintype.card F+1)) :
    quadraticChar K z = quadraticChar F m := by
  by_cases nz : z=0
  · subst z
    have hm : m=0 := (algebraMap F K).injective (by simpa using norm)
    simp [hm]
  have nn : m≠0 := by intro hm; rw [hm,map_zero] at norm; exact (pow_ne_zero _ nz) norm.symm
  rw [quadraticChar_eq_pow_of_char_ne_two chK nz,quadraticChar_eq_pow_of_char_ne_two chF nn]
  have eq : z^(Fintype.card K/2) = algebraMap F K (m^(Fintype.card F/2)) := by
    rw [size,exponent_half inert,pow_mul,map_pow,norm]
  simp only [eq,map_eq_one_iff _ (algebraMap F K).injective]

theorem coords (ch : (2:K)≠0) (inert : Fintype.card F % 4=3)
    (size : Fintype.card K=Fintype.card F^2) (i : K) (hi : i^2 = -1) :
    Function.Bijective (fun z:F×F => algebraMap F K z.1 + i*algebraMap F K z.2) ∧
    ∀ u v:F,(algebraMap F K u+i*algebraMap F K v)^(Fintype.card F+1) =
      algebraMap F K (u^2+v^2) := by
  classical
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  have fi : σ i = -i := by
    change i^(Fintype.card F) = -i
    have e : Fintype.card F = 4*(Fintype.card F/4)+3 := by omega
    have four : i^4=1 := by calc
      _ = (i^2)^2 := by ring
      _ = 1 := by simp [hi]
    conv_lhs => rw [e,pow_add,pow_mul,four,one_pow,one_mul,pow_succ,hi,neg_one_mul]
  have conj (a b:F) : σ (algebraMap F K a+i*algebraMap F K b) =
      algebraMap F K a - i*algebraMap F K b := by
    rw [map_add,map_mul,σ.commutes,σ.commutes,fi]; ring
  constructor
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_prod,size,pow_two]⟩
    rintro ⟨a,b⟩ ⟨c,d⟩ equal
    change algebraMap F K a + i*algebraMap F K b = algebraMap F K c + i*algebraMap F K d at equal
    have dual := congrArg σ equal
    rw [conj,conj] at dual
    have hreal : (2:K)*algebraMap F K a = 2*algebraMap F K c := by linear_combination equal+dual
    have him : (2*i)*algebraMap F K b = (2*i)*algebraMap F K d := by linear_combination equal-dual
    have ni : i≠0 := by rintro rfl; simp at hi
    exact Prod.ext ((algebraMap F K).injective (mul_left_cancel₀ ch hreal))
      ((algebraMap F K).injective (mul_left_cancel₀ (mul_ne_zero ch ni) him))
  · intro u v
    rw [pow_succ]
    change σ _ * _ = _
    rw [conj,map_add,map_pow,map_pow]
    linear_combination -(algebraMap F K v)^2*hi

end BSDQuadraticField

namespace BSDQuadraticCount
open WeierstrassCurve WeierstrassCurve.Affine Finset
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

theorem quadratic_trace [DecidableEq K] (inert : Fintype.card F % 4 = 3)
    (size : Fintype.card K=Fintype.card F^2) (d:F) (hd:d≠0) :
    (∑ z : K, quadraticChar K (cubic (algebraMap F K d) z)) = 2 * Fintype.card F := by
  classical
  have chF : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    omega
  have chK : ringChar K ≠ 2 := by rwa [← Algebra.ringChar_eq F K]
  have h2F : (2:F)≠0 := fun hz => chF (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using hz))
  have h2K : (2:K)≠0 := fun hz => chK (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using hz))
  have ex : Fintype.card K % 4 ≠ 3 := by rw [size,Nat.pow_mod,inert]; decide
  obtain ⟨i,hi⟩ := (FiniteField.isSquare_neg_one_iff (F:=K)).mpr ex
  have hi' : i^2 = -1 := by rw [pow_two,←hi]
  obtain ⟨bij,norm⟩ := BSDQuadraticField.coords h2K inert size i hi'
  let φ := algebraMap F K
  let e := Equiv.ofBijective _ bij
  have complete := Equiv.sum_comp e (fun z:K => quadraticChar K (cubic (φ d) z))
  rw [Fintype.sum_prod_type] at complete
  change (∑ u:F,∑ v:F,quadraticChar K (cubic (φ d) (φ u+i*φ v))) = _ at complete
  have one (u v:F) : quadraticChar K (cubic (φ d) (φ u+i*φ v)) =
      quadraticChar F (normCubic d u (v^2)) := by
    apply BSDQuadraticField.character_of_norm chF chK inert size
    have sub : φ u+i*φ v-φ d = φ (u-d)+i*φ v := by rw [map_sub]; ring
    have add : φ u+i*φ v+φ d = φ (u+d)+i*φ v := by rw [map_add]; ring
    change φ (normCubic d u (v^2)) = (cubic (φ d) (φ u+i*φ v))^_
    dsimp only [normCubic,cubic]
    simp only [map_mul,mul_pow,sub,add]
    exact (by dsimp [φ]; rw [norm,norm,norm])
  have minus := quadraticChar_neg_one_iff_not_isSquare.mpr
    (show ¬ IsSquare (-1:F) from fun h => (FiniteField.isSquare_neg_one_iff.mp h) inert)
  rw [←complete]
  simp only [one]
  exact plus_sum chF h2F minus d hd

theorem extension_points (inert : Fintype.card F % 4 = 3) (size : Fintype.card K=Fintype.card F^2)
    (d:F) (hd:d≠0) (W : WeierstrassCurve K) [W.IsElliptic]
    (h1 : W.a₁=0) (h2 : W.a₂=0) (h3 : W.a₃=0) (h4 : W.a₄= -(algebraMap F K d)^2)
    (h6 : W.a₆=0) : Nat.card W.toAffine.Point = (Fintype.card F+1)^2 := by
  classical
  have ch : ringChar K ≠ 2 := by
    rw [← Algebra.ringChar_eq F K]
    intro h
    have := FiniteField.even_card_of_char_two h
    omega
  let g := cubic (algebraMap F K d)
  have ge (x:K) : g x = x^3 + W.a₄*x := by dsimp [g,cubic]; rw [h4]; ring
  let e : W.toAffine.Point ≃ Option (Σ x:K,{y : K // y^2 = g x}) :=
    W.toAffine.pointEquiv.trans ((Equiv.subtypeProdEquivSigmaSubtype W.toAffine.Equation).trans
      (Equiv.sigmaCongrRight fun x => Equiv.subtypeEquivProp (by
        ext y
        simp [equation_iff,ge,h1,h2,h3,h6]))).optionCongr
  have fiber (x : K) : (Fintype.card {y : K // y^2 = g x} : ℤ) = quadraticChar K (g x)+1 := by
    simpa [Fintype.card_subtype] using quadraticChar_card_sqrts ch (g x)
  have total := quadratic_trace (K:=K) inert size d hd
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma]
  zify
  simp only [fiber,Finset.sum_add_distrib,g,total,Finset.sum_const,Finset.card_univ,nsmul_one,size,Nat.cast_pow]
  ring

end BSDQuadraticCount

#print axioms BSDQuadraticCount.extension_points