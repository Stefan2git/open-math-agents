import Mathlib

/-!
Coordinate changes and local Euler factors for the congruent-number family.
The model-independence theorem works in all residue characteristics: a monic
quartic for the translation parameter follows from the b6 and b8 identities.
We also compute the inert and split good factors under their residue conditions,
and the actual 2-adic and 5-adic factors of y²=x³−25x.
-/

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

namespace BSDInertCM
open WeierstrassCurve WeierstrassCurve.Affine

theorem trace_zero {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic]
    (h1 : W.a₁=0) (h2 : W.a₂=0) (h3 : W.a₃=0) (h6 : W.a₆=0)
    (inert : Fintype.card F % 4 = 3) : Nat.card W.toAffine.Point = Fintype.card F + 1 := by
  classical
  let g (x : F) := x^3 + W.a₄*x
  have ch : ringChar F ≠ 2 := by
    intro eq
    have even := FiniteField.even_card_of_char_two eq
    have odd := Nat.odd_of_mod_four_eq_three inert
    omega
  have nonsquare : ¬ IsSquare (-1:F) := fun yes => (FiniteField.isSquare_neg_one_iff.mp yes) inert
  have minus : quadraticChar F (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr nonsquare
  have odd (x : F) : quadraticChar F (g (-x)) = -quadraticChar F (g x) := by
    have eq : g (-x) = -1*g x := by dsimp [g]; ring
    rw [eq,map_mul,minus,neg_one_mul]
  have total : ∑ x : F, quadraticChar F (g x) = 0 := by
    have eq := Equiv.sum_comp (Equiv.neg F) (fun x => quadraticChar F (g x))
    change (∑ x : F, quadraticChar F (g (-x))) = ∑ x : F, quadraticChar F (g x) at eq
    simp only [odd,Finset.sum_neg_distrib] at eq
    omega
  let e : W.toAffine.Point ≃ Option (Σ x:F,{y : F // y^2 = g x}) :=
    W.toAffine.pointEquiv.trans ((Equiv.subtypeProdEquivSigmaSubtype W.toAffine.Equation).trans
      (Equiv.sigmaCongrRight fun x => Equiv.subtypeEquivProp (by
        ext y
        simp [equation_iff,g,h1,h2,h3,h6]))).optionCongr
  have fiber (x : F) : (Fintype.card {y : F // y^2 = g x} : ℤ) = quadraticChar F (g x) + 1 := by
    simpa [Fintype.card_subtype] using quadraticChar_card_sqrts ch (g x)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma]
  congr 1
  exact_mod_cast (show (∑ x:F,(Fintype.card {y : F // y^2=g x}:ℤ)) = (Fintype.card F:ℤ) by
    simp only [fiber,Finset.sum_add_distrib,total,zero_add,Finset.sum_const,
      Finset.card_univ, nsmul_one])

#print axioms trace_zero
end BSDInertCM

namespace BSDGoodModel
open WeierstrassCurve WeierstrassCurve.Affine

/-- The underlying point bijection for a change of variables, without needing the group law.
The equation calculation is from the coordinate-change proof in open-math-agents PR 134686. -/
theorem card_change {k : Type*} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
    (C : VariableChange k) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  classical
  let u : k := C.u
  have hu : u ≠ 0 := C.u.ne_zero
  let e : k × k ≃ k × k := {
    toFun := fun (x,y) => (u^2*x+C.r,u^3*y+u^2*C.s*x+C.t)
    invFun := fun (x,y) => ((x-C.r)/u^2,(y-C.s*(x-C.r)-C.t)/u^3)
    left_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> field_simp <;> ring
    right_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> field_simp <;> ring }
  have criterion (p : k × k) : (C • W).toAffine.Equation p.1 p.2 ↔
      W.toAffine.Equation (e p).1 (e p).2 := by
    rcases p with ⟨x,y⟩
    change (C • W).toAffine.Equation x y ↔ W.toAffine.Equation ((C.u:k)^2*x+C.r)
      ((C.u:k)^3*y+(C.u:k)^2*C.s*x+C.t)
    have h : (C.u : k) ≠ 0 := C.u.ne_zero
    simp only [equation_iff',variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,Units.val_inv_eq_inv_val,field]
    constructor <;> intro H <;> linear_combination H
  let equiv : {p : k × k // (C • W).toAffine.Equation p.1 p.2} ≃
      {p : k × k // W.toAffine.Equation p.1 p.2} := e.subtypeEquiv criterion
  exact Nat.card_congr ((C • W).toAffine.pointEquiv.trans
    (equiv.optionCongr.trans W.toAffine.pointEquiv.symm))

#print axioms card_change
end BSDGoodModel

namespace BSDIntegralChange
open WeierstrassCurve Polynomial

variable {R K : Type*} [CommRing R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]

private theorem lift_quartic (a b c : R) (x : K)
    (h : x^4 + (algebraMap R K a*x^2 + algebraMap R K b*x + algebraMap R K c)=0) :
    ∃ y : R, algebraMap R K y=x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨X^4 + (C a*X^2+C b*X+C c), monic_X_pow_add (by compute_degree!),?_⟩
  simpa using h

private theorem lift_quadratic (a b : R) (x : K)
    (h : x^2 + (algebraMap R K a*x + algebraMap R K b) = 0) :
    ∃ y : R, algebraMap R K y=x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨X^2 + (C a*X+C b),monic_X_pow_add (by compute_degree!),?_⟩
  simpa using h

/-- Two integral Weierstrass equations related over the fraction field by a change whose
scaling is a unit of the base ring are already related by that change over the base.
Eliminating the cubic term between the b₆ and b₈ transformations gives a monic
quartic for the translation r in every residue characteristic. -/
theorem lift_change (E M : WeierstrassCurve R) (C : VariableChange K) (v : Rˣ)
    (hv : algebraMap R K (v:R) = (C.u:K))
    (change_eq : M.map (algebraMap R K) = C • E.map (algebraMap R K)) :
    ∃ D : VariableChange R, D.map (algebraMap R K)=C := by
  let φ := algebraMap R K
  have weight (n : ℕ) (a b : K) (h : a = (↑C.u⁻¹:K)^n*b) : (C.u:K)^n*a=b := by
    rw [h,←mul_assoc,←mul_pow,Units.mul_inv,one_pow,one_mul]
  have b6 : (C.u:K)^6 * φ M.b₆ = φ E.b₆ + 2*C.r*φ E.b₄+C.r^2*φ E.b₂+4*C.r^3 := by
    apply weight
    rw [← map_b₆,change_eq,variableChange_b₆,map_b₆,map_b₄,map_b₂]
  have b8 : (C.u:K)^8 * φ M.b₈ = φ E.b₈+3*C.r*φ E.b₆+3*C.r^2*φ E.b₄+C.r^3*φ E.b₂+3*C.r^4 := by
    apply weight
    rw [← map_b₈,change_eq,variableChange_b₈,map_b₈,map_b₆,map_b₄,map_b₂]
  obtain ⟨r,hr⟩ := lift_quartic (-E.b₄) (-(2*E.b₆+(v:R)^6*M.b₆))
    ((v:R)^8*M.b₈-E.b₈) C.r (by
      simp only [map_neg,map_add,map_sub,map_mul,map_pow,map_ofNat,hv]
      dsimp only [φ] at b6 b8
      linear_combination b8 - C.r*b6)
  have a2 : (C.u:K)^2 * φ M.a₂ = φ E.a₂-C.s*φ E.a₁+3*C.r-C.s^2 := by
    apply weight
    change (M.map φ).a₂ = _
    rw [change_eq,variableChange_a₂]
    rfl
  obtain ⟨s,hs⟩ := lift_quadratic E.a₁ ((v:R)^2*M.a₂-E.a₂-3*r) C.s (by
    simp only [map_sub,map_mul,map_pow,map_ofNat,hv,hr]
    dsimp only [φ] at a2
    linear_combination a2)
  have a6 : (C.u:K)^6 * φ M.a₆ = φ E.a₆+C.r*φ E.a₄+C.r^2*φ E.a₂+C.r^3
      -C.t*φ E.a₃-C.t^2-C.r*C.t*φ E.a₁ := by
    apply weight
    change (M.map φ).a₆ = _
    rw [change_eq,variableChange_a₆]
    rfl
  obtain ⟨t,ht⟩ := lift_quadratic (E.a₃+r*E.a₁)
    ((v:R)^6*M.a₆-E.a₆-r*E.a₄-r^2*E.a₂-r^3) C.t (by
      simp only [map_add,map_sub,map_mul,map_pow,hv,hr]
      dsimp only [φ] at a6
      linear_combination a6)
  use ⟨v,r,s,t⟩
  apply VariableChange.ext
  · apply Units.ext
    exact hv
  · exact hr
  · exact hs
  · exact ht

#print axioms lift_change
end BSDIntegralChange

namespace BSDIntegralChange
open WeierstrassCurve

/-- A change between integral equations with unit discriminant extends uniquely
in its coordinates across an integrally closed base ring. -/
theorem descend_smooth_change {R K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] (E M : WeierstrassCurve R)
    [E.IsElliptic] [M.IsElliptic] (C : VariableChange K)
    (change_eq : M.map (algebraMap R K) = C • E.map (algebraMap R K)) :
    ∃ D : VariableChange R, D.map (algebraMap R K)=C ∧ D • E=M := by
  let φ := algebraMap R K
  let U := M.Δ' * E.Δ'⁻¹
  let t : K := (C.u:K)⁻¹
  have disc : t^12 * φ E.Δ = φ M.Δ := by
    calc
      _ = (C • E.map φ).Δ := by rw [variableChange_Δ,map_Δ]; simp [t]
      _ = _ := by rw [←change_eq,map_Δ]
  have ne : φ E.Δ ≠ 0 := (E.isUnit_Δ.map φ).ne_zero
  have inv : φ (↑E.Δ'⁻¹ : R) = (φ E.Δ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,← E.coe_Δ',Units.inv_mul,map_one]
  have power : t^12 = φ (U:R) := by
    simp only [U,Units.val_mul,map_mul,M.coe_Δ',inv,←disc]
    field_simp
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0<12) (show _root_.IsIntegral R (t^12) by rw [power]; exact isIntegral_algebraMap)
  have rp : r^12=(U:R) := (IsFractionRing.injective R K) (by rw [map_pow,hr,power])
  have ur : IsUnit r := (isUnit_pow_iff (by decide : 12≠0)).mp (rp ▸ U.isUnit)
  have hmap : Units.map φ.toMonoidHom ur.unit = C.u⁻¹ := by
    apply Units.ext
    simpa [φ,t] using hr
  have hv : φ (↑ur.unit⁻¹:R) = (C.u:K) := by
    change (↑(Units.map φ.toMonoidHom ur.unit⁻¹):K) = (C.u:K)
    rw [map_inv,hmap,inv_inv]
  obtain ⟨D,hD⟩ := lift_change E M C ur.unit⁻¹ hv change_eq
  refine ⟨D,hD,?_⟩
  apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
  dsimp only
  rw [← map_variableChange,hD,← change_eq]

#print axioms descend_smooth_change
end BSDIntegralChange

namespace BSDIntegralChange
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum Polynomial IsLocalRing

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

/-- The special fiber of any everywhere smooth integral model agrees with the special
fiber of the chosen minimal model up to a change of Weierstrass variables. -/
theorem minimal_special_fiber (E : WeierstrassCurve R) [E.IsElliptic] :
    let V := (E.map (algebraMap R K)).minimal R
    V.HasGoodReduction R ∧ ∃ L : VariableChange (ResidueField R),
      L • E.map (residue R) = V.reduction R := by
  classical
  let φ := algebraMap R K
  let W := E.map φ
  let C := (W.exists_isMinimal R).choose
  let V := W.minimal R
  let M := integralModel R V
  let p := IsDiscreteValuationRing.maximalIdeal R
  have intW : WeierstrassCurve.IsIntegral R W := ⟨⟨E,rfl⟩⟩
  let _ := intW
  have maxW : p.valuation K W.Δ = 1 := by
    change p.valuation K (E.map φ).Δ = 1
    rw [map_Δ]
    apply (valuation_eq_one_iff_notMem (K:=K) (v:=p)).mpr
    change E.Δ ∉ IsLocalRing.maximalIdeal R
    simpa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] using E.isUnit_Δ
  have eqV : V = C • W := rfl
  have back : C⁻¹ • V = W := by rw [eqV,inv_smul_smul]
  have ints : WeierstrassCurve.IsIntegral R (C⁻¹ • V) := back.symm ▸ intW
  have comp := (IsMinimal.val_Δ_maximal (R:=R) (W:=V)).2 ints
  dsimp only at comp
  rw [back,one_smul] at comp
  have aw : (valuation_Δ_aux R W).val=1 := (valuation_Δ_aux_eq_of_isIntegral R W).trans maxW
  have le : valuation_Δ_aux R V ≤ valuation_Δ_aux R W := by
    change (valuation_Δ_aux R V).val ≤ (valuation_Δ_aux R W).val
    rw [aw]; exact (valuation_Δ_aux R V).property
  have maxV : p.valuation K V.Δ = 1 := by
    rw [← valuation_Δ_aux_eq_of_isIntegral R V,le_antisymm le (comp le),aw]
  have good : V.HasGoodReduction R := { goodReduction := maxV }
  have um : IsUnit M.Δ := by
    have valM : p.valuation K (φ M.Δ)=1 := by rw [integralModel_Δ_eq]; exact maxV
    have non := (valuation_eq_one_iff_notMem (K:=K) (v:=p)).mp valM
    change M.Δ ∉ IsLocalRing.maximalIdeal R at non
    simpa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] using non
  let _ : M.IsElliptic := ⟨um⟩
  have change_eq : M.map φ = C • E.map φ := baseChange_integralModel_eq R V
  obtain ⟨D,_,hD⟩ := descend_smooth_change E M C change_eq
  refine ⟨good,D.map (residue R),?_⟩
  rw [map_variableChange,hD]
  rfl

/-- The good local polynomial can be read off directly from a smooth integral equation
in every residue characteristic, including two and three. -/
theorem polynomial_of_integral (E : WeierstrassCurve R) [E.IsElliptic] :
    (E.map (algebraMap R K)).localPolynomial R =
      1 - C ((Nat.card (ResidueField R):ℤ)+1-Nat.card (E.map (residue R)).toAffine.Point)*X
      + C (Nat.card (ResidueField R):ℤ)*X^2 := by
  classical
  obtain ⟨good,L,hL⟩ := minimal_special_fiber (K:=K) E
  have pts : Nat.card (((E.map (algebraMap R K)).minimal R).reduction R).toAffine.Point =
      Nat.card (E.map (residue R)).toAffine.Point := by
    rw [←hL]
    exact BSDGoodModel.card_change _ L
  simp [localPolynomial,good,pts]

/-- A good integral model of the indicated CM form acquires a square local factor over
a quadratic residue extension at q congruent to three modulo four. -/
theorem polynomial_inert_extension {F : Type*} [Field F] [Fintype F] [Fintype (ResidueField R)]
    [Algebra F (ResidueField R)] (inert : Fintype.card F % 4=3)
    (size : Fintype.card (ResidueField R)=Fintype.card F^2)
    (d:F) (hd:d≠0) (E : WeierstrassCurve R) [E.IsElliptic]
    (h1' : (E.map (residue R)).a₁=0) (h2' : (E.map (residue R)).a₂=0)
    (h3' : (E.map (residue R)).a₃=0)
    (h4' : (E.map (residue R)).a₄= -(algebraMap F (ResidueField R) d)^2)
    (h6' : (E.map (residue R)).a₆=0) :
    (E.map (algebraMap R K)).localPolynomial R = (1 + C (Fintype.card F : ℤ)*X)^2 := by
  classical
  have points := BSDQuadraticCount.extension_points inert size d hd (E.map (residue R))
    h1' h2' h3' h4' h6'
  rw [polynomial_of_integral E,points,Nat.card_eq_fintype_card,size]
  push_cast
  simp only [map_sub,map_add,map_pow,map_one]
  ring


#print axioms minimal_special_fiber
#print axioms polynomial_of_integral
#print axioms polynomial_inert_extension
end BSDIntegralChange

namespace BSDResidueTransport
open WeierstrassCurve WeierstrassCurve.Affine

/-- Nonsingular rational points, including infinity, are preserved by an
isomorphism of coefficient fields, also for singular special fibers. -/
theorem card_map_equiv {k l : Type*} [Field k] [Field l]
    (E : WeierstrassCurve k) (f : k ≃+* l) :
    Nat.card E.toAffine.Point = Nat.card (E.map f.toRingHom).toAffine.Point := by
  let e := f.toEquiv.prodCongr f.toEquiv
  have criterion (p : k × k) : E.toAffine.Nonsingular p.1 p.2 ↔
      (E.map f.toRingHom).toAffine.Nonsingular (e p).1 (e p).2 := by
    exact (E.toAffine.map_nonsingular (f:=f.toRingHom) f.injective p.1 p.2).symm
  let p : {p : k × k // E.toAffine.Nonsingular p.1 p.2} ≃
      {p : l × l // (E.map f.toRingHom).toAffine.Nonsingular p.1 p.2} :=
    e.subtypeEquiv criterion
  exact Nat.card_congr (E.toAffine.nonsingularPointEquiv.trans
    (p.optionCongr.trans (E.map f.toRingHom).toAffine.nonsingularPointEquiv.symm))

#print axioms card_map_equiv
end BSDResidueTransport

namespace BSDIntegralChange
open WeierstrassCurve Polynomial IsLocalRing

/-- Good local factors coincide whenever the two special fibers agree over an
isomorphism of the residue fields. This covers residue degree one at split places. -/
theorem polynomial_of_residue_equiv {R S K L : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Field L] [Algebra S L] [IsFractionRing S L]
    (E : WeierstrassCurve R) [E.IsElliptic] (M : WeierstrassCurve S) [M.IsElliptic]
    (f : ResidueField R ≃+* ResidueField S)
    (fibers : (E.map (residue R)).map f.toRingHom = M.map (residue S)) :
    (E.map (algebraMap R K)).localPolynomial R = (M.map (algebraMap S L)).localPolynomial S := by
  have points := BSDResidueTransport.card_map_equiv (E.map (residue R)) f
  rw [fibers] at points
  rw [polynomial_of_integral,polynomial_of_integral,Nat.card_congr f.toEquiv,points]

#print axioms polynomial_of_residue_equiv
end BSDIntegralChange

namespace BSDIntegralChange
open WeierstrassCurve Polynomial IsLocalRing

theorem polynomial_inert_base {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Fintype (ResidueField R)]
    (E : WeierstrassCurve R) [E.IsElliptic] (inert : Fintype.card (ResidueField R)%4=3)
    (h1 : (E.map (residue R)).a₁=0) (h2 : (E.map (residue R)).a₂=0)
    (h3 : (E.map (residue R)).a₃=0) (h6 : (E.map (residue R)).a₆=0) :
    (E.map (algebraMap R K)).localPolynomial R = 1+C (Fintype.card (ResidueField R):ℤ)*X^2 := by
  have points := BSDInertCM.trace_zero (E.map (residue R)) h1 h2 h3 h6 inert
  rw [polynomial_of_integral,points,Nat.card_eq_fintype_card]
  simp

/-- The substitution for a prime of residue degree two. -/
theorem inert_comp_square (q : ℤ) :
    ((1+C q*X)^2).comp (X^2) = (1+C q*X^2)^2 := by
  simp

#print axioms polynomial_inert_base
#print axioms inert_comp_square
end BSDIntegralChange

namespace BSDCMReduction
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

/-- A discriminant order indivisible by 12 obstructs good reduction for the curve
itself; the initial Weierstrass equation need not be minimal. -/
theorem bad_of_order (W : WeierstrassCurve K)
    (order : ¬ (12:ℤ) ∣ WithZero.log ((IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ)) :
    ¬ (W.minimal R).HasGoodReduction R := by
  intro good
  let C := (W.exists_isMinimal R).choose
  let V := W.minimal R
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have eqV : V = C • W := rfl
  have back : C⁻¹ • V = W := by rw [eqV,inv_smul_smul]
  have vd : v V.Δ = 1 := good.goodReduction
  have ord : v W.Δ = v (↑C⁻¹.u⁻¹:K)^12 := by
    rw [←back,variableChange_Δ,map_mul,map_pow,vd,mul_one]
  apply order
  change (12:ℤ) ∣ WithZero.log (v W.Δ)
  rw [ord,WithZero.log_pow]
  exact ⟨WithZero.log (v (↑C⁻¹.u⁻¹:K)),by simp only [nsmul_eq_mul,Nat.cast_ofNat]⟩

/-- At a bad prime a curve with c₆=0 cannot have multiplicative reduction:
the identity c₄³=1728Δ forces the valuation of c₄ to be below one. -/
theorem localPolynomial_of_bad_cm (W : WeierstrassCurve K) (cm : W.c₆=0)
    (bad : ¬ (W.minimal R).HasGoodReduction R) : W.localPolynomial R = 1 := by
  classical
  let V := W.minimal R
  let p := IsDiscreteValuationRing.maximalIdeal R
  let v := p.valuation K
  have c6 : V.c₆=0 := by
    dsimp [V,minimal]
    rw [variableChange_c₆,cm,mul_zero]
  have nom : ¬ V.HasMultiplicativeReduction R := by
    intro hm
    have small : v V.Δ < 1 := hm.badReduction
    have unit : v V.c₄ = 1 := hm.multiplicativeReduction
    have bound : v (1728:K) ≤ 1 := by
      have h := p.valuation_le_one (K:=K) (1728:R)
      change v (algebraMap R K (1728:R)) ≤ 1 at h
      simpa only [map_ofNat] using h
    have eq := congrArg v V.c_relation
    rw [c6,zero_pow (by decide),sub_zero,map_pow,unit,one_pow,map_mul] at eq
    have lt : v (1728:K)*v V.Δ < 1 := calc
      _ ≤ 1*v V.Δ := by gcongr
      _ < 1 := by simpa using small
    exact lt.ne eq
  have nos : ¬ V.HasSplitMultiplicativeReduction R := fun h => nom h.toHasMultiplicativeReduction
  simp [localPolynomial,bad,show ¬ (W.minimal R).HasSplitMultiplicativeReduction R from nos,
    show ¬ (W.minimal R).HasMultiplicativeReduction R from nom]

theorem localPolynomial_of_cm_order (W : WeierstrassCurve K) (cm : W.c₆=0)
    (order : ¬ (12:ℤ) ∣ WithZero.log ((IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ)) :
    W.localPolynomial R=1 := localPolynomial_of_bad_cm W cm (bad_of_order W order)

#print axioms bad_of_order
#print axioms localPolynomial_of_cm_order
end BSDCMReduction

namespace BSDCMReduction
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

/-- The congruent-number curve of parameter five. -/
def five (K : Type*) [CommRing K] : WeierstrassCurve K := ⟨0,0,0,-25,0⟩

theorem five_delta (K : Type*) [CommRing K] : (five K).Δ=(10:K)^6 := by
  norm_num [five,Δ,b₂,b₄,b₆,b₈]

theorem five_c6 (K : Type*) [CommRing K] : (five K).c₆=0 := by
  norm_num [five,c₆,b₂,b₄,b₆]

/-- If ten is a uniformizer, the discriminant has order six. -/
theorem polynomial_five_uniformizer {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (h : (IsDiscreteValuationRing.maximalIdeal R).valuation K (10:K)=WithZero.exp (-1:ℤ)) :
    (five K).localPolynomial R = 1 := by
  apply localPolynomial_of_cm_order _ (five_c6 K)
  rw [five_delta,map_pow,h,WithZero.log_pow,WithZero.log_exp]
  decide

private theorem padic_prime (p : ℕ) [Fact p.Prime] :
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (p:ℚ_[p])=WithZero.exp (-1:ℤ) := by
  let v := IsDiscreteValuationRing.maximalIdeal ℤ_[p]
  have h := v.valuation_of_algebraMap (K:=ℚ_[p]) (p:ℤ_[p])
  change v.valuation ℚ_[p] (algebraMap ℤ_[p] ℚ_[p] (p:ℤ_[p]))=_ at h
  rw [map_natCast] at h
  rw [h]
  exact v.intValuation_singleton (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    PadicInt.maximalIdeal_eq_span_p

private theorem padic_unit (p n : ℕ) [Fact p.Prime] (nonzero : (n:ZMod p)≠0) :
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (n:ℚ_[p])=1 := by
  let v := IsDiscreteValuationRing.maximalIdeal ℤ_[p]
  have h := v.valuation_of_algebraMap (K:=ℚ_[p]) (n:ℤ_[p])
  change v.valuation ℚ_[p] (algebraMap ℤ_[p] ℚ_[p] (n:ℤ_[p]))=_ at h
  rw [map_natCast] at h
  rw [h,intValuation_eq_one_iff]
  change (n:ℤ_[p]) ∉ IsLocalRing.maximalIdeal ℤ_[p]
  rw [←PadicInt.ker_toZMod,RingHom.mem_ker,map_natCast]
  exact nonzero

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem five_at_two : (five ℚ_[2]).localPolynomial ℤ_[2]=1 := by
  apply polynomial_five_uniformizer
  rw [show (10:ℚ_[2])=2*5 by norm_num,map_mul]
  have h := padic_prime 2
  have u := padic_unit 2 5 (by decide)
  norm_num at h u
  rw [h,u,mul_one]; simp

theorem five_at_five : (five ℚ_[5]).localPolynomial ℤ_[5]=1 := by
  apply polynomial_five_uniformizer
  rw [show (10:ℚ_[5])=2*5 by norm_num,map_mul]
  have h := padic_prime 5
  have u := padic_unit 5 2 (by decide)
  norm_num at h u
  rw [h,u,one_mul]; simp

#print axioms five_at_two
#print axioms five_at_five
end BSDCMReduction
