import BSDFiveAlgebraicRank

/-! Full 2-descent square classes for the parameter-five congruent-number curve.
We use valuations off 10 and primitive reduction modulo 8. -/

namespace BSDFiveDescent

theorem valuation_even {p : ℕ} [Fact p.Prime] (x b c y : ℚ)
    (hx : x ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hxb : x+b ≠ 0) (hxc : x+c ≠ 0)
    (vb : padicValRat p b = 0) (vc : padicValRat p c = 0)
    (eq : y^2 = x*(x+b)*(x+c)) : Even (padicValRat p x) := by
  by_cases hv : padicValRat p x = 0
  · rw [hv]; exact ⟨0,rfl⟩
  have v₁ := padicValRat.add_eq_min hxb hx hb (vb ▸ hv)
  have v₂ := padicValRat.add_eq_min hxc hx hc (vc ▸ hv)
  rw [vb] at v₁
  rw [vc] at v₂
  have h := congrArg (padicValRat p) eq
  rw [padicValRat.pow,padicValRat.mul (mul_ne_zero hx hxb) hxc,
    padicValRat.mul hx hxb,v₁,v₂] at h
  exact ⟨padicValRat p y - min (padicValRat p x) 0,by push_cast at h; omega⟩

theorem support (x y : ℚ) (hx : x ≠ 0) (hm : x-5 ≠ 0) (hp : x+5 ≠ 0)
    (eq : y^2=x*(x-5)*(x+5)) (p : ℕ) (prime : p.Prime) (good : ¬p∣10) :
    Even (padicValRat p x) ∧ Even (padicValRat p (x-5)) ∧ Even (padicValRat p (x+5)) := by
  let _ : Fact p.Prime := ⟨prime⟩
  have v5 : padicValRat p 5=0 := by
    have v := padicValNat.eq_zero_of_not_dvd (fun h : p∣5 => good (h.trans (by decide)))
    simpa only [←padicValRat.of_nat, Nat.cast_ofNat, Nat.cast_zero] using congrArg (Nat.cast : ℕ → ℤ) v
  have v10 : padicValRat p 10=0 := by
    have v := padicValNat.eq_zero_of_not_dvd good
    simpa only [←padicValRat.of_nat,Nat.cast_ofNat,Nat.cast_zero] using congrArg (Nat.cast : ℕ → ℤ) v
  refine ⟨valuation_even x (-5) 5 y hx (by norm_num) (by norm_num) (by simpa [sub_eq_add_neg] using hm) hp
    (by rwa [padicValRat.neg]) v5 (by convert eq using 1; ring),?_,?_⟩
  · apply valuation_even (x-5) 5 10 y hm (by norm_num) (by norm_num)
      (by convert hx using 1; ring) (by convert hp using 1; ring) v5 v10
    convert eq using 1; ring
  · apply valuation_even (x+5) (-5) (-10) y hp (by norm_num) (by norm_num)
      (by convert hx using 1; ring) (by convert hm using 1; ring)
      (by rwa [padicValRat.neg]) (by rwa [padicValRat.neg])
    convert eq using 1; ring

theorem positive_rep (q : ℚ) (hq : 0<q)
    (even : ∀ p : ℕ, p.Prime → ¬p∣10 → Even (padicValRat p q)) :
    ∃ a : ℕ, a ∣ 10 ∧ ∃ r : ℚ, q=(a:ℚ)*r^2 := by
  have hn : 0 < q.num := Rat.num_pos.mpr hq
  have habs : (q.num.natAbs:ℤ) = q.num := Int.natAbs_of_nonneg hn.le
  have hpos : 0 < q.num.natAbs*q.den := Nat.mul_pos (Int.natAbs_pos.mpr hn.ne') q.den_pos
  obtain ⟨a,b,ha,hb,hab,sqf⟩ := Nat.sq_mul_squarefree_of_pos hpos
  let r : ℚ := b/q.den
  have hd : (q.den:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  have hbq : (b:ℚ)≠0 := by exact_mod_cast hb.ne'
  have hr : r ≠ 0 := div_ne_zero hbq hd
  have ha' : (a:ℚ)≠0 := by exact_mod_cast ha.ne'
  have eq : q=(a:ℚ)*r^2 := by
    have h' : (b:ℚ)^2*a=(q.num.natAbs:ℚ)*q.den := by exact_mod_cast hab
    have h'' : (q.num.natAbs:ℚ)=(q.num:ℚ) := by rw [← Int.cast_natCast (R := ℚ), habs]
    rw [h''] at h'
    calc q = (q.num:ℚ)/q.den := q.num_div_den.symm
         _ = _ := by dsimp [r]; field_simp; linarith only [h']
  refine ⟨a,?_,r,eq⟩
  rw [←Nat.prod_primeFactors_of_squarefree sqf,Nat.prod_primeFactors_dvd_iff (by decide : 10 ≠ 0)]
  intro p hp
  obtain ⟨hp,hpa,-⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.mem_primeFactors.mpr ⟨hp,?_,by decide⟩
  by_contra ng
  let _ : Fact p.Prime := ⟨hp⟩
  have v : padicValRat p (a:ℚ) = 1 := by
    rw [padicValRat.of_nat, ←Nat.factorization_def a hp, Nat.factorization_eq_one_of_squarefree sqf hp hpa]
    rfl
  obtain ⟨k,hk⟩ := even p hp ng
  rw [eq,padicValRat.mul ha' (pow_ne_zero _ hr),v,padicValRat.pow] at hk
  push_cast at hk
  omega

#print axioms support
#print axioms positive_rep
end BSDFiveDescent

namespace BSDFiveDescent

def signed : List ℤ := [1,2,5,10,-1,-2,-5,-10]
def triples : List (ℤ × ℤ × ℤ) :=
  [(1,1,1),(1,5,5),(5,2,10),(5,10,2),(-1,-1,1),(-1,-5,5),(-5,-2,10),(-5,-10,2)]
def squares8 : List ℤ := [0,1,4]

def test8 (a b c : ℤ) : Bool :=
  squares8.any fun u => squares8.any fun v => squares8.any fun w => squares8.any fun d =>
    (u == 1 || v == 1 || w == 1 || d == 1) &&
      ((a*u-b*v-5*d)%8 == 0) && ((c*w-a*u-5*d)%8 == 0)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem eight_classes :
    ∀ a ∈ signed, ∀ b ∈ signed, ∀ c ∈ signed, 0 < c → IsSquare (a*b*c) →
      test8 a b c = true → (a,b,c) ∈ triples := by decide +kernel

theorem square_mod8 (n : ℤ) : n^2%8 ∈ squares8 := by
  have h : n^2%8 = (n%8)^2%8 := ((Int.mod_modEq n 8).pow 2).symm
  rw [h]
  have p := Int.emod_nonneg n (by decide : (8:ℤ) ≠ 0)
  have q := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 8)
  interval_cases (n%8) <;> decide

theorem odd_square_mod8 (n : ℤ) (h : ¬2∣n) : n^2%8 = 1 := by
  have e := Int.emod_nonneg n (by decide : (8:ℤ) ≠ 0)
  have f := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 8)
  have g : n % 2 ≠ 0 := by omega
  have g' : n%8%2 ≠ 0 := by omega
  have red : n^2%8 = (n%8)^2%8 := ((Int.mod_modEq n 8).pow 2).symm
  rw [red]
  interval_cases (n%8) <;> norm_num at *

theorem local_test (a b c u v w d : ℤ)
    (h₁ : a*u^2-b*v^2=5*d^2) (h₂ : c*w^2-a*u^2=5*d^2)
    (hodd : ¬2∣u ∨ ¬2∣v ∨ ¬2∣w ∨ ¬2∣d) : test8 a b c = true := by
  simp only [test8,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  refine ⟨_,square_mod8 u,_,square_mod8 v,_,square_mod8 w,_,square_mod8 d,⟨?_,?_⟩,?_⟩
  · rcases hodd with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (odd_square_mod8 u h)))
    · exact Or.inl (Or.inl (Or.inr (odd_square_mod8 v h)))
    · exact Or.inl (Or.inr (odd_square_mod8 w h))
    · exact Or.inr (odd_square_mod8 d h)
  · have eq : a*u^2-b*v^2-5*d^2 = 0 := by omega
    have h := (((Int.mod_modEq (u^2) 8).mul_left a).sub ((Int.mod_modEq (v^2) 8).mul_left b)).sub ((Int.mod_modEq (d^2) 8).mul_left 5)
    rw [eq] at h
    exact h
  · have eq : c*w^2-a*u^2-5*d^2 = 0 := by omega
    have h := (((Int.mod_modEq (w^2) 8).mul_left c).sub ((Int.mod_modEq (u^2) 8).mul_left a)).sub ((Int.mod_modEq (d^2) 8).mul_left 5)
    rw [eq] at h
    exact h

/-- Remove common powers of two before reducing the homogeneous equations. -/
theorem primitive_test (a b c : ℤ) (u v w d : ℤ) (hd : d ≠ 0)
    (h₁ : a*u^2-b*v^2=5*d^2) (h₂ : c*w^2-a*u^2=5*d^2) : test8 a b c = true := by
  generalize hn : d.natAbs = n
  induction n using Nat.strong_induction_on generalizing u v w d with
  | h n ih =>
    by_cases ho : ¬2∣u ∨ ¬2∣v ∨ ¬2∣w ∨ ¬2∣d
    · exact local_test a b c u v w d h₁ h₂ ho
    push Not at ho
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,⟨d,rfl⟩⟩ := ho
    have nd : d ≠ 0 := fun h => hd (by rw [h,mul_zero])
    have abs : d.natAbs ≠ 0 := fun h => nd (Int.natAbs_eq_zero.mp h)
    have lt : d.natAbs < n := by rw [← hn, Int.natAbs_mul]; change d.natAbs < 2*d.natAbs; omega
    apply ih _ lt u v w d nd _ _ rfl
    · linarith only [show 4 * (a*u^2-b*v^2-5*d^2) = 0 by linear_combination h₁]
    · linarith only [show 4 * (c*w^2-a*u^2-5*d^2) = 0 by linear_combination h₂]

#print axioms eight_classes
#print axioms primitive_test
end BSDFiveDescent

namespace BSDFiveDescent

theorem signed_rep (q : ℚ) (hq : q≠0)
    (even : ∀ p : ℕ, p.Prime → ¬p∣10 → Even (padicValRat p q)) :
    ∃ a ∈ signed, ∃ r : ℚ, q=(a:ℚ)*r^2 := by
  have small : ∀ a ∈ List.range 11, a ∣ 10 → ((a:ℤ) ∈ signed ∧ -(a:ℤ) ∈ signed) := by decide
  rcases lt_or_gt_of_ne hq with neg | pos
  · obtain ⟨a,ha,r,hr⟩ := positive_rep (-q) (by linarith)
      (fun p hp hd => by rw [padicValRat.neg]; exact even p hp hd)
    have m := small a (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide : 0<10) ha; omega)) ha
    exact ⟨-(a:ℤ),m.2,r,by push_cast; linarith⟩
  · obtain ⟨a,ha,r,hr⟩ := positive_rep q pos even
    have m := small a (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide : 0<10) ha; omega)) ha
    exact ⟨a,m.1,r,by simpa using hr⟩

theorem clear_denominators (u v w : ℚ) : ∃ U V W d : ℤ, d ≠ 0 ∧
    (U:ℚ)=u*d ∧ (V:ℚ)=v*d ∧ (W:ℚ)=w*d := by
  have h (t : ℚ) : (t.num:ℚ) = t*t.den := (div_eq_iff (by exact_mod_cast t.den_ne_zero)).mp t.num_div_den
  refine ⟨u.num*v.den*w.den,v.num*u.den*w.den,w.num*u.den*v.den,(u.den:ℤ)*v.den*w.den,
    mul_ne_zero (mul_ne_zero (by exact_mod_cast u.den_ne_zero) (by exact_mod_cast v.den_ne_zero))
      (by exact_mod_cast w.den_ne_zero),?_,?_,?_⟩
  all_goals push_cast
  · rw [h u]; ring
  · rw [h v]; ring
  · rw [h w]; ring

/-- Away from the three 2-torsion abscissae, every rational point of
y² = x³ − 25x has one of eight triples of rational square classes. -/
theorem point_classes (x y : ℚ) (hx : x ≠ 0) (hm : x-5 ≠ 0) (hp : x+5 ≠ 0)
    (eq : y^2=x*(x-5)*(x+5)) :
    ∃ a b c : ℤ, (a,b,c) ∈ triples ∧ ∃ u v w : ℚ,
      x=(a:ℚ)*u^2 ∧ x-5=(b:ℚ)*v^2 ∧ x+5=(c:ℚ)*w^2 := by
  have H := support x y hx hm hp eq
  obtain ⟨a,ha,u,hu⟩ := signed_rep x hx (fun p pr ng => (H p pr ng).1)
  obtain ⟨b,hb,v,hv⟩ := signed_rep (x-5) hm (fun p pr ng => (H p pr ng).2.1)
  obtain ⟨c,hc,w,hw⟩ := signed_rep (x+5) hp (fun p pr ng => (H p pr ng).2.2)
  have un : u≠0 := by rintro rfl; simp_all
  have vn : v≠0 := by rintro rfl; simp_all
  have wn : w≠0 := by rintro rfl; simp_all
  have pos : 0<x+5 := by
    by_contra! h
    have neg : x+5<0 := lt_of_le_of_ne h hp
    have n := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (show x<0 by linarith)
      (show x-5<0 by linarith)) neg
    linarith [sq_nonneg y]
  have cpos : 0<c := by
    have : (0:ℚ)<c := (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero wn)).mp (hw ▸ pos)
    exact_mod_cast this
  have prod : y^2=(↑(a*b*c):ℚ)*(u*v*w)^2 := by
    calc y^2 = x*(x-5)*(x+5) := eq
         _ = ((a:ℚ)*u^2)*((b:ℚ)*v^2)*((c:ℚ)*w^2) := congrArg₂ (·*·) (congrArg₂ (·*·) hu hv) hw
         _ = _ := by push_cast; ring
  have sq : IsSquare (a*b*c) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨y/(u*v*w),?_⟩
    rw [←sq,div_pow,prod,mul_div_cancel_right₀ _ (pow_ne_zero _ (mul_ne_zero (mul_ne_zero un vn) wn))]
  obtain ⟨U,V,W,d,hd,hU,hV,hW⟩ := clear_denominators u v w
  have e₁ : (a:ℚ)*U^2-(b:ℚ)*V^2=5*(d:ℚ)^2 := by
    rw [hU,hV]; linear_combination (norm := ring) (d:ℚ)^2 * (hv-hu)
  have e₂ : (c:ℚ)*W^2-(a:ℚ)*U^2=5*(d:ℚ)^2 := by
    rw [hU,hW]; linear_combination (norm := ring) (d:ℚ)^2 * (hu-hw)
  exact ⟨a,b,c,eight_classes a ha b hb c hc cpos sq
    (primitive_test a b c U V W d hd (by exact_mod_cast e₁) (by exact_mod_cast e₂)),u,v,w,hu,hv,hw⟩

#print axioms point_classes
end BSDFiveDescent