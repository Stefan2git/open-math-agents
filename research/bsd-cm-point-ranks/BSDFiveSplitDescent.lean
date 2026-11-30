import BSDFiveRationalSquareclasses

namespace BSDFiveDescent
open WeierstrassCurve WeierstrassCurve.Affine Polynomial BSDCMReduction

noncomputable abbrev E := (five ℚ).toAffine
private theorem root_at (r : ℚ) (hr : r=0 ∨ r=5 ∨ r= -5) : E.f.eval r=0 := by
  rcases hr with rfl | rfl | rfl <;> norm_num [eval_f,E,five]

noncomputable def atRoot (r : ℚ) (hr : r=0 ∨ r=5 ∨ r= -5) : E.A →+* ℚ :=
  AdjoinRoot.lift (RingHom.id ℚ) r (by simpa only [eval₂_id] using root_at r hr)

noncomputable def coords : E.A →+* ℚ × ℚ × ℚ :=
  (atRoot 0 (by simp)).prod ((atRoot 5 (by simp)).prod (atRoot (-5) (by simp)))

theorem coords_mk (p : ℚ[X]) : coords (AdjoinRoot.mk E.f p) = (p.eval 0,p.eval 5,p.eval (-5)) := by
  simp only [coords,RingHom.prod_apply,atRoot,AdjoinRoot.lift_mk,eval₂_id]

theorem coords_injective : Function.Injective coords := by
  intro x y he
  obtain ⟨a,b,c,rfl⟩ := E.exists_mk_eq x
  obtain ⟨d,e,f,rfl⟩ := E.exists_mk_eq y
  simp only [coords_mk,Prod.mk.injEq,eval_add,eval_mul,eval_C,eval_X,eval_pow] at he
  obtain ⟨z,p,m⟩ := he
  have hc : c=f := by linarith only [z]
  have ha : a=d := by linarith only [p,m,hc]
  have hb : b=e := by linarith only [p,m,hc]
  rw [ha,hb,hc]

theorem coords_surjective : Function.Surjective coords := by
  rintro ⟨a,b,c⟩
  refine ⟨AdjoinRoot.mk E.f (C ((b+c-2*a)/50) * X^2 + C ((b-c)/10) * X + C a),?_⟩
  rw [coords_mk]
  simp only [Prod.mk.injEq,eval_add,eval_mul,eval_C,eval_X,eval_pow]
  exact ⟨by ring,by ring,by ring⟩

noncomputable def splitCubic : E.A ≃+* ℚ × ℚ × ℚ :=
  RingEquiv.ofBijective coords ⟨coords_injective,coords_surjective⟩

theorem coords_inverse (z : ℚ × ℚ × ℚ) : coords (splitCubic.symm z)=z :=
  splitCubic.apply_symm_apply z

noncomputable def fromTriple (t : ℤ × ℤ × ℤ) : E.A :=
  splitCubic.symm ((t.1:ℚ),(t.2.1:ℚ),(t.2.2:ℚ))

noncomputable def classOfTriple (t : ℤ × ℤ × ℤ) : E.M := by
  classical
  exact if h : IsUnit (fromTriple t) then QuotientGroup.mk h.unit else 1

theorem class_of_coordinates {z : E.A} (hz : IsUnit z) (a b c : ℤ) (u v w : ℚ)
    (hc : coords z=((a:ℚ)*u^2,(b:ℚ)*v^2,(c:ℚ)*w^2)) :
    (QuotientGroup.mk hz.unit : E.M) = classOfTriple (a,b,c) := by
  let t := fromTriple (a,b,c)
  let s := splitCubic.symm (u,v,w)
  have eq : z=t*s^2 := by
    apply coords_injective
    rw [map_mul,map_pow,hc,show coords t = ((a:ℚ),(b:ℚ),(c:ℚ)) from coords_inverse _,
      show coords s = (u,v,w) from coords_inverse _]
    rfl
  have unit : IsUnit (t*s^2) := eq ▸ hz
  have ut : IsUnit t := isUnit_of_mul_isUnit_left unit
  have us : IsUnit s := (isUnit_pow_iff (by decide : (2:ℕ)≠0)).mp (isUnit_of_mul_isUnit_right unit)
  rw [classOfTriple,dif_pos ut,eq_comm]
  apply (Units.modPow.mk_eq_mk_iff 2).mpr
  exact ⟨us.unit,Units.ext (by simpa only [Units.val_mul,Units.val_pow_eq_pow_val,IsUnit.unit_spec] using eq)⟩

private instance : E.IsCharNeTwoNF := ⟨rfl,rfl⟩
private instance : E.IsElliptic := by
  constructor
  change IsUnit (five ℚ).Δ
  rw [five_delta,isUnit_iff_ne_zero]
  norm_num

noncomputable def possible : Finset E.M := by
  classical
  exact triples.toFinset.image classOfTriple

theorem member {m : E.M} {a b c : ℤ} (ht : (a,b,c) ∈ triples) (h : m=classOfTriple (a,b,c)) :
    m ∈ possible := by
  classical
  exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr ht,h.symm⟩

theorem mu_mem (P : E.Point) : E.μ₀ P ∈ possible := by
  cases P with
  | zero =>
    apply member (a:=1) (b:=1) (c:=1) (by decide)
    change (1 : E.M) = _
    simpa using class_of_coordinates (z:=1) isUnit_one 1 1 1 1 1 1 (by simp; rfl)
  | some x y h =>
    rw [μ₀_some]
    by_cases z : x=0
    · subst x
      rw [μX_of_eval_f_eq_zero (root_at 0 (by simp))]
      apply member (a:= -1) (b:= -5) (c:=5) (by decide)
      apply class_of_coordinates _ _ _ _ 5 1 1
      rw [coords_mk]
      norm_num [fCofactor,E,five]
    by_cases f : x=5
    · subst x
      rw [μX_of_eval_f_eq_zero (root_at 5 (by simp))]
      apply member (a:=5) (b:=2) (c:=10) (by decide)
      apply class_of_coordinates _ _ _ _ 1 5 1
      rw [coords_mk]
      norm_num [fCofactor,E,five]
    by_cases n : x= -5
    · subst x
      rw [μX_of_eval_f_eq_zero (root_at (-5) (by simp))]
      apply member (a:= -5) (b:= -10) (c:=2) (by decide)
      apply class_of_coordinates _ _ _ _ 1 1 5
      rw [coords_mk]
      norm_num [fCofactor,E,five]
    have hm : x-5 ≠ 0 := sub_ne_zero.mpr f
    have hp : x+5 ≠ 0 := by exact fun h => n (by linarith)
    have cubic : E.f.eval x=x*(x-5)*(x+5) := by rw [eval_f]; change x^3+0*x^2+(-25)*x+0=_; ring
    have eq := ((E.equation_iff_eval_f_eq_sq x y).mp h.1).symm.trans cubic
    obtain ⟨a,b,c,ht,u,v,w,hu,hv,hw⟩ := point_classes x y z hm hp eq
    rw [μX_of_eval_f_ne_zero (cubic ▸ mul_ne_zero (mul_ne_zero z hm) hp)]
    apply member ht
    apply class_of_coordinates _ _ _ _ u v w
    simpa only [coords_mk,eval_sub,eval_C,eval_X,sub_zero,sub_neg_eq_add,Prod.mk.injEq] using
      (show x=(a:ℚ)*u^2 ∧ x-5=(b:ℚ)*v^2 ∧ x+5=(c:ℚ)*w^2 from ⟨hu,hv,hw⟩)

theorem card_mu_le : Nat.card E.μ.range ≤ 8 := by
  classical
  have mem (m : E.μ.range) : m.val ∈ possible := by
    obtain ⟨P,h⟩ := m.property
    rw [←h]
    exact mu_mem P.toAdd
  let f : E.μ.range → ↥possible := fun m => ⟨m.val,mem m⟩
  have inj : Function.Injective f := fun x y h => Subtype.ext (congrArg (fun (m : ↥possible) => m.val) h)
  calc
    Nat.card E.μ.range ≤ Nat.card ↥possible := Nat.card_le_card_of_injective f inj
    _ = possible.card := by simp [Nat.card_eq_fintype_card]
    _ ≤ triples.toFinset.card := Finset.card_image_le
    _ = 8 := by decide

#print axioms mu_mem
#print axioms card_mu_le

#print axioms splitCubic
#print axioms class_of_coordinates
end BSDFiveDescent