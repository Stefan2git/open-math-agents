import BSDMordellWeil7
import BSDGaussianAnalyticOrder
import FormalConjectures.Wikipedia.HasseWeil
import Mathlib.FieldTheory.Finite.Extension

/-!
# Quadratic twists, rank descent, and local Euler factors

For an elliptic curve in short Weierstrass form, the Mordell–Weil rank over a
quadratic number field extension is the sum of the two ranks over the base.
Over odd finite fields the proof identifies the orders of the point groups
and the trace of Frobenius in degree two, including residue fields of size
three and five. For a smooth integral short model it then proves the local
Euler factor convolution identity at inert places with nonsquare twist unit.

The global analytic rank comparison in `rank_order_transfer` assumes a
factorization on the half-plane of absolute convergence and both base rank
inequalities. The local theorem is `inert_local_euler_factor`.

The Mordell–Weil dependency was developed by Michael Stoll and Mathlib
contributors and backported in project PR #134686 by @nijv and @joaonevess.
The Hasse bound used here comes from the ATLAS-lean development assembled
by @carterleffen in the adjacent BSDGaussianAnalyticOrder module. See that
file for the underlying source and attribution.

Pinned FormalConjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Use the neighboring research modules and their src directory on LEAN_PATH
after the pinned library paths, with their .olean files already built.
-/

noncomputable section

/- Trace and anti-trace for an involution on a finitely generated abelian group. -/

namespace BSDQuadraticTransfer
theorem rank_le_of_two_comp {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ B]
    (f : A →+ B) (g : B →+ A) (h : ∀ x, g (f x) = x+x) :
    Module.finrank ℤ A ≤ Module.finrank ℤ B := by
  let F := f.toIntLinearMap
  have hk : LinearMap.ker F ≤ Submodule.torsion ℤ A := by
    intro x hx
    have hz : f x = 0 := hx
    apply (Submodule.mem_torsion_iff (R := ℤ) x).mpr
    refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide : (2:ℤ) ≠ 0)⟩, ?_⟩
    change (2:ℤ) • x = 0
    rw [two_zsmul,← h,hz,map_zero]
  calc
    _ = Module.finrank ℤ (A ⧸ LinearMap.ker F) := (finrank_quotient_eq_of_le_torsion hk).symm
    _ = Module.finrank ℤ (LinearMap.range F) := F.quotKerEquivRange.finrank_eq
    _ ≤ _ := Submodule.finrank_le _

theorem product_rank (A B : Type*) [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ A] [Module.Finite ℤ B] :
    Module.finrank ℤ (A × B) = Module.finrank ℤ A + Module.finrank ℤ B := by
  let U := Submodule.torsion ℤ A
  let V := Submodule.torsion ℤ B
  let f := U.mkQ.prodMap V.mkQ
  have sur : Function.Surjective f := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := U.mkQ_surjective x
    obtain ⟨b,rfl⟩ := V.mkQ_surjective y
    exact ⟨(a,b),rfl⟩
  have hk : f.ker ≤ Submodule.torsion ℤ (A × B) := by
    rintro ⟨a,b⟩ h
    have eq : (U.mkQ a,V.mkQ b) = (0,0) := h
    have h₁ := Submodule.Quotient.mk_eq_zero (p := U) |>.mp (congrArg Prod.fst eq)
    have h₂ := Submodule.Quotient.mk_eq_zero (p := V) |>.mp (congrArg Prod.snd eq)
    obtain ⟨c,hc⟩ := (Submodule.mem_torsion_iff (R:=ℤ) a).mp h₁
    obtain ⟨d,hd⟩ := (Submodule.mem_torsion_iff (R:=ℤ) b).mp h₂
    change (c : ℤ) • a = 0 at hc
    change (d : ℤ) • b = 0 at hd
    apply (Submodule.mem_torsion_iff (R:=ℤ) (a,b)).mpr
    refine ⟨c*d,Prod.ext ?_ ?_⟩
    · change ((c:ℤ)*(d:ℤ)) • a = 0
      rw [mul_comm,mul_smul,hc,smul_zero]
    · change ((c:ℤ)*(d:ℤ)) • b = 0
      rw [mul_smul,hd,smul_zero]
  calc
    _ = Module.finrank ℤ ((A × B) ⧸ f.ker) := (finrank_quotient_eq_of_le_torsion hk).symm
    _ = Module.finrank ℤ ((A ⧸ U) × (B ⧸ V)) := (f.quotKerEquivOfSurjective sur).finrank_eq
    _ = _ := by rw [Module.finrank_prod, finrank_quotient_eq_of_le_torsion (le_refl U), finrank_quotient_eq_of_le_torsion (le_refl V)]


variable {M : Type*} [AddCommGroup M]

def plusPart (u : M →ₗ[ℤ] M) := LinearMap.ker (u - LinearMap.id)
def minusPart (u : M →ₗ[ℤ] M) := LinearMap.ker (u + LinearMap.id)

theorem mem_plus {u : M →ₗ[ℤ] M} {x : M} : x ∈ plusPart u ↔ u x = x := by
  change u x - x = 0 ↔ _
  exact sub_eq_zero

theorem mem_minus {u : M →ₗ[ℤ] M} {x : M} : x ∈ minusPart u ↔ u x = -x := by
  change u x + x = 0 ↔ _
  exact add_eq_zero_iff_eq_neg

theorem rank_involution_split [Module.Finite ℤ M] (u : M →ₗ[ℤ] M) (hu : Function.Involutive u) :
    Module.finrank ℤ M = Module.finrank ℤ (plusPart u) + Module.finrank ℤ (minusPart u) := by
  let T : M →+ (plusPart u) × (minusPart u) := {
    toFun := fun x => (⟨x + u x, mem_plus.mpr (by rw [map_add, hu, add_comm])⟩,
      ⟨x - u x, mem_minus.mpr (by rw [map_sub, hu]; abel)⟩)
    map_zero' := by ext <;> simp
    map_add' := by intro a b; apply Prod.ext <;> apply Subtype.ext <;> simp <;> abel }
  let S : (plusPart u) × (minusPart u) →+ M := {
    toFun := fun p => p.1.val + p.2.val
    map_zero' := by simp
    map_add' := by intro p q; simp; abel }
  have st (x : M) : S (T x) = x+x := by
    change (x + u x) + (x - u x) = x + x
    abel
  have ts (p : (plusPart u) × (minusPart u)) : T (S p) = p+p := by
    have h1 := mem_plus.mp p.1.property
    have h2 := mem_minus.mp p.2.property
    apply Prod.ext <;> apply Subtype.ext
    · change (p.1.val+p.2.val) + u (p.1.val+p.2.val) = p.1.val+p.1.val
      rw [map_add,h1,h2]
      abel
    · change (p.1.val+p.2.val) - u (p.1.val+p.2.val) = p.2.val+p.2.val
      rw [map_add,h1,h2]
      abel
  exact (le_antisymm (rank_le_of_two_comp T S st) (rank_le_of_two_comp S T ts)).trans
    (product_rank (plusPart u) (minusPart u))

open Filter
open scoped Topology

theorem rank_le_order_of_quadratic_factors [Module.Finite ℤ M]
    (u : M →ₗ[ℤ] M) (hu : Function.Involutive u) {L F G : ℂ → ℂ}
    (hfactor : L =ᶠ[𝓝[≠] (1 : ℂ)] F * G) (hF : MeromorphicAt F 1) (hG : MeromorphicAt G 1)
    (hplus : (Module.finrank ℤ (plusPart u) : WithTop ℤ) ≤ meromorphicOrderAt F 1)
    (hminus : (Module.finrank ℤ (minusPart u) : WithTop ℤ) ≤ meromorphicOrderAt G 1) :
    (Module.finrank ℤ M : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
  rw [rank_involution_split u hu, Nat.cast_add, meromorphicOrderAt_congr hfactor,
    meromorphicOrderAt_mul hF hG]
  exact add_le_add hplus hminus


end BSDQuadraticTransfer

/- Quadratic twists and the fixed and anti-fixed Mordell–Weil subgroups.
Coordinate-change and Mordell–Weil lemmas are from the project's merged proof
#134686, based on work by Michael Stoll and the Mathlib contributors. -/


namespace BSDTwist

open WeierstrassCurve WeierstrassCurve.Affine BSDQuadraticTransfer

variable {K D : Type*} [Field K] [Field D] [Algebra K D]

def model (A B : K) : WeierstrassCurve K := ⟨0,0,0,A,B⟩

def twist (d A B : K) : WeierstrassCurve K := model (d^2 * A) (d^3 * B)

theorem twist_discriminant (d A B : K) : (twist d A B).Δ = d^6 * (model A B).Δ := by
  simp [twist, model, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem twist_elliptic (d A B : K) (hd : d ≠ 0) [(model A B).IsElliptic] :
    (twist d A B).IsElliptic := by
  constructor
  rw [twist_discriminant]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 hd)).mul (model A B).isUnit_Δ

variable [DecidableEq K] [DecidableEq D]

theorem descent (W : WeierstrassCurve K) (τ : D ≃ₐ[K] D)
    (hfix : ∀ x, τ x = x ↔ ∃ a : K, algebraMap K D a = x) (P : (W.baseChange D).toAffine.Point) :
    Point.map τ.toAlgHom P = P ↔ ∃ Q : (W.baseChange K).toAffine.Point, Point.baseChange K D Q = P := by
  constructor
  · intro h
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y hf =>
      have hxy := Point.some.inj h
      obtain ⟨a,rfl⟩ := (hfix x).mp hxy.1
      obtain ⟨b,rfl⟩ := (hfix y).mp hxy.2
      have hq : (W.baseChange K).toAffine.Nonsingular a b :=
        (W.toAffine.baseChange_nonsingular (Algebra.ofId K D).injective a b).mp hf
      exact ⟨Point.some a b hq,rfl⟩
  · rintro ⟨Q,rfl⟩
    exact Point.map_baseChange τ.toAlgHom Q

omit [DecidableEq K] in
theorem point_involutive (W : WeierstrassCurve K) (τ : D ≃ₐ[K] D)
    (hτ : Function.Involutive τ) : Function.Involutive (Point.map (W' := W) τ.toAlgHom) := by
  intro P
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [Point.map_some,Point.some.injEq,AlgEquiv.coe_toAlgHom]
    exact ⟨hτ x,hτ y⟩

omit [DecidableEq K] in
theorem twist_iso (d A B : K) (hd : d ≠ 0) [(model A B).IsElliptic]
    (r : D) (hr : r^2 = algebraMap K D d) (τ : D ≃ₐ[K] D) (hs : τ r = -r) :
    ∃ e : ((model A B).baseChange D).toAffine.Point ≃+ ((twist d A B).baseChange D).toAffine.Point,
      ∀ P, Point.map τ.toAlgHom (e P) = -e (Point.map τ.toAlgHom P) := by
  have hd' : algebraMap K D d ≠ 0 := (map_ne_zero (algebraMap K D)).mpr hd
  have hr' : r ≠ 0 := by
    intro h
    apply hd'
    rw [← hr,h,zero_pow (by decide : 2 ≠ 0)]
  let _ : (twist d A B).IsElliptic := twist_elliptic d A B hd
  let C : VariableChange D := ⟨Units.mk0 r hr',0,0,0⟩
  let T := (twist d A B).baseChange D
  let W := (model A B).baseChange D
  let _ : T.IsElliptic := by change ((twist d A B).map (algebraMap K D)).IsElliptic; infer_instance
  have hC : C • T = W := by
    ext <;> simp [C,T,W,twist,model,variableChange_def,WeierstrassCurve.baseChange,← hr]
    all_goals field_simp
  let e := (Point.equivOfEq hC.symm).trans (Point.equivVariableChange T C)
  refine ⟨e, ?_⟩
  intro P
  cases P with
  | zero => change Point.map τ.toAlgHom (e 0) = -e (Point.map τ.toAlgHom 0); simp
  | some x y hp =>
    change Point.map τ.toAlgHom (Point.equivVariableChange T C
      (Point.equivOfEq hC.symm (Point.some x y hp))) =
      -Point.equivVariableChange T C (Point.equivOfEq hC.symm (Point.map τ.toAlgHom (Point.some x y hp)))
    rw [Point.equivOfEq_some,Point.equivVariableChange_some,Point.map_some,Point.map_some,
      Point.equivOfEq_some,Point.equivVariableChange_some,Point.neg_some]
    simp only [Point.some.injEq,C,Units.val_mk0,zero_mul,mul_zero,add_zero,negY,
      map_mul,map_pow,AlgEquiv.coe_toAlgHom,hs]
    simp [T,twist,model,WeierstrassCurve.baseChange]
    ring


end BSDTwist

/- The rank formula for a quadratic twist using descent of its anti-fixed points. -/


namespace BSDTwist

open WeierstrassCurve WeierstrassCurve.Affine BSDQuadraticTransfer

def imageEquiv {A M : Type*} [AddCommGroup A] [AddCommGroup M]
    (S : Submodule ℤ M) (j : A →+ M) (hj : Function.Injective j)
    (hr : ∀ x, x ∈ S ↔ ∃ a, j a = x) : S ≃ₗ[ℤ] A := by
  let f := j.toIntLinearMap.codRestrict S (fun a => (hr _).mpr ⟨a,rfl⟩)
  have hi : Function.Injective f := fun a b h => hj (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨a,ha⟩ := (hr _).mp x.property
    exact ⟨a,Subtype.ext ha⟩
  exact (LinearEquiv.ofBijective f ⟨hi,hs⟩).symm

variable {K D : Type*} [Field K] [Field D] [Algebra K D] [DecidableEq K] [DecidableEq D]

theorem descent_equivs (A B d : K) (hd : d ≠ 0) [(model A B).IsElliptic]
    (r : D) (hr : r^2 = algebraMap K D d) (τ : D ≃ₐ[K] D) (hs : τ r = -r)
    (hfix : ∀ x, τ x = x ↔ ∃ a : K, algebraMap K D a = x) :
    let u := (Point.map (W' := model A B) τ.toAlgHom).toIntLinearMap
    Nonempty (plusPart u ≃ₗ[ℤ] ((model A B).baseChange K).toAffine.Point) ∧
    Nonempty (minusPart u ≃ₗ[ℤ] ((twist d A B).baseChange K).toAffine.Point) := by
  let W := model A B
  let T := twist d A B
  let u := (Point.map (W' := W) τ.toAlgHom).toIntLinearMap
  let j := Point.baseChange (W' := W) K D
  let plus : plusPart u ≃ₗ[ℤ] (W.baseChange K).toAffine.Point :=
    imageEquiv _ j (Point.map_injective (Algebra.ofId K D))
      (fun x => mem_plus.trans (descent W τ hfix x))
  obtain ⟨e,he⟩ := twist_iso d A B hd r hr τ hs
  let t := Point.baseChange (W' := T) K D
  let j' := e.symm.toAddMonoidHom.comp t
  have hinj : Function.Injective j' := e.symm.injective.comp (Point.map_injective (Algebra.ofId K D))
  have exchange (P : (W.baseChange D).toAffine.Point) :
      Point.map (W' := T) τ.toAlgHom (e P) = e P ↔ u P = -P := by
    rw [he]
    constructor
    · intro h
      apply e.injective
      rw [map_neg]
      change -e (u P) = e P at h
      exact neg_eq_iff_eq_neg.mp h
    · intro h
      change -e (u P) = e P
      rw [h,map_neg,neg_neg]
  let minus : minusPart u ≃ₗ[ℤ] (T.baseChange K).toAffine.Point := by
    apply imageEquiv _ j' hinj
    intro P
    rw [mem_minus,← exchange,descent T τ hfix]
    exact exists_congr (fun Q => ⟨fun h => by
      change e.symm (t Q) = P
      rw [show t Q = e P from h, e.symm_apply_apply], fun h => by
      change t Q = e P
      rw [← h]
      exact (e.apply_symm_apply _).symm⟩)
  exact ⟨⟨plus⟩,⟨minus⟩⟩

theorem rank_descent (A B d : K) (hd : d ≠ 0) [(model A B).IsElliptic] [NumberField D]
    (r : D) (hr : r^2 = algebraMap K D d) (τ : D ≃ₐ[K] D)
    (hτ : Function.Involutive τ) (hs : τ r = -r)
    (hfix : ∀ x, τ x = x ↔ ∃ a : K, algebraMap K D a = x) :
    Module.finrank ℤ ((model A B).baseChange D).toAffine.Point =
      Module.finrank ℤ ((model A B).baseChange K).toAffine.Point +
      Module.finrank ℤ ((twist d A B).baseChange K).toAffine.Point := by
  let W := model A B
  let T := twist d A B
  let _ : (W.baseChange D).toAffine.IsElliptic := by
    change ((model A B).map (algebraMap K D)).IsElliptic
    infer_instance
  let _ : Module.Finite ℤ (W.baseChange D).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField
  let u := (Point.map (W' := W) τ.toAlgHom).toIntLinearMap
  have hu : Function.Involutive u := point_involutive W τ hτ
  obtain ⟨⟨p⟩,⟨m⟩⟩ := descent_equivs A B d hd r hr τ hs hfix
  exact (rank_involution_split u hu).trans (congrArg₂ (·+·) p.finrank_eq m.finrank_eq)


end BSDTwist

/- Rank decomposition over every quadratic extension of number fields. -/


namespace BSDTwist

open WeierstrassCurve WeierstrassCurve.Affine

variable {K D : Type*} [Field K] [Field D] [Algebra K D]
  [Algebra.IsQuadraticExtension K D]

theorem quadratic_conjugation [Algebra.IsSeparable K D] :
    ∃ τ : D ≃ₐ[K] D, τ ≠ 1 ∧ Function.Involutive τ ∧
      ∀ x, τ x = x ↔ ∃ a : K, algebraMap K D a = x := by
  classical
  have hc : Nat.card (D ≃ₐ[K] D) = 2 :=
    (IsGalois.card_aut_eq_finrank K D).trans (Algebra.IsQuadraticExtension.finrank_eq_two K D)
  obtain ⟨τ, hne, huniq⟩ := (Nat.card_eq_two_iff' (1 : D ≃ₐ[K] D)).mp hc
  have hs : τ^2 = 1 := hc ▸ (pow_card_eq_one' (x := τ))
  refine ⟨τ, hne, fun x => ?_, fun x => ?_⟩
  · exact DFunLike.congr_fun (show τ * τ = 1 by simpa [pow_two] using hs) x
  · constructor
    · intro h
      apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
      intro f
      rcases eq_or_ne f 1 with rfl | hf
      · rfl
      · rw [huniq f hf]
        exact h
    · rintro ⟨a,rfl⟩
      exact τ.commutes a

variable [NumberField K] [NumberField D] [DecidableEq K] [DecidableEq D]

theorem rank_sqrt_extension (A B d : K) [(model A B).IsElliptic]
    (hn : ¬ IsSquare d) (r : D) (hr : r^2 = algebraMap K D d) :
    Module.finrank ℤ ((model A B).baseChange D).toAffine.Point =
      Module.finrank ℤ ((model A B).baseChange K).toAffine.Point +
      Module.finrank ℤ ((twist d A B).baseChange K).toAffine.Point := by
  obtain ⟨τ, _, hτ, hfix⟩ := quadratic_conjugation (K := K) (D := D)
  have he : (τ r)^2 = r^2 := by rw [←map_pow,hr,τ.commutes]
  have hs : τ r = -r := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left (by
    intro h
    obtain ⟨a,ha⟩ := (hfix r).mp h
    apply hn
    refine ⟨a,(algebraMap K D).injective ?_⟩
    rw [map_mul,ha,←hr,pow_two])
  exact rank_descent A B d (fun e => hn ⟨0, by simp [e]⟩) r hr τ hτ hs hfix

theorem rank_quadratic_extension (A B : K) [(model A B).IsElliptic] :
    ∃ d : K, ¬ IsSquare d ∧ (∃ r : D, r^2 = algebraMap K D d) ∧
      Module.finrank ℤ ((model A B).baseChange D).toAffine.Point =
        Module.finrank ℤ ((model A B).baseChange K).toAffine.Point +
        Module.finrank ℤ ((twist d A B).baseChange K).toAffine.Point := by
  classical
  obtain ⟨τ,hne,hτ,hfix⟩ := quadratic_conjugation (K := K) (D := D)
  obtain ⟨x,hx⟩ : ∃ x : D, τ x ≠ x := by
    by_contra! h
    exact hne (AlgEquiv.ext h)
  let r := x - τ x
  have hr : r ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hs : τ r = -r := by change τ (x-τ x) = -(x-τ x); rw [map_sub,hτ]; abel
  obtain ⟨d,hd⟩ := (hfix (r^2)).mp (by rw [map_pow,hs,neg_sq])
  have hn : ¬ IsSquare d := by
    rintro ⟨a,ha⟩
    have he : r^2 = (algebraMap K D a)^2 := by rw [←hd,ha,map_mul,pow_two]
    have hbase : ∃ b : K, algebraMap K D b = r := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
      · exact ⟨a,h.symm⟩
      · exact ⟨-a, by rw [map_neg,h]⟩
    have h := (hfix r).mpr hbase
    rw [hs] at h
    apply hr
    linear_combination -(1/2:D)*h
  exact ⟨d,hn,⟨r,hd.symm⟩,rank_sqrt_extension A B d hn r hd.symm⟩


end BSDTwist

/- Transfer of the one-sided BSD inequality using quadratic base change. -/

namespace BSDTwist

open WeierstrassCurve HasseWeil

variable {K D : Type*} [Field K] [Field D] [Algebra K D] [NumberField K] [NumberField D]
  [Algebra.IsQuadraticExtension K D] [DecidableEq K] [DecidableEq D]

theorem rank_sqrt (A B d : K) [(model A B).IsElliptic] (hn : ¬IsSquare d)
    (r : D) (hr : r^2 = algebraMap K D d) :
    Module.finrank ℤ ((model A B).baseChange D).toAffine.Point =
      Module.finrank ℤ (model A B).toAffine.Point + Module.finrank ℤ (twist d A B).toAffine.Point := by
  have self (W : WeierstrassCurve K) : W.baseChange K = W := W.map_id
  have rk (W : WeierstrassCurve K) : Module.finrank ℤ (W.baseChange K).toAffine.Point =
      Module.finrank ℤ W.toAffine.Point :=
    (Affine.Point.equivOfEq (self W)).toIntLinearEquiv.finrank_eq
  exact (rank_sqrt_extension A B d hn r hr).trans (congrArg₂ (·+·) (rk _) (rk _))

theorem rank_order_transfer (A B d : K) [(model A B).IsElliptic] (hn : ¬IsSquare d)
    (r : D) (hr : r^2 = algebraMap K D d) {L F G : ℂ → ℂ}
    (hL : HasMeromorphicContinuation ((model A B).baseChange D) L)
    (hF : HasMeromorphicContinuation (model A B) F)
    (hG : HasMeromorphicContinuation (twist d A B) G)
    (hfac : ∀ z : ℂ, 3/2 < z.re → ((model A B).baseChange D).LSeries z =
      (model A B).LSeries z * (twist d A B).LSeries z)
    (hp : (Module.finrank ℤ (model A B).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt F 1)
    (hm : (Module.finrank ℤ (twist d A B).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt G 1) :
    (Module.finrank ℤ ((model A B).baseChange D).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
  have hprod : HasMeromorphicContinuation ((model A B).baseChange D) (F * G) := by
    refine ⟨hF.1.mul hG.1, ?_⟩
    intro z hz
    rw [Pi.mul_apply,hF.2 z hz,hG.2 z hz,hfac z hz]
  rw [rank_sqrt A B d hn r hr, Nat.cast_add,
    meromorphicOrderAt_congr (hL.unique hprod 1), meromorphicOrderAt_mul (hF.1 1) (hG.1 1)]
  exact add_le_add hp hm


end BSDTwist

/- The Frobenius trace of the quadratic twist of a short elliptic curve over an odd finite field. -/

namespace BSDTwist

open WeierstrassCurve WeierstrassCurve.Affine

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

noncomputable def trace (W : WeierstrassCurve k) : ℤ := (Fintype.card k : ℤ) + 1 - Nat.card W.toAffine.Point

theorem trace_short (A B : k) [(model A B).IsElliptic] (h2 : ringChar k ≠ 2) :
    trace (model A B) = -∑ x : k, quadraticChar k (x^3+A*x+B) := by
  classical
  let W := model A B
  let g := fun x : k => x^3 + A*x + B
  let e : W.toAffine.Point ≃ Option (Σ x:k,{y : k // y^2 = g x}) :=
    W.toAffine.pointEquiv.trans ((Equiv.subtypeProdEquivSigmaSubtype W.toAffine.Equation).trans
      (Equiv.sigmaCongrRight fun x => Equiv.subtypeEquivProp (by
        ext y
        simp [equation_iff,g,W,model]))).optionCongr
  have fiber (x : k) : (Fintype.card {y : k // y^2 = g x} : ℤ) = quadraticChar k (g x)+1 := by
    simpa [Fintype.card_subtype] using quadraticChar_card_sqrts h2 (g x)
  change (Fintype.card k : ℤ) + 1 - Nat.card W.toAffine.Point = _
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma]
  push_cast
  simp only [fiber, Finset.sum_add_distrib, g, Finset.sum_const, Finset.card_univ, nsmul_one]
  ring

theorem twist_trace (d A B : k) [(model A B).IsElliptic] (hd : d ≠ 0) (h2 : ringChar k ≠ 2) :
    trace (twist d A B) = quadraticChar k d * trace (model A B) := by
  let _ : (model (d^2*A) (d^3*B)).IsElliptic := twist_elliptic d A B hd
  rw [twist, trace_short _ _ h2, trace_short _ _ h2, mul_neg, neg_inj]
  have e := Equiv.sum_comp (Equiv.mulLeft₀ d hd) (fun x : k => quadraticChar k (x^3+d^2*A*x+d^3*B))
  rw [← e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change quadraticChar k ((d*x)^3+d^2*A*(d*x)+d^3*B) = _
  rw [show (d*x)^3+d^2*A*(d*x)+d^3*B = d^2*(d*(x^3+A*x+B)) by ring, map_mul,
    quadraticChar_sq_one' hd, one_mul, map_mul]


end BSDTwist

/- A numerical criterion for recovering the quadratic-extension point count from Hasse's bound
and divisibility by the fixed and anti-fixed subgroups. -/

namespace BSDTwist

theorem full_count_of_hasse {q a b n : ℕ} (hq : 6 ≤ q) (hab : a+b = 2*(q+1))
    (hpos : 0 < a*b) (hn : ((q:ℤ)^2+1-(n:ℤ))^2 ≤ 4*(q:ℤ)^2) (hd : n ∣ a*b) :
    n = a*b := by
  have hsum : (a:ℤ)+b = 2*((q:ℤ)+1) := by exact_mod_cast hab
  have hq' : (6:ℤ) ≤ q := by exact_mod_cast hq
  have cross : (a:ℤ)*b ≤ ((q:ℤ)+1)^2 := by
    have eq := congrArg (fun z : ℤ => z^2) hsum
    nlinarith [sq_nonneg ((a:ℤ)-b)]
  have low : (q:ℤ)^2+1-(n:ℤ) ≤ 2*q := by
    by_contra! bad
    have hit := mul_self_lt_mul_self (by positivity : (0:ℤ) ≤ 2*q) bad
    nlinarith
  have hbig : ((a:ℤ)*b) < 2*(n:ℤ) := by nlinarith [sq_nonneg ((q:ℤ)-6)]
  have hbig' : a*b < 2*n := by exact_mod_cast hbig
  have hnpos : 0 < n := by omega
  obtain ⟨k,hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra h
    have hh : k = 0 := by omega
    simp [hk,hh] at hpos
  have hklt : k < 2 := by
    by_contra h
    have hh := Nat.mul_le_mul_left n (Nat.le_of_not_gt h)
    rw [←hk] at hh
    omega
  have : k = 1 := by omega
  simpa [this] using hk.symm

open BSDQuadraticTransfer

theorem card_dvd_fixed_mul_anti {M : Type*} [AddCommGroup M]
    (u : M →ₗ[ℤ] M) (hu : Function.Involutive u) :
    Nat.card M ∣ Nat.card (plusPart u) * Nat.card (minusPart u) := by
  let f : M →ₗ[ℤ] M := u + LinearMap.id
  have incl : f.range ≤ plusPart u := by
    rintro _ ⟨m,rfl⟩
    apply mem_plus.mpr
    change u (u m + m) = u m + m
    rw [map_add,hu,add_comm]
  have hd : Nat.card f.range ∣ Nat.card (plusPart u) :=
    AddSubgroup.card_dvd_of_le (show f.range.toAddSubgroup ≤ (plusPart u).toAddSubgroup from incl)
  have order : Nat.card M = Nat.card f.range * Nat.card (minusPart u) := calc
    _ = Nat.card (M ⧸ f.ker) * Nat.card f.ker := (Submodule.card_eq_card_quotient_mul_card f.ker).trans (Nat.mul_comm _ _)
    _ = _ := by rw [Nat.card_congr f.quotKerEquivRange.toEquiv]; rfl
  rw [order]
  exact mul_dvd_mul hd (dvd_refl _)


end BSDTwist

/- The degree-two point count of a smooth short elliptic curve over a finite field. -/

namespace BSDTwist

open WeierstrassCurve WeierstrassCurve.Affine BSDQuadraticTransfer

variable {k l : Type*} [Field k] [Field l] [Algebra k l] [Fintype k] [Fintype l]
  [Algebra.IsQuadraticExtension k l] [DecidableEq k] [DecidableEq l]

omit [DecidableEq k] [DecidableEq l] in
theorem quadratic_field_card : Fintype.card l = Fintype.card k ^ 2 := by
  rw [Module.card_eq_pow_finrank (K := k) (V := l), Algebra.IsQuadraticExtension.finrank_eq_two]

theorem extension_count (A B d : k) [(model A B).IsElliptic] (h2 : ringChar k ≠ 2)
    (hq : 6 ≤ Fintype.card k) (hd : ¬IsSquare d) (r : l) (hr : r^2 = algebraMap k l d) :
    Nat.card ((model A B).baseChange l).toAffine.Point =
      Nat.card (model A B).toAffine.Point * Nat.card (twist d A B).toAffine.Point := by
  classical
  have hn : d ≠ 0 := fun h => hd ⟨0, by simp [h]⟩
  obtain ⟨τ,_,hinv,hfixed⟩ := quadratic_conjugation (K := k) (D := l)
  have hsquare : (τ r)^2 = r^2 := by rw [←map_pow,hr,τ.commutes]
  have hs : τ r = -r := (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare).resolve_left (by
    intro h
    obtain ⟨a,ha⟩ := (hfixed r).mp h
    exact hd ⟨a,(algebraMap k l).injective (by rw [map_mul,ha,←hr,pow_two])⟩)
  obtain ⟨⟨p⟩,⟨m⟩⟩ := descent_equivs A B d hn r hr τ hs hfixed
  let W := model A B
  let T := twist d A B
  let u := (Point.map (W' := W) τ.toAlgHom).toIntLinearMap
  have self (V : WeierstrassCurve k) :
      Nat.card (V.baseChange k).toAffine.Point = Nat.card V.toAffine.Point :=
    Nat.card_congr (Point.equivOfEq (show V.baseChange k = V from V.map_id)).toEquiv
  have hp : Nat.card (plusPart u) = Nat.card W.toAffine.Point :=
    (Nat.card_congr p.toEquiv).trans (self W)
  have hm : Nat.card (minusPart u) = Nat.card T.toAffine.Point :=
    (Nat.card_congr m.toEquiv).trans (self T)
  have dvd := card_dvd_fixed_mul_anti u (point_involutive W τ hinv)
  rw [hp,hm] at dvd
  apply full_count_of_hasse (q := Fintype.card k) hq _ _ _ dvd
  · have h := twist_trace d A B hn h2
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr hd, neg_one_mul] at h
    change (Fintype.card k : ℤ) + 1 - Nat.card T.toAffine.Point =
      -((Fintype.card k : ℤ) + 1 - Nat.card W.toAffine.Point) at h
    omega
  · exact Nat.mul_pos Nat.card_pos Nat.card_pos
  · let _ : (W.baseChange l).IsElliptic := by
      change ((model A B).map (algebraMap k l)).IsElliptic
      infer_instance
    have h := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound (W.baseChange l)
    rw [Nat.card_eq_fintype_card (α := l), quadratic_field_card (k := k) (l := l)] at h
    push_cast at h
    exact h


end BSDTwist

/- Frobenius trace and the good Euler polynomial under an inert quadratic base change. -/


namespace BSDTwist

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {k l : Type*} [Field k] [Field l] [Algebra k l] [Fintype k] [Fintype l]
  [Algebra.IsQuadraticExtension k l]

theorem base_square (d : k) (hd : d ≠ 0) (h2 : ringChar k ≠ 2) :
    ∃ r : l, r ^ 2 = algebraMap k l d := by
  let q := Fintype.card k
  have hodd : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two h2
  have h2l : ringChar l ≠ 2 := by
    intro he
    have h := FiniteField.even_card_of_char_two he
    rw [quadratic_field_card (k := k), pow_two, Nat.mul_mod] at h
    change q % 2 = 1 at hodd
    change (q % 2 * (q % 2)) % 2 = 0 at h
    norm_num [hodd] at h
  have hq : q = 2 * (q / 2) + 1 := by omega
  have exp : Fintype.card l / 2 = (q-1)*(q/2+1) := by
    rw [quadratic_field_card (k := k) (l := l)]
    change q^2/2 = (q-1)*(q/2+1)
    have ha : q-1 = 2*(q/2) := by omega
    have hb : q^2 = 2*((2*(q/2))*(q/2+1)) + 1 := by
      calc
        q^2 = (2*(q/2)+1)^2 := congrArg (·^2) hq
        _ = _ := by ring
    rw [ha,hb]
    omega
  have hm := (map_ne_zero (algebraMap k l)).mpr hd
  obtain ⟨r,hr⟩ := (FiniteField.isSquare_iff h2l hm).mpr (by
    rw [exp, pow_mul, ←map_pow, FiniteField.pow_card_sub_one_eq_one d hd, map_one, one_pow])
  exact ⟨r,by rw [pow_two,←hr]⟩

variable [DecidableEq k] [DecidableEq l]

theorem trace_degree_two (A B : k) [(model A B).IsElliptic] (h2 : ringChar k ≠ 2)
    (hq : 6 ≤ Fintype.card k) :
    trace ((model A B).baseChange l) = trace (model A B)^2 - 2 * (Fintype.card k : ℤ) := by
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare h2
  have hn : d ≠ 0 := fun h => hd ⟨0,by simp [h]⟩
  obtain ⟨r,hr⟩ := base_square (l := l) d hn h2
  have hc := extension_count A B d h2 hq hd r hr
  have hχ := twist_trace d A B hn h2
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hd,neg_one_mul] at hχ
  unfold trace at hχ ⊢
  rw [quadratic_field_card (k := k),hc]
  push_cast
  have ht : (Nat.card (twist d A B).toAffine.Point : ℤ) =
      2*((Fintype.card k : ℤ)+1) - Nat.card (model A B).toAffine.Point := by linarith
  rw [ht]
  ring

def goodPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F] (W : WeierstrassCurve F) : ℤ[X] :=
  1 - C (trace W) * X + C (Fintype.card F : ℤ) * X^2

theorem inert_euler_polynomial (d A B : k) [(model A B).IsElliptic] (hd : ¬IsSquare d)
    (h2 : ringChar k ≠ 2) (hq : 6 ≤ Fintype.card k) :
    (goodPoly ((model A B).baseChange l)).comp (X^2) = goodPoly (model A B) * goodPoly (twist d A B) := by
  have hn : d ≠ 0 := fun h => hd ⟨0,by simp [h]⟩
  have hχ := twist_trace d A B hn h2
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hd,neg_one_mul] at hχ
  simp only [goodPoly, add_comp, sub_comp, mul_comp, one_comp, C_comp, X_comp, pow_comp,
    trace_degree_two A B h2 hq, quadratic_field_card (k := k) (l := l), hχ,
    map_sub,map_pow,map_mul,map_ofNat,map_neg,Nat.cast_pow]
  simp only [ofNat_comp]
  ring


end BSDTwist

/- Trace surjectivity over the larger residue fields and descent through an odd cubic extension. -/

namespace BSDTwist

open BSDQuadraticTransfer WeierstrassCurve WeierstrassCurve.Affine

theorem card_eq_iff_trace_onto {M : Type*} [AddCommGroup M] [Finite M]
    (u : M →ₗ[ℤ] M) (hu : Function.Involutive u) :
    Nat.card M = Nat.card (plusPart u) * Nat.card (minusPart u) ↔
      ∀ x : M, u x = x → ∃ y : M, u y + y = x := by
  let f : M →ₗ[ℤ] M := u + LinearMap.id
  have incl : f.range ≤ plusPart u := by
    rintro _ ⟨m,rfl⟩
    exact mem_plus.mpr (show u (u m + m) = u m + m by rw [map_add,hu,add_comm])
  have order : Nat.card M = Nat.card f.range * Nat.card (minusPart u) := calc
    _ = Nat.card (M ⧸ f.ker) * Nat.card f.ker := (Submodule.card_eq_card_quotient_mul_card f.ker).trans (Nat.mul_comm _ _)
    _ = _ := by rw [Nat.card_congr f.quotKerEquivRange.toEquiv]; rfl
  rw [order, Nat.mul_left_inj (Nat.card_pos (α := minusPart u)).ne']
  constructor
  · intro h x hx
    have eq := AddSubgroup.eq_of_le_of_card_ge
      (show f.range.toAddSubgroup ≤ (plusPart u).toAddSubgroup from incl) (le_of_eq h.symm)
    have hx' : x ∈ (plusPart u).toAddSubgroup := mem_plus.mpr hx
    rw [←eq] at hx'
    exact hx'
  · intro h
    have eq : f.range = plusPart u := le_antisymm incl (fun x hx => h x (mem_plus.mp hx))
    rw [eq]

theorem descend_cubic_trace {M : Type*} [AddCommGroup M] (s : M →+ M)
    (period : ∀ x, s (s (s (s (s (s x))))) = x)
    (onto : ∀ x, s (s (s x)) = x → ∃ y, s (s (s y)) + y = x)
    {x : M} (fixed : s x = x) : ∃ p, s (s p) = p ∧ s p + p = x := by
  obtain ⟨y,hy⟩ := onto x (by rw [fixed,fixed,fixed])
  let z := y + s (s y) + s (s (s (s y)))
  have hz : s (s z) = z := by simp only [z,map_add,period]; abel
  have h1 := congrArg s hy
  have h2 := congrArg s h1
  simp only [map_add,fixed] at h1 h2
  refine ⟨z - x, by rw [map_sub,map_sub,hz,fixed,fixed], ?_⟩
  dsimp [z]
  simp only [map_sub,map_add,fixed]
  linear_combination (norm := abel) hy + h1 + h2

variable {k l : Type*} [Field k] [Field l] [Algebra k l] [Fintype k] [Fintype l]
  [Algebra.IsQuadraticExtension k l] [DecidableEq k] [DecidableEq l]

theorem quad_trace_onto (A B : k) [(model A B).IsElliptic] (h2 : ringChar k ≠ 2)
    (hq : 6 ≤ Fintype.card k) (τ : l ≃ₐ[k] l) (hτ : Function.Involutive τ)
    (hfix : ∀ x, τ x=x ↔ ∃ a:k, algebraMap k l a=x) :
    let u := Point.map (W' := model A B) τ.toAlgHom
    ∀ P, u P = P → ∃ Q, u Q + Q = P := by
  obtain ⟨d,hn⟩ := FiniteField.exists_nonsquare h2
  have hd : d ≠ 0 := fun h => hn ⟨0,by simp [h]⟩
  obtain ⟨r,hr⟩ := base_square (l := l) d hd h2
  have he : (τ r)^2 = r^2 := by rw [←map_pow,hr,τ.commutes]
  have hs : τ r = -r := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left (by
    intro h
    obtain ⟨a,ha⟩ := (hfix r).mp h
    exact hn ⟨a,(algebraMap k l).injective (by rw [map_mul,ha,←hr,pow_two])⟩)
  let W := model A B
  let u := (Point.map (W' := W) τ.toAlgHom).toIntLinearMap
  apply (card_eq_iff_trace_onto u (point_involutive W τ hτ)).mp
  obtain ⟨⟨p⟩,⟨m⟩⟩ := descent_equivs A B d hd r hr τ hs hfix
  have self (V : WeierstrassCurve k) :
      Nat.card (V.baseChange k).toAffine.Point = Nat.card V.toAffine.Point :=
    Nat.card_congr (Point.equivOfEq (show V.baseChange k = V from V.map_id)).toEquiv
  exact (extension_count A B d h2 hq hn r hr).trans
    (congrArg₂ (·*·) ((Nat.card_congr p.toEquiv).trans (self _)).symm
      ((Nat.card_congr m.toEquiv).trans (self _)).symm)


end BSDTwist

/- Frobenius on finite-field points and descent from arbitrary finite subfields. -/

namespace BSDTwist

open WeierstrassCurve WeierstrassCurve.Affine FiniteField

variable {k l n : Type*} [Field k] [Fintype k] [Field l] [Fintype l] [Algebra k l]
  [Field n] [Fintype n] [Algebra k n]

omit [Fintype k] in
theorem pow_card_fixed_iff (f : l →ₐ[k] n) (x : n) :
    x^(Fintype.card l) = x ↔ ∃ a : l, f a = x := by
  let _ : Algebra l n := f.toAlgebra
  constructor
  · intro hx
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := l) x).mpr
    intro g
    obtain ⟨i,rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow l n).surjective g
    rw [AlgEquiv.coe_pow]
    exact Function.iterate_fixed (f := frobeniusAlgEquivOfAlgebraic l n) hx i
  · rintro ⟨a,rfl⟩
    rw [←map_pow,pow_card]

variable [DecidableEq l] [DecidableEq n]

noncomputable def pointFrob (W : WeierstrassCurve k) (l : Type*) [Field l] [Fintype l]
    [Algebra k l] [DecidableEq l] : (W.baseChange l).toAffine.Point →+ (W.baseChange l).toAffine.Point :=
  Point.map (W' := W) (frobeniusAlgHom k l)

omit [DecidableEq l] [Fintype l] in
theorem frob_pow_val (i : ℕ) (x : l) :
    ((frobeniusAlgHom k l)^i) x = x^(Fintype.card k ^ i) := by
  rw [AlgHom.coe_pow]
  exact congrFun (pow_iterate (Fintype.card k) i) x

theorem pointFrob_iter (W : WeierstrassCurve k) (i : ℕ) (P : (W.baseChange l).toAffine.Point) :
    (pointFrob W l)^[i] P = Point.map (W' := W) ((frobeniusAlgHom k l)^i) P := by
  induction i with
  | zero => cases P <;> rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ']
    exact Point.map_map (g := frobeniusAlgHom k l) (f := (frobeniusAlgHom k l)^i) P

theorem pointFrob_image (W : WeierstrassCurve k) (f : l →ₐ[k] n) (i : ℕ)
    (hc : Fintype.card l = Fintype.card k ^ i) (P : (W.baseChange n).toAffine.Point) :
    (pointFrob W n)^[i] P = P ↔ ∃ Q : (W.baseChange l).toAffine.Point, Point.map f Q = P := by
  rw [pointFrob_iter]
  constructor
  · intro h
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y hp =>
      obtain ⟨hx,hy⟩ := Point.some.inj h
      change ((frobeniusAlgHom k n)^i) x = x at hx
      change ((frobeniusAlgHom k n)^i) y = y at hy
      rw [frob_pow_val,←hc] at hx hy
      obtain ⟨a,rfl⟩ := (pow_card_fixed_iff f x).mp hx
      obtain ⟨b,rfl⟩ := (pow_card_fixed_iff f y).mp hy
      exact ⟨Point.some a b ((W.toAffine.baseChange_nonsingular f.injective a b).mp hp),rfl⟩
  · rintro ⟨Q,rfl⟩
    cases Q with
    | zero => rfl
    | some x y hp =>
      simp only [Point.map_some, frob_pow_val, ←hc, ←map_pow, pow_card]

theorem pointFrob_map (W : WeierstrassCurve k) (f : l →ₐ[k] n) (P : (W.baseChange l).toAffine.Point) :
    pointFrob W n (Point.map f P) = Point.map f (pointFrob W l P) := by
  cases P with
  | zero => rfl
  | some x y hp =>
    simp only [pointFrob, Point.map_some, coe_frobeniusAlgHom, ← map_pow]

theorem pointFrob_period (W : WeierstrassCurve k) (i : ℕ) (hc : Fintype.card l = Fintype.card k ^ i)
    (P : (W.baseChange l).toAffine.Point) : (pointFrob W l)^[i] P = P :=
  (pointFrob_image W (AlgHom.id k l) i hc P).mpr ⟨P,by cases P <;> rfl⟩


end BSDTwist

/- Descent of quadratic point traces along a cubic finite-field extension. -/


namespace BSDTwist

open WeierstrassCurve WeierstrassCurve.Affine FiniteField

variable {k m n : Type*} [Field k] [Field m] [Field n]
  [Fintype k] [Fintype m] [Fintype n] [Algebra k m] [Algebra m n] [Algebra k n]
  [IsScalarTower k m n] [DecidableEq m] [DecidableEq n]

theorem model_map {F G : Type*} [Field F] [Field G] [Algebra F G] (A B : F) :
    (model A B).baseChange G = model (algebraMap F G A) (algebraMap F G B) := by
  ext <;> simp [model,WeierstrassCurve.baseChange]

theorem point_trace_large {a b : m} [(model a b).IsElliptic] [Algebra.IsQuadraticExtension m n]
    (h2 : ringChar m ≠ 2) (hq : 6 ≤ Fintype.card m) :
    ∀ P, pointFrob (model a b) n P = P →
      ∃ Q, pointFrob (model a b) n Q + Q = P := by
  let τ := frobeniusAlgEquivOfAlgebraic m n
  have hi : Function.Involutive τ := by
    intro x
    change (x^(Fintype.card m))^(Fintype.card m) = x
    rw [←pow_mul, ←pow_two, ←quadratic_field_card (k := m) (l := n),pow_card]
  have hfix (x : n) : τ x = x ↔ ∃ c:m, algebraMap m n c = x :=
    pow_card_fixed_iff (Algebra.ofId m n) x
  exact quad_trace_onto a b h2 hq τ hi hfix

theorem cubic_tower_trace (A B : k) [(model A B).IsElliptic] [Algebra.IsQuadraticExtension m n]
    (hc : Fintype.card m = Fintype.card k ^ 3) (h2 : ringChar m ≠ 2)
    (hq : 6 ≤ Fintype.card m) :
    let s := pointFrob (model A B) n
    ∀ P, s (s (s P)) = P → ∃ Q, s (s (s Q)) + Q = P := by
  let a := algebraMap k m A
  let b := algebraMap k m B
  let V := model a b
  let W := model A B
  have ev : W.baseChange m = V := model_map A B
  let _ : V.IsElliptic := by
    rw [←ev]
    change ((model A B).map (algebraMap k m)).IsElliptic
    infer_instance
  have en : V.baseChange n = W.baseChange n := by
    rw [model_map,model_map]
    simp only [a,b,←IsScalarTower.algebraMap_apply k m n]
  let e := Point.equivOfEq en
  let s := pointFrob W n
  have commute (Q : (V.baseChange n).toAffine.Point) :
      e (pointFrob V n Q) = s (s (s (e Q))) := by
    cases Q with
    | zero => change e (pointFrob V n 0) = s (s (s (e 0))); simp
    | some x y hp =>
      change e (pointFrob V n (.some x y hp)) = (pointFrob W n)^[3] (e (.some x y hp))
      rw [pointFrob_iter]
      simp only [e, pointFrob, Point.map_some, Point.equivOfEq_some, coe_frobeniusAlgHom, frob_pow_val, hc]
  change ∀ P, s (s (s P)) = P → ∃ Q, s (s (s Q)) + Q = P
  intro P hP
  obtain ⟨X,rfl⟩ := e.surjective P
  have fixed : pointFrob V n X = X := e.injective ((commute X).trans hP)
  obtain ⟨Y,hY⟩ := point_trace_large (a := a) (b := b) h2 hq X fixed
  exact ⟨e Y, by rw [←commute,←map_add,hY]⟩


end BSDTwist

/- The quadratic Frobenius trace is surjective for every odd finite field. -/


namespace BSDTwist

open WeierstrassCurve WeierstrassCurve.Affine FiniteField

variable {k l : Type*} [Field k] [Field l] [Fintype k] [Fintype l] [Algebra k l]
  [Algebra.IsQuadraticExtension k l] [DecidableEq l]

theorem trace_onto_any (A B : k) [(model A B).IsElliptic] (h2 : ringChar k ≠ 2) :
    ∀ P, pointFrob (model A B) l P = P → ∃ Q, pointFrob (model A B) l Q + Q = P := by
  classical
  let p := ringChar k
  let _ : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let m := Extension k p 3
  let _ : Fintype m := Fintype.ofFinite _
  let _ : CharP m p := charP_of_injective_algebraMap' k p
  let n := Extension m p 2
  let _ : Fintype n := Fintype.ofFinite _
  let _ : Algebra k n := ((algebraMap m n).comp (algebraMap k m)).toAlgebra
  let _ : IsScalarTower k m n := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra.IsQuadraticExtension m n := ⟨finrank_extension m p 2⟩
  have hc : Fintype.card m = Fintype.card k ^ 3 := by
    simpa only [Fintype.card_eq_nat_card] using natCard_extension k p 3
  have hn : Fintype.card n = Fintype.card k ^ 6 := by
    rw [quadratic_field_card (k := m),hc,←pow_mul]
  have hf : Module.finrank k n = 6 := by
    rw [←Module.finrank_mul_finrank k m n,finrank_extension k p 3,finrank_extension m p 2]
  obtain ⟨f⟩ := nonempty_algHom_of_finrank_dvd (F := k) (K := l) (L := n)
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two, hf]; decide)
  have hlarge : 6 ≤ Fintype.card m := by
    rw [hc]
    exact le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_left Fintype.one_lt_card 3)
  have h2m : ringChar m ≠ 2 := by rw [ringChar.eq m p]; exact h2
  let W := model A B
  let s := pointFrob W n
  let j := Point.map (W' := W) f
  have period (X : (W.baseChange n).toAffine.Point) : s (s (s (s (s (s X))))) = X :=
    pointFrob_period W 6 hn X
  have lift := cubic_tower_trace (k := k) (m := m) (n := n) A B hc h2m hlarge
  intro P hP
  have fixed : s (j P) = j P := (pointFrob_map W f P).trans (congrArg j hP)
  obtain ⟨Y,hY,hTr⟩ := descend_cubic_trace s period lift fixed
  obtain ⟨Q,hQ⟩ := (pointFrob_image W f 2 (quadratic_field_card (k := k) (l := l)) Y).mp hY
  refine ⟨Q,(Point.map_injective f) ?_⟩
  change j (pointFrob W l Q + Q) = j P
  rw [map_add, show j (pointFrob W l Q) = s (j Q) from (pointFrob_map W f Q).symm,
    show j Q = Y from hQ]
  exact hTr


end BSDTwist

/- Point counts and the good Euler polynomial over arbitrary odd finite fields
and their quadratic extensions. -/

namespace BSDTwist

open WeierstrassCurve WeierstrassCurve.Affine FiniteField BSDQuadraticTransfer Polynomial
variable {k l : Type*} [Field k] [Field l] [Fintype k] [Fintype l] [Algebra k l]
  [Algebra.IsQuadraticExtension k l] [DecidableEq k] [DecidableEq l]

theorem extension_count_all (A B d : k) [(model A B).IsElliptic] (h2 : ringChar k ≠ 2)
    (hd : ¬IsSquare d) : Nat.card ((model A B).baseChange l).toAffine.Point =
      Nat.card (model A B).toAffine.Point * Nat.card (twist d A B).toAffine.Point := by
  let W := model A B
  let τ := frobeniusAlgEquivOfAlgebraic k l
  have hτ : Function.Involutive τ := by
    intro x
    change (x^(Fintype.card k))^(Fintype.card k) = x
    rw [←pow_mul,←pow_two,←quadratic_field_card (k := k) (l := l),pow_card]
  have hfix (x : l) : τ x = x ↔ ∃ c:k, algebraMap k l c = x :=
    pow_card_fixed_iff (Algebra.ofId k l) x
  have hn : d ≠ 0 := fun h => hd ⟨0,by simp [h]⟩
  obtain ⟨r,hr⟩ := base_square (l := l) d hn h2
  have hsq : (τ r)^2 = r^2 := by rw [←map_pow,hr,τ.commutes]
  have hneg : τ r = -r := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left (by
    intro h
    obtain ⟨a,ha⟩ := (hfix r).mp h
    exact hd ⟨a,(algebraMap k l).injective (by rw [map_mul,ha,←hr,pow_two])⟩)
  obtain ⟨⟨a⟩,⟨b⟩⟩ := descent_equivs A B d hn r hr τ hneg hfix
  let u := (Point.map (W' := W) τ.toAlgHom).toIntLinearMap
  have full := (card_eq_iff_trace_onto u (point_involutive W τ hτ)).mpr (trace_onto_any A B h2)
  have self (V : WeierstrassCurve k) : Nat.card (V.baseChange k).toAffine.Point = Nat.card V.toAffine.Point :=
    Nat.card_congr (Point.equivOfEq (show V.baseChange k = V from V.map_id)).toEquiv
  exact full.trans (congrArg₂ (·*·) ((Nat.card_congr a.toEquiv).trans (self _))
    ((Nat.card_congr b.toEquiv).trans (self _)))

theorem trace_degree_two_all (A B : k) [(model A B).IsElliptic] (h2 : ringChar k ≠ 2)
    :
    trace ((model A B).baseChange l) = trace (model A B)^2 - 2 * (Fintype.card k : ℤ) := by
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare h2
  have hn : d ≠ 0 := fun h => hd ⟨0,by simp [h]⟩
  have hc := extension_count_all (l := l) A B d h2 hd
  have hχ := twist_trace d A B hn h2
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hd,neg_one_mul] at hχ
  unfold trace at hχ ⊢
  rw [quadratic_field_card (k := k),hc]
  push_cast
  have ht : (Nat.card (twist d A B).toAffine.Point : ℤ) =
      2*((Fintype.card k : ℤ)+1) - Nat.card (model A B).toAffine.Point := by linarith
  rw [ht]
  ring

theorem inert_euler_polynomial_all (d A B : k) [(model A B).IsElliptic] (hd : ¬IsSquare d)
    (h2 : ringChar k ≠ 2) :
    (goodPoly ((model A B).baseChange l)).comp (X^2) = goodPoly (model A B) * goodPoly (twist d A B) := by
  have hn : d ≠ 0 := fun h => hd ⟨0,by simp [h]⟩
  have hχ := twist_trace d A B hn h2
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hd,neg_one_mul] at hχ
  simp only [goodPoly, add_comp, sub_comp, mul_comp, one_comp, C_comp, X_comp, pow_comp,
    trace_degree_two_all A B h2, quadratic_field_card (k := k) (l := l), hχ,
    map_sub,map_pow,map_mul,map_ofNat,map_neg,Nat.cast_pow]
  simp only [ofNat_comp]
  ring

end BSDTwist

/- Inert good local polynomials calculated from smooth integral short models. -/

namespace BSDTwist

open IsLocalRing WeierstrassCurve Polynomial

def integralShort {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R := ⟨0,0,0,A,B⟩

theorem integral_twist_elliptic {R : Type*} [CommRing R] (d A B : R) (hd : IsUnit d)
    [(integralShort A B).IsElliptic] : (integralShort (d^2*A) (d^3*B)).IsElliptic := by
  constructor
  have h : (integralShort (d^2*A) (d^3*B)).Δ = d^6*(integralShort A B).Δ := by
    simp [integralShort,Δ,b₂,b₄,b₆,b₈]
    ring
  exact h ▸ (hd.pow 6).mul (integralShort A B).isUnit_Δ

variable {R S K D : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field D] [Algebra S D] [IsFractionRing S D]

theorem integral_local_good (E : WeierstrassCurve R) [E.IsElliptic] [Fintype (ResidueField R)]
    [DecidableEq (ResidueField R)] :
    (E.map (algebraMap R K)).localPolynomial R = goodPoly (E.map (residue R)) := by
  rw [BSDIntegralChange.polynomial_of_integral E]
  simp only [goodPoly,trace,Nat.card_eq_fintype_card (α := ResidueField R)]

theorem inert_local_polynomial [Fintype (ResidueField R)] [Fintype (ResidueField S)]
    [Algebra (ResidueField R) (ResidueField S)] [Algebra.IsQuadraticExtension (ResidueField R) (ResidueField S)]
    (j : R →+* S) (hj : ∀ x, residue S (j x) = algebraMap (ResidueField R) (ResidueField S) (residue R x))
    (d A B : R) [(integralShort A B).IsElliptic] (hn : ¬IsSquare (residue R d))
    (h2 : (2 : ResidueField R) ≠ 0) :
    (((integralShort A B).map ((algebraMap S D).comp j)).localPolynomial S).comp (X^2) =
      ((integralShort A B).map (algebraMap R K)).localPolynomial R *
      ((integralShort (d^2*A) (d^3*B)).map (algebraMap R K)).localPolynomial R := by
  classical
  let E := integralShort A B
  have hd : IsUnit d := (residue_ne_zero_iff_isUnit d).mp (fun h => hn ⟨0,by simp [h]⟩)
  let _ := integral_twist_elliptic d A B hd
  have red : E.map (residue R) = model (residue R A) (residue R B) := by ext <;> simp [E,integralShort,model]
  let _ : (model (residue R A) (residue R B)).IsElliptic := by rw [←red]; infer_instance
  have redT : (integralShort (d^2*A) (d^3*B)).map (residue R) = twist (residue R d) (residue R A) (residue R B) := by
    ext <;> simp [integralShort,twist,model]
  have redD : (E.map j).map (residue S) = (model (residue R A) (residue R B)).baseChange (ResidueField S) := by
    ext <;> simp [E,integralShort,model,WeierstrassCurve.baseChange,hj]
  have ch : ringChar (ResidueField R) ≠ 2 := by
    intro h
    let _ : CharP (ResidueField R) 2 := ringChar.of_eq h
    exact h2 (CharP.cast_eq_zero (ResidueField R) 2)
  rw [←WeierstrassCurve.map_map, integral_local_good (E.map j),
    integral_local_good (integralShort A B),integral_local_good (integralShort (d^2*A) (d^3*B))]
  rw [redD,red,redT]
  exact inert_euler_polynomial_all (l := ResidueField S) (residue R d) _ _ hn ch


end BSDTwist

/- Inert factorization of Mathlib's local arithmetic functions. -/

namespace BSDTwist
open WeierstrassCurve Polynomial IsLocalRing

theorem reindex_product (q : ℕ) (P A B : ℤ[X]) (h : P.comp (X^2) = A*B)
    (hP : P.coeff 0=1) (hA : A.coeff 0=1) (hB : B.coeff 0=1) :
    ArithmeticFunction.ofPowerSeries (q^2) (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) =
    ArithmeticFunction.ofPowerSeries q (PowerSeries.invOfUnit (A : PowerSeries ℤ) 1) *
    ArithmeticFunction.ofPowerSeries q (PowerSeries.invOfUnit (B : PowerSeries ℤ) 1) := by
  let hS := PowerSeries.HasSubst.X_pow (R := ℤ) (by decide : 2 ≠ 0)
  let S := PowerSeries.substAlgHom (R := ℤ) hS
  have ev (V : ℤ[X]) : Polynomial.aeval (PowerSeries.X : PowerSeries ℤ) V = (V : PowerSeries ℤ) :=
    V.eval₂_C_X_eq_coe
  have sub : S (P : PowerSeries ℤ) = (A : PowerSeries ℤ)*(B : PowerSeries ℤ) := by
    calc
      _ = Polynomial.aeval (PowerSeries.X^2 : PowerSeries ℤ) P := PowerSeries.substAlgHom_coe hS P
      _ = Polynomial.aeval (PowerSeries.X : PowerSeries ℤ) (P.comp (X^2)) := by rw [Polynomial.aeval_comp]; simp
      _ = _ := by rw [h,map_mul,ev,ev]
  let inv (V : ℤ[X]) := PowerSeries.invOfUnit (V : PowerSeries ℤ) 1
  have unit' (V : ℤ[X]) (hV : V.coeff 0=1) : (V : PowerSeries ℤ)*inv V = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simpa only [Polynomial.constantCoeff_coe,Units.val_one] using hV)
  have left : ((A:PowerSeries ℤ)*(B:PowerSeries ℤ)) * S (inv P) = 1 := by
    have hh := congrArg S (unit' P hP)
    rwa [map_mul,map_one,sub] at hh
  have right : ((A:PowerSeries ℤ)*(B:PowerSeries ℤ)) * (inv A*inv B) = 1 := by
    calc
      _ = ((A:PowerSeries ℤ)*inv A)*((B:PowerSeries ℤ)*inv B) := by ring
      _ = 1 := by rw [unit' A hA,unit' B hB,one_mul]
  have eq := (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one left)) (left.trans right.symm)
  rw [ArithmeticFunction.ofPowerSeries_pow q (by decide : 2 ≠ 0),←map_mul]
  change PowerSeries.substAlgHom (R := ℤ) hS (inv P) = inv A * inv B at eq
  rw [PowerSeries.coe_substAlgHom] at eq
  exact congrArg _ eq

variable {R S K D : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field D] [Algebra S D] [IsFractionRing S D]

theorem local_constant (W : WeierstrassCurve K) : (W.localPolynomial R).coeff 0 = 1 := by
  classical
  unfold localPolynomial
  split_ifs <;> simp

theorem inert_local_euler_factor [Fintype (ResidueField R)] [Fintype (ResidueField S)]
    [Algebra (ResidueField R) (ResidueField S)] [Algebra.IsQuadraticExtension (ResidueField R) (ResidueField S)]
    (j : R →+* S) (hj : ∀ x, residue S (j x) = algebraMap (ResidueField R) (ResidueField S) (residue R x))
    (d A B : R) [(integralShort A B).IsElliptic] (hn : ¬IsSquare (residue R d))
    (h2 : (2 : ResidueField R) ≠ 0) :
    ((integralShort A B).map ((algebraMap S D).comp j)).localEulerFactor S =
      ((integralShort A B).map (algebraMap R K)).localEulerFactor R *
      ((integralShort (d^2*A) (d^3*B)).map (algebraMap R K)).localEulerFactor R := by
  let E := integralShort A B
  let T := integralShort (d^2*A) (d^3*B)
  let V := E.map ((algebraMap S D).comp j)
  let W := E.map (algebraMap R K)
  let U := T.map (algebraMap R K)
  have h := inert_local_polynomial (K := K) (D := D) j hj d A B hn h2
  have hc : Nat.card (ResidueField S) = Nat.card (ResidueField R)^2 := by
    simpa only [Fintype.card_eq_nat_card] using quadratic_field_card (k := ResidueField R) (l := ResidueField S)
  unfold localEulerFactor localPowerSeries
  rw [hc]
  exact reindex_product _ (V.localPolynomial S) (W.localPolynomial R) (U.localPolynomial R) h
    (local_constant V) (local_constant W) (local_constant U)


end BSDTwist

#print axioms BSDTwist.rank_sqrt

#print axioms BSDTwist.rank_order_transfer

#print axioms BSDTwist.extension_count_all

#print axioms BSDTwist.trace_degree_two_all

#print axioms BSDTwist.inert_local_polynomial

#print axioms BSDTwist.inert_local_euler_factor
