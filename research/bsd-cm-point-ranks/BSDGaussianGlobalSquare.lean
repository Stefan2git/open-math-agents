import BSDGaussianPrimeFibers

/-!
For the congruent-number curve E₅ : y² = x³ − 25x the formal Dirichlet series over
the fourth cyclotomic field is the Dirichlet-convolution square of the series over
the rational field. The complex L-series therefore equals the ordinary square wherever
the rational series is absolutely convergent. The proof groups the actual prime places
in Mathlib's Euler product into their finite fibers over rational primes.
The other source dependencies are in this directory.
-/

namespace BSDEulerAssembly
open Filter ArithmeticFunction

/-- An exact identity of finite prime products extends to their coefficientwise limits.
Only the finitely many divisors contributing to a Dirichlet-square coefficient must stabilize. -/
theorem square_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (f g : ι → ArithmeticFunction ℤ) (F G : ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in l, f i n=F n) (hg : ∀ n, ∀ᶠ i in l, g i n=G n)
    (squares : ∀ i, f i=(g i)^2) : F=G^2 := by
  classical
  ext n
  let D := n.divisorsAntidiagonal
  have all : ∀ᶠ i in l, ∀ ab ∈ D, g i ab.1=G ab.1 ∧ g i ab.2=G ab.2 := by
    apply (eventually_all_finite D.finite_toSet).mpr
    intro ab hab
    exact (hg ab.1).and (hg ab.2)
  obtain ⟨i,fi,gi⟩ := ((hf n).and all).exists
  rw [←fi,squares,pow_two,pow_two,mul_apply,mul_apply]
  apply Finset.sum_congr rfl
  intro ab hab
  rw [(gi ab hab).1,(gi ab hab).2]

/-- To compare Euler products, take the finite sets of places over finite sets
of rational primes as a common cofinal family of partial products. -/
theorem grouped_square {I J T : Type*}
    (f : I → ArithmeticFunction ℤ) (g : J → ArithmeticFunction ℤ)
    (A : Finset T → Finset I) (B : Finset T → Finset J)
    (hA : Tendsto A atTop atTop) (hB : Tendsto B atTop atTop)
    (hf : ∀ n, ∀ᶠ s : Finset I in atTop, (∏ i ∈ s, f i) n=eulerProduct f n)
    (hg : ∀ n, ∀ᶠ s : Finset J in atTop, (∏ i ∈ s, g i) n=eulerProduct g n)
    (square : ∀ s, (∏ i ∈ A s, f i)=(∏ j ∈ B s,g j)^2) :
    eulerProduct f=(eulerProduct g)^2 := by
  apply square_limit (l:=atTop) (fun s => ∏ i ∈ A s, f i) (fun s => ∏ j ∈ B s,g j)
    _ _ (fun n => hA.eventually (hf n)) (fun n => hB.eventually (hg n)) square

#print axioms grouped_square
end BSDEulerAssembly

namespace BSDPlaceFibers
open IsDedekindDomain NumberField Ideal Filter

variable (K : Type*) [Field K] [NumberField K]

noncomputable def aboveEmbedding (p : HeightOneSpectrum ℤ) :
    p.asIdeal.primesOver (𝓞 K) ↪ HeightOneSpectrum (𝓞 K) where
  toFun q := ⟨q.1,q.2.1,ne_bot_of_mem_primesOver p.ne_bot q.2⟩
  inj' := by intro a b h; exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)

noncomputable def above (p : HeightOneSpectrum ℤ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  Finset.univ.map (aboveEmbedding K p)

theorem mem_above (p : HeightOneSpectrum ℤ) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ above K p ↔ v.under ℤ=p := by
  classical
  simp only [above,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨q,rfl⟩
    apply HeightOneSpectrum.ext
    exact q.2.2.over.symm
  · intro eq
    have lies : v.asIdeal.LiesOver p.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal eq).symm⟩
    exact ⟨⟨v.asIdeal,v.isPrime,lies⟩,HeightOneSpectrum.ext rfl⟩

theorem card_above (p : HeightOneSpectrum ℤ) :
    (above K p).card = (p.asIdeal.primesOver (𝓞 K)).ncard := by
  simp [above,Set.ncard_def,Nat.card_eq_fintype_card]

noncomputable def overSet (s : Finset (HeightOneSpectrum ℤ)) : Finset (HeightOneSpectrum (𝓞 K)) := by
  classical exact s.biUnion (above K)

theorem mem_overSet (s : Finset (HeightOneSpectrum ℤ)) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ overSet K s ↔ v.under ℤ ∈ s := by
  classical
  simp [overSet,mem_above]

theorem cofinal : Tendsto (overSet K) atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro s
  filter_upwards [eventually_ge_atTop (s.image (HeightOneSpectrum.under ℤ))] with t ht
  intro v hv
  exact (mem_overSet K t v).mpr (ht (Finset.mem_image_of_mem _ hv))

theorem prod_overSet (f : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ)
    (s : Finset (HeightOneSpectrum ℤ)) :
    (∏ v ∈ overSet K s,f v) = ∏ p ∈ s,∏ v ∈ above K p,f v := by
  classical
  apply Finset.prod_biUnion
  intro p hp q hq ne
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact ne (((mem_above K p v).mp hv).symm.trans ((mem_above K q v).mp hw))

#print axioms cofinal
#print axioms prod_overSet
end BSDPlaceFibers

namespace BSDEulerAssembly
open Filter ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain IsLocalRing

variable {K : Type*} [Field K] [NumberField K]

noncomputable def factorAt (W : WeierstrassCurve K) (P : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℤ :=
  (W.baseChange (P.adicCompletion K)).localEulerFactor (P.adicCompletionIntegers K)

/-- The global arithmetic L-function is the pointwise stabilized limit of its finite products. -/
theorem local_product_limit (W : WeierstrassCurve K) (n:ℕ) :
    ∀ᶠ s : Finset (HeightOneSpectrum (𝓞 K)) in atTop, (∏ P ∈ s,factorAt W P) n = W.LFunction n := by
  let q (P : HeightOneSpectrum (𝓞 K)) := Nat.card (ResidueField (P.adicCompletionIntegers K))
  let f (P : HeightOneSpectrum (𝓞 K)) := (W.baseChange (P.adicCompletion K)).localPowerSeries
    (P.adicCompletionIntegers K)
  have qeq : q = fun P => P.asIdeal.absNorm := by
    funext P
    exact (Nat.card_congr (P.residueFieldEquivAdicCompletionIntegers (K:=K)).toEquiv).symm
  letI : Northcott q := by rw [qeq]; infer_instance
  have c (P : HeightOneSpectrum (𝓞 K)) : (f P).constantCoeff=1 := by
    simp [f,localPowerSeries,PowerSeries.constantCoeff_invOfUnit]
  exact tendsTo_eulerProduct_ofPowerSeries q f c n

#print axioms local_product_limit
end BSDEulerAssembly

namespace BSDGaussianGlobal
open WeierstrassCurve NumberField IsDedekindDomain Ideal IsLocalRing
open BSDGaussianEuler BSDGaussianPlace BSDPlaceFibers BSDEulerAssembly BSDCMReduction

private theorem base_prime (I : HeightOneSpectrum ℤ) :
    ∃ p:ℕ, p.Prime ∧ I.asIdeal = Ideal.span {(p:ℤ)} := by
  use Rat.HeightOneSpectrum.natGenerator I, Rat.HeightOneSpectrum.prime_natGenerator I
  have h := Rat.HeightOneSpectrum.span_natGenerator I
  have iden : (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom = RingHom.id ℤ := Subsingleton.elim _ _
  change Ideal.span {(Rat.HeightOneSpectrum.natGenerator I:ℤ)} =
    I.asIdeal.map (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom at h
  rw [iden,Ideal.map_id] at h
  exact h.symm

noncomputable def common (p:ℕ) [Fact p.Prime] : ArithmeticFunction ℤ :=
  if p%4=3 then (rationalFactor p)^2 else rationalFactor p

private theorem gaussian_factor_common {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) (p:ℕ) [hp:Fact p.Prime] [v.asIdeal.LiesOver (Ideal.span {(p:ℤ)})] :
    factorAt (five K) v=common p := by
  by_cases bad : p ∣ 10
  · have one : ((five K).baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)=1 := by
      have d : p ∣ 2*5 := bad
      rcases hp.out.dvd_mul.mp d with h|h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with pp|pp
        · exact (hp.out.ne_one pp).elim
        · subst p; exact dyadic_euler_factor v
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h with pp|pp
        · exact (hp.out.ne_one pp).elim
        · subst p; exact euler_factor_above_five v
    simp [factorAt,one,common,rationalFactor,bad]
  by_cases inert : p%4=3
  · simpa [factorAt,common,inert] using inert_factor v p bad inert
  have no2 : ¬ 2 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp.out).mp h with h|h
    · omega
    · apply bad; rw [←h]; decide
  simpa [factorAt,common,inert] using split_factor v p bad (by omega)

private theorem rational_count (p : ℕ) [hp:Fact p.Prime] :
    ((Ideal.span {(p:ℤ)}).primesOver (𝓞 ℚ)).ncard=1 := by
  let I := Ideal.span {(p:ℤ)}
  have sub : (I.primesOver (𝓞 ℚ)).Subsingleton := by
    intro A ha B hb
    have underEq : A.under ℤ=B.under ℤ := ha.2.over.symm.trans hb.2.over
    have h := congrArg (Ideal.map (algebraMap ℤ (𝓞 ℚ))) underEq
    simpa only [Ideal.under,Ideal.map_comap_of_surjective _ (Rat.int_algebraMap_surjective (𝓞 ℚ))] using h
  exact Nat.le_antisymm (Set.ncard_le_one_iff_subsingleton.mpr sub) (Nat.one_le_iff_ne_zero.mpr (IsDedekindDomain.primesOver_ncard_ne_zero I _))

private theorem lies {K : Type*} [Field K] [NumberField K] {I : HeightOneSpectrum ℤ}
    {p:ℕ} (id : I.asIdeal=Ideal.span {(p:ℤ)}) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ above K I) :
    v.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) := by
  have H := congrArg HeightOneSpectrum.asIdeal ((mem_above K I v).mp hv)
  exact ⟨(H.trans id).symm⟩

theorem prime_block (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    (I : HeightOneSpectrum ℤ) :
    (∏ v ∈ above K I,factorAt (five K) v)=(∏ v ∈ above ℚ I,factorAt (five ℚ) v)^2 := by
  classical
  obtain ⟨p,hp,id⟩ := base_prime I
  letI : Fact p.Prime := ⟨hp⟩
  have rat : (∏ v ∈ above ℚ I,factorAt (five ℚ) v)=rationalFactor p := calc
    _ = ∏ _v ∈ above ℚ I,rationalFactor p := by
      apply Finset.prod_congr rfl
      intro v hv
      letI := lies id hv
      exact rational_factor v p
    _ = _ := by rw [Finset.prod_const,card_above,id,rational_count,pow_one]
  have gauss : (∏ v ∈ above K I,factorAt (five K) v)=(common p)^((I.asIdeal.primesOver (𝓞 K)).ncard) := calc
    _ = ∏ _v ∈ above K I,common p := by
      apply Finset.prod_congr rfl
      intro v hv
      letI := lies id hv
      exact gaussian_factor_common v p
    _ = _ := by rw [Finset.prod_const,card_above]
  have nz : (above K I).card ≠ 0 := by
    rw [card_above]; exact IsDedekindDomain.primesOver_ncard_ne_zero _ _
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero nz)
  letI := lies id hv
  rw [rat,gauss,id,←gaussian_factor_common v p]
  exact fiber_factor v p

/-- The formal Dirichlet L-function of y²=x³−25x over the fourth cyclotomic
field is the Dirichlet-convolution square of its L-function over the rationals. -/
theorem lfunction_square (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K] :
    (five K).LFunction=((five ℚ).LFunction)^2 := by
  apply grouped_square (factorAt (five K)) (factorAt (five ℚ)) (overSet K) (overSet ℚ)
    (cofinal K) (cofinal ℚ) (local_product_limit _) (local_product_limit _)
  intro s
  rw [prod_overSet,prod_overSet,←Finset.prod_pow]
  exact Finset.prod_congr rfl (fun I _ => prime_block K I)

#print axioms prime_block
#print axioms lfunction_square
end BSDGaussianGlobal

namespace BSDGaussianGlobal
open WeierstrassCurve BSDCMReduction

/-- At every point of absolute convergence of the rational series, the Gaussian
complex L-series is its ordinary square. -/
theorem lseries_square (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    (s : ℂ) (hs : LSeriesSummable (fun n => ((five ℚ).LFunction n : ℂ)) s) :
    (five K).LSeries s = ((five ℚ).LSeries s)^2 := by
  let f : ArithmeticFunction ℂ := ((five ℚ).LFunction : ArithmeticFunction ℂ)
  have coeff : (fun n => ((five K).LFunction n : ℂ)) = (fun n => (f*f) n) := by
    funext n
    rw [lfunction_square K,pow_two,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
    push_cast
    rfl
  change LSeries (fun n => ((five K).LFunction n : ℂ)) s = (LSeries (fun n => f n) s)^2
  rw [coeff,ArithmeticFunction.LSeries_mul' (f:=f) (g:=f) hs hs,pow_two]

#print axioms lseries_square
end BSDGaussianGlobal
