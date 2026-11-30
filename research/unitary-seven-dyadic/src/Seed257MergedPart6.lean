import Seed257MergedPart5
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem comp_budget {F m c D : ℕ} {P X T : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (sub : T⊆P) (term : ∀y∈T,∀q∈P,¬q∣y+1) : (∏y∈T,oddShift y)∣3^c*(∏f∈X,f) := by
  let v := ∏y∈T,oddShift y
  have divshift (y : ℕ) : oddShift y ∣ y+1 := Nat.ordCompl_dvd _ _
  have h : v ∣ ∏q∈P,(q+1) :=
    (Finset.prod_dvd_prod_of_dvd oddShift (fun q => q+1) (fun i _ => divshift i)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have d := h.trans (dvd_mul_left (∏q∈P,(q+1)) (F*D))
  rw [E] at d
  have cop2 : v.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y _
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))).symm
  have copq (q) (hq:q∈P) : v.Coprime q := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y hy
    exact (((pr q hq).1.coprime_iff_not_dvd).mpr
      (fun d=>term y hy q hq (d.trans (divshift y)))).symm
  exact (cop2.pow_right m).dvd_of_dvd_mul_left ((Nat.coprime_prod_right_iff.mpr copq).dvd_of_dvd_mul_right d)

theorem component_step {F m c D p k j : ℕ} {P X U : Finset ℕ}
    (hp : p∈P) (newp : p∉X) (sub : U⊆X) (budget : j≤c)
    (pos : ∀q∈X,0<q) (shape : p+1=2^k*3^j*(∏q∈U,q))
    (E : F*D*(∏q∈P,(q+1)) = 2^m*(3^c*(∏f∈X,f))*(∏q∈P,q)) :
    let X' := insert p (X \ U)
    F*(D*2^k)*(∏q∈P.erase p,(q+1)) =
      2^m*(3^(c-j)*(∏f∈X',f))*(∏q∈P.erase p,q) := by
  classical
  intro X'
  have fresh : p∉X \ U := fun h => newp (Finset.mem_sdiff.mp h).1
  have prodX : (∏f∈X',f)=p*∏f∈X \ U,f := Finset.prod_insert fresh
  have expo : 3^c = 3^j*3^(c-j) := by
    rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase P (fun q=>q+1) hp,←Finset.mul_prod_erase P (fun q=>q) hp,
      shape,expo,←Finset.prod_sdiff (f:=fun q=>q) sub] at E
  have denpos : 0 < 3^j * (∏q∈U,q) := Nat.mul_pos (by positivity)
    (Finset.prod_pos (fun q h => pos q (sub h)))
  rw [prodX]
  apply Nat.eq_of_mul_eq_mul_left denpos
  linear_combination E

theorem component_coordinates {F m c D y H : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1) (small : y≤H) :
    let j := (oddShift y).factorization 3
    let U := X.filter (fun f=>f∣oddShift y)
    ∃ k : ℕ,1≤k ∧ k≤(H+1).log2 ∧ j≤c ∧ U∈X.powerset ∧
      y+1=2^k*3^j*(∏f∈U,f) := by
  classical
  dsimp only
  have sub : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have mass := comp_budget pr balance sub (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have rd : oddShift y ∣ 3^c*(∏f∈X,f) := by simpa using mass
  have op := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := op; omega
  obtain ⟨k,j,kpos,jbound,shape⟩ := step_shape px x2 x3 even rd
  let U := X.filter (fun f=>f∣y+1)
  have form : y+1=2^k*(3^j*(∏f∈U,f)) := by simpa [U,mul_assoc] using shape
  have noPower (t) (ht:t.Prime) (missing:t∉X) : ¬t∣∏f∈U,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (ht.prime.dvd_finsetProd_iff _).mp d
    have fx := (mem_filter.mp hf).1
    exact missing (((Nat.prime_dvd_prime_iff_eq ht (px f fx)).mp df) ▸ fx)
  have odd : ¬2∣3^j*(∏f∈U,f) := fun d => (Nat.prime_two.dvd_mul.mp d).elim
    (fun h => (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h)) (noPower 2 Nat.prime_two x2)
  have om : oddShift y = 3^j*(∏f∈U,f) := by
    unfold oddShift
    rw [form]
    exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two odd
  have unz : (∏f∈U,f)≠0 := prod_ne_zero_iff.mpr (fun f hf => (px f (mem_filter.mp hf).1).ne_zero)
  have jm : (oddShift y).factorization 3=j := by
    rw [om,Nat.factorization_mul (by positivity) unz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (noPower 3 Nat.prime_three x3)]
    simp [Nat.factorization_pow,Nat.prime_three.factorization_self]
  have um : X.filter (fun f=>f∣oddShift y) = U := by
    ext f
    simp only [U,mem_filter]
    constructor
    · rintro ⟨fx,fd⟩
      exact ⟨fx,fd.trans (Nat.ordCompl_dvd _ _)⟩
    · rintro ⟨fx,fd⟩
      have cp : f.Coprime 2 := (Nat.coprime_primes (px f fx) Nat.prime_two).mpr (fun e=>x2 (e ▸ fx))
      rw [form] at fd
      exact ⟨fx,om ▸ (cp.pow_right k).dvd_of_dvd_mul_left fd⟩
  have posR : 0<3^j*(∏f∈U,f) := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero unz)
  have l : 2^k≤H+1 := (Nat.le_mul_of_pos_right _ posR).trans (form ▸ (by omega : y+1≤H+1))
  rw [jm,um]
  exact ⟨k,kpos,(Nat.le_log2 (by omega)).mpr l,jbound,mem_powerset.mpr (filter_subset _ _),
    by simpa [mul_assoc] using form⟩

theorem component_price {F m c D lo H y : ℕ} {P X : Finset ℕ}
    {rate cut : ℚ} {price : ℕ→ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (cut0 : 0≤cut) (cr : cut≤rate) (cp : ∀f∈X,cut≤price f)
    (tail : ∀q:ℕ,H<q → 2/((q:ℚ)-1)≤cut)
    (finite : ∀ k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,
      let q := 2^(k:ℕ)*3^(j:ℕ)*(∏f∈U,f)-1
      1≤(k:ℕ) → lo≤q → q≤H → q.Prime → (j:ℕ)≠0 ∨ U.Nonempty →
        2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,price f)
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1)
    (nonM : ¬∃k:ℕ,y+1=2^k) (floorY : lo≤y) :
    2/((y:ℚ)-1) ≤ ((oddShift y).factorization 3:ℚ)*rate +
      ∑f∈X.filter (fun f=>f∣oddShift y),price f := by
  classical
  let U := X.filter (fun f=>f∣oddShift y)
  let j := (oddShift y).factorization 3
  have st : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have ledger := comp_budget pr balance st (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have used := terminal_spends px nonM (by simpa using ledger)
  by_cases small : y≤H
  · obtain ⟨k,kg,kH,jc,us,sh⟩ := component_coordinates pr px x2 x3 balance hy terminal small
    have z : 2^k*3^j*(∏f∈U,f)-1=y := by change y+1=2^k*3^j*(∏f∈U,f) at sh; omega
    have check := finite ⟨k,by omega⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
    dsimp only at check
    rw [z] at check
    apply check kg floorY small (pr y hy).1
    rcases used with h|⟨f,hf,d⟩
    · exact Or.inl (Nat.ne_of_gt h)
    · exact Or.inr ⟨f,mem_filter.mpr ⟨hf,d⟩⟩
  · have r0 := cut0.trans cr
    have prices (f) (hf:f∈U) : 0≤price f := cut0.trans (cp f (mem_filter.mp hf).1)
    have sum0 : 0≤∑f∈U,price f := sum_nonneg prices
    apply (tail y (by omega)).trans
    rcases used with h|⟨f,hf,df⟩
    · have hj : (1:ℚ)≤(j:ℚ) := by exact_mod_cast h
      have large := mul_le_mul_of_nonneg_right hj r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith
    · have hfU : f∈U := mem_filter.mpr ⟨hf,df⟩
      have large := Finset.single_le_sum prices hfU
      have jpos : 0≤(j:ℚ)*rate := mul_nonneg (by positivity) r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith [cp f hf]

theorem component_gap {F m D c : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime)
    (apart : ∀q∈P,q∉X)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (closeF : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m)
    (below : (D:ℚ)/(3^c*(∏f∈X,f):ℕ) ≤ 1) :
    ∃ L : Finset ℕ, L⊆P ∧ (∀q∈L,∀r∈P,¬r∣q+1) ∧
      1-(D:ℚ)/(3^c*(∏f∈X,f):ℕ)-2/(2:ℚ)^100 ≤ ∑q∈L,2/((q:ℚ)-1) := by
  let K := 3^c*(∏f∈X,f)
  let N := insert 2 (insert 3 X)
  have kn : 0<K := Nat.mul_pos (by positivity) (prod_pos fun f hf=>(px f hf).pos)
  have kq : (0:ℚ)<K := by exact_mod_cast kn
  have pw : (0:ℚ)<(2:ℚ)^m := by positivity
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have kpr (p : ℕ) (hp:p.Prime) (dvd:p∣2^m*K) : p∈N := by
    rcases hp.dvd_mul.mp dvd with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)))
    apply mem_insert_of_mem
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d)))
    · obtain ⟨f,hf,df⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
      exact mem_insert_of_mem (((Nat.prime_dvd_prime_iff_eq hp (px f hf)).mp df) ▸ hf)
  have doubling : (2^0+1)*(F*D)*(∏q∈P,(q+1))=2^(0+1)*(2^m*K)*(∏q∈P,q) := by
    change F*D*(∏q∈P,(q+1))=2^m*K*(∏q∈P,q) at E
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) E
  let weight := fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,lp,leaf,lower⟩ := master_gen (m:=0) pp kpr (Nat.mul_pos (by positivity) kn) doubling weight
    (fun q hq=>⟨one_add_le_B (pr q hq).1.two_le, le_rfl⟩) (fun _ _ _ _ _ _ bad=> (bad rfl).elim)
  refine ⟨L,lp,?_,?_⟩
  · intro q hq r hr d
    have rh := leaf q hq r (pp r hr).1 (pp r hr).2 d
    rcases mem_insert.mp rh with e|h
    · exact (pp r hr).2 e
    · rcases mem_insert.mp h with e|h
      · have := (pr r hr).2; omega
      · exact apart r hr h
  have hw q (hq:q∈L) : 1 ≤ weight q := by
    have v := one_add_le_B (pr q (lp hq)).1.two_le
    dsimp [weight]; linarith [show 0≤1/(q:ℚ) by positivity]
  let x := ((F:ℚ)*D)/((2:ℚ)^m*K)
  have xx : 0≤x := by dsimp [x]; positivity
  have chain : 1 ≤ x*(∏q∈L,weight q) := by
    push_cast at lower
    norm_num at lower
    dsimp [x]; linarith only [lower]
  have sumB := gap_of_prod hw xx chain
  have rate : x ≤ (D:ℚ)/K+2/(2:ℚ)^100 := by
    change (D:ℚ)/K ≤ 1 at below
    have err := mul_le_mul_of_nonneg_left below (by norm_num : 0≤2/(2:ℚ)^100)
    have fbound := (div_le_iff₀ pw).mpr closeF
    calc x = ((F:ℚ)/(2:ℚ)^m)*((D:ℚ)/K) := by dsimp [x]; ring
         _ ≤ (1+2/(2:ℚ)^100)*((D:ℚ)/K) := mul_le_mul_of_nonneg_right fbound (by positivity)
         _ ≤ _ := by linarith only [err]
  have sumEq : (∑q∈L,(weight q-1)) = ∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl
    intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (lp hq)).2
    dsimp [weight]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [sumEq] at sumB
  change 1-(D:ℚ)/K-2/(2:ℚ)^100≤_
  linarith

end SevenComponents

/-! A finite certificate for components with a prescribed supply of threes. -/
