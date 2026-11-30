import Seed257MergedPart27
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace AurSeed
open Finset

theorem source_prime {P : Finset ℕ} {b c F : ℕ}
    (pp : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (floorP : ∀ p ∈ P, 2^(c-1) ≤ p)
    (budget : b < c+c) (cpos : 0<c) (fo : Odd F) (big : 1<F)
    (bal : F*(∏p∈P,(p+1))=2^b*(∏p∈P,p)) : F.Prime := by
  classical
  let mark (p : ℕ) : Bool := decide (p ≠ 2)
  let w (n : ℕ) := (n.primeFactorsList.filter mark).length
  have wm {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : w (x*y) = w x + w y := by
    simpa [w,List.filter_append] using ((Nat.perm_primeFactorsList_mul hx hy).filter mark).length_eq
  have wp (S : Finset ℕ) (f : ℕ → ℕ) (h : ∀ p∈S, f p ≠ 0) :
      w (∏p∈S,f p)=∑p∈S,w (f p) := by
    induction S using Finset.induction_on with
    | empty => simp [w]
    | @insert x S hx ih =>
      have hs : ∀p∈S,f p≠0 := fun p hp => h p (by simp [hp])
      rw [prod_insert hx,sum_insert hx,wm (h x (by simp)) (prod_ne_zero_iff.mpr hs),ih hs]
  have wo {p : ℕ} (hp : p.Prime) (p2 : p ≠ 2) : w p=1 := by simp [w,mark,Nat.primeFactorsList_prime hp,p2]
  have pow0 : w (2^b)=0 := by simp [w,mark,Nat.prime_two.primeFactorsList_pow]
  have pn (p : ℕ) (hp : p∈P) : p≠0 := (pp p hp).1.ne_zero
  have eq := congrArg w bal
  rw [wm (by omega) (prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)),
    wm (by positivity) (prod_ne_zero_iff.mpr pn),wp _ _ (fun _ _ => Nat.succ_ne_zero _),
    wp _ _ pn,pow0,zero_add] at eq
  have sum1 : (∑p∈P,w p)=P.card := by
    calc _ = ∑ _p∈P,1 := sum_congr rfl fun p hp => wo (pp p hp).1 (by have := (pp p hp).2; omega)
         _ = _ := by simp
  rw [sum1] at eq
  have power {p : ℕ} (hp : p∈P) (z : w (p+1)=0) : 2^c ∣ p+1 := by
    have hz : (p+1).primeFactorsList.filter mark = [] := List.length_eq_zero_iff.mp z
    let k := (p+1).primeFactorsList.length
    have he : p+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) (by
      intro q prime dvd
      by_contra ne
      have h : q ∈ (p+1).primeFactorsList.filter mark := List.mem_filter.mpr
        ⟨(Nat.mem_primeFactorsList (Nat.succ_ne_zero p)).mpr ⟨prime,dvd⟩,by simp [mark,ne]⟩
      simp [hz] at h)
    have lo := floorP p hp
    have le : c ≤ k := by
      by_contra! no
      have := Nat.pow_le_pow_right (by decide : 0<2) (show k ≤ c-1 by omega)
      omega
    rw [he]; exact pow_dvd_pow _ le
  let zeros := P.filter fun p => w (p+1)=0
  have unique : zeros.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra ne
    obtain ⟨pm,pz⟩ := mem_filter.mp hp
    obtain ⟨qm,qz⟩ := mem_filter.mp hq
    have both := mul_dvd_mul (power pm pz) (power qm qz)
    have sub : ({p,q} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases mem_insert.mp hx with e|e
      · exact e ▸ pm
      · exact (mem_singleton.mp e) ▸ qm
    have prod := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub
    rw [prod_pair ne] at prod
    have d := (both.trans prod).mul_left F
    rw [bal,←pow_add] at d
    have cop : Nat.Coprime (2^(c+c)) (∏p∈P,p) := (Nat.coprime_prod_right_iff.mpr
      (fun p hp => Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (pp p hp).1).mp h
        have := (pp p hp).2
        omega))).pow_left _
    have bad := Nat.le_of_dvd (by positivity : 0<2^b) (cop.dvd_of_dvd_mul_right d)
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) budget)) bad
  let pos := P.filter fun p => w (p+1)≠0
  have cnt : pos.card ≤ ∑p∈P,w (p+1) := by
    calc pos.card = ∑ _p∈pos,1 := by simp
         _ ≤ ∑p∈pos,w (p+1) := sum_le_sum (fun p hp => by have h := (mem_filter.mp hp).2; omega)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  have split : zeros.card+pos.card=P.card := card_filter_add_card_filter_not _
  change w F + (∑p∈P,w (p+1)) = P.card at eq
  have bound : w F ≤ 1 := by omega
  have all : F.primeFactorsList.filter mark = F.primeFactorsList := List.filter_eq_self.mpr (by
    intro q hq
    have d := Nat.dvd_of_mem_primeFactorsList hq
    have q2 : q≠2 := fun h => (Nat.not_even_iff_odd.mpr fo) (even_iff_two_dvd.mpr (h ▸ d))
    simp [mark,q2])
  change (F.primeFactorsList.filter mark).length ≤ 1 at bound
  rw [all] at bound
  have prod := Nat.prod_primeFactorsList (show F≠0 by omega)
  generalize he : F.primeFactorsList = l at bound prod
  rcases l with _|⟨p,l⟩
  · simp at prod; omega
  · cases l with
    | nil =>
      have hp := Nat.prime_of_mem_primeFactorsList (show p∈F.primeFactorsList by simp [he])
      simpa using (show F=p from by simpa using prod.symm) ▸ hp
    | cons q l => simp at bound

theorem peel {c w : ℕ} (hc : 5 ≤ c) (hw : w=2^(c-1)) (wbig : 4 ≤ w) (j : ℕ) :
    j ≤ c → ∀ (P : Finset ℕ), (∀p∈P,p.Prime ∧ 2<p) → (∀p∈P,w ≤ p) →
    (2^j*(w-1)+1)*(∏p∈P,(p+1))=2^(c-1+j)*(∏p∈P,p) →
    ∀ i : ℕ, 1 ≤ i → i ≤ j → (2^i*(w-1)+1).Prime := by
  induction j with
  | zero => intros; omega
  | succ j ih =>
    intro hj P primes lower bal i ip ij
    let y := 2^(j+1)*(w-1)+1
    let x := 2^j*(w-1)+1
    have big : 3<y := by
      have p : 2 ≤ 2^(j+1) := (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
      dsimp [y]; nlinarith only [Nat.mul_le_mul p (show 3 ≤ w-1 by omega)]
    have odd : Odd y := by
      refine ⟨2^j*(w-1),?_⟩
      dsimp [y]; ring
    have py : y.Prime := source_prime primes (by simpa only [←hw] using lower)
      (by omega : c-1+(j+1)<c+c) (by omega) odd (by omega) bal
    by_cases same : i=j+1
    · simpa [same,y] using py
    have div : y ∣ 2^(c-1+(j+1))*(∏p∈P,p) := bal ▸ dvd_mul_right y _
    have dprod := (py.dvd_mul.mp div).resolve_left (fun hd => by
      have := Nat.le_of_dvd (by decide : 0<2) (py.dvd_of_dvd_pow hd)
      omega)
    obtain ⟨q,qmem,dq⟩ := (Prime.dvd_finsetProd_iff py.prime _).mp dprod
    have ymem : y∈P := (Nat.prime_dvd_prime_iff_eq py (primes q qmem).1).mp dq ▸ qmem
    change y * _ = _ at bal
    rw [←mul_prod_erase P (fun p => p+1) ymem,←mul_prod_erase P (fun p : ℕ => p) ymem] at bal
    have yx : y+1=2*x := by dsimp [x,y]; ring
    have po : (2:ℕ)^(c-1+(j+1))=2*2^(c-1+j) := by rw [←pow_succ',Nat.add_assoc]
    change y * ((y+1)*_) = 2^(c-1+(j+1))*(y*_) at bal
    rw [yx,po] at bal
    have nxt : x * (∏p∈P.erase y,(p+1)) = 2^(c-1+j)*(∏p∈P.erase y,p) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<2*y by positivity)
      linear_combination bal
    exact ih (by omega) (P.erase y) (fun p h=>primes p (mem_of_mem_erase h)) (fun p h=>lower p (mem_of_mem_erase h)) nxt i ip (by omega)

private theorem period {q m d t : ℕ} (h : m%d=t)
    (cy : 2^d ≡ 1 [MOD q]) : 2^m ≡ 2^t [MOD q] := by
  calc 2^m = 2^t*(2^d)^(m/d) := by rw [←pow_mul,←pow_add,←h,Nat.mod_add_div]
       _ ≡ 2^t*1^(m/d) [MOD q] := (cy.pow _).mul_left _
       _ = 2^t := by simp

theorem bad_chain {c w : ℕ} (hc : 7 ≤ c) (pc : c.Prime) (hw : w=2^(c-1))
    (chain : ∀ i : ℕ, 1 ≤ i → i ≤ c → (2^i*(w-1)+1).Prime) : False := by
  have wb : 64 ≤ w := by rw [hw]; exact (by decide : 64 ≤ 2^6).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have cd3 : ¬3∣c := by intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pc).mp h; omega
  have odd := Nat.odd_iff.mp (pc.odd_of_ne_two (by omega))
  by_cases three : 3 ∣ c-1
  · obtain ⟨m,hm⟩ := three
    have mp : 1 ≤ m := by omega
    let v := 2^m
    let D := v+1
    let j := 2*m-1
    let Q := 2^j*(w-1)+1
    have J : j+1=2*m := by dsimp [j]; omega
    have pq : Q.Prime := chain j (by dsimp [j]; omega) (by dsimp [j]; omega)
    have vv : 2 ≤ v := (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) mp)
    have weq : w=v^3 := by rw [hw,hm,mul_comm 3 m,pow_mul]
    have vD : (v : ZMod D) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      exact_mod_cast (ZMod.natCast_eq_zero_iff D D).mpr (dvd_refl D)
    have twoj : (2:ℕ)*2^j=v^2 := by
      rw [←pow_succ', J, mul_comm 2 m, pow_mul]
    have d : D ∣ 2*Q := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have castj : (2:ZMod D)*(2:ZMod D)^j=(v:ZMod D)^2 := by simpa using congrArg (fun a : ℕ => (a : ZMod D)) twoj
      have castw : (w:ZMod D)=(v:ZMod D)^3 := by simpa using congrArg (fun a : ℕ => (a : ZMod D)) weq
      dsimp only [Q]
      push_cast [Nat.cast_sub (show 1 ≤ w by omega)]
      rw [mul_add,←mul_assoc,castj,castw,vD]
      ring
    have oddD : Odd D := by
      have ev : Even v := (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : m≠0)))
      exact ev.add_one
    have cop : Nat.Coprime D 2 := (Nat.coprime_two_right.mpr oddD)
    have dv := cop.dvd_of_dvd_mul_left d
    have lt : D<Q := by
      have jpos : 1 ≤ 2^j := Nat.one_le_two_pow
      have g := Nat.mul_le_mul_right (w-1) jpos
      have : v+1<w := by rw [weq]; nlinarith only [vv,sq_nonneg ((v:ℤ)-2),Nat.mul_le_mul_right (v*v) vv,Nat.mul_le_mul_right v vv]
      dsimp [D,Q]; omega
    rcases (Nat.dvd_prime pq).mp dv with one|eq <;> dsimp [D] at * <;> omega
  · have cases : c%12=5 ∨ c%12=11 := by
      have mix := Nat.mod_add_div c 12
      generalize hr : c%12 = r at mix ⊢
      have rlt : r < 12 := hr ▸ Nat.mod_lt c (by decide)
      interval_cases r <;> omega
    rcases cases with h|h
    · have z := period (q:=13) (d:=12) (m:=c-1) (t:=4) (by omega) (by decide)
      change 2^(c-1)%13=3 at z
      rw [←hw] at z
      have dv : 13 ∣ 2^5*(w-1)+1 := by norm_num; omega
      have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) (chain 5 (by decide) (by omega))).mp dv
      norm_num at e; omega
    · have z := period (q:=5) (d:=4) (m:=c-1) (t:=2) (by omega) (by decide)
      change 2^(c-1)%5=4 at z
      rw [←hw] at z
      have dv : 5 ∣ 2^3*(w-1)+1 := by norm_num; omega
      have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (chain 3 (by decide) (by omega))).mp dv
      norm_num at e; omega

end AurSeed

