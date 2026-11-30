import Seed257MergedPart28
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenAurif
open Finset SevenFrontier SevenComponents
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
set_option maxHeartbeats 1000000 in
theorem no_zero_prime {c F Y z w : ℕ} {P : Finset ℕ}
    (large : 7≤c) (prime : c.Prime)
    (hz : z=2^c) (hw : w=2^(c-1)) (hY : Y=2^(2*c-1))
    (factor : F+z=Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q)
    (balance : F*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  have zw : z=2*w := by rw [hz,hw,←pow_succ']; congr 1; omega
  have yw : Y=z*w := by rw [hY,hz,hw,←pow_add]; congr 1; omega
  have w8 : 8≤w := by
    rw [hw]; exact (by decide : 8≤2^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have yp : 0<Y := by rw [hY]; positivity
  have floorP (q) (hq:q∈P) : w≤q := by
    have product : 0<∏p∈P.erase q,p := prod_pos (fun p hp=>(pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have qineq : (F*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p) := by
      have step:=Nat.mul_le_mul_left (F*(q+1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have h1 : (F+z)*q=(Y+1)*q := by rw [factor]
    have h2 := Nat.mul_le_mul_left z (show q+1≤w by omega)
    nlinarith only [qb,h1,h2,yw,factor]

  have seed : F=2^c*(w-1)+1 := by
    have ep : w-1+1=w := by omega
    have ex := congrArg (fun t : ℕ => z*t) ep
    rw [Nat.mul_add,Nat.mul_one] at ex
    rw [←hz]; omega
  have exp : 2*c-1=c-1+c := by omega
  have eq := balance
  rw [seed,hY,exp] at eq
  exact AurSeed.bad_chain large prime hw
    (AurSeed.peel (by omega) hw (by omega) c le_rfl P (fun q h=>⟨(pr q h).1,by have := (pr q h).2; omega⟩) floorP eq)

set_option maxHeartbeats 2000000 in
theorem aurifeuillian_prime (unfeasible : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False)
    {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (large : 10000≤padicValNat 2 n) (res : padicValNat 2 n%4=2)
    (np : ((padicValNat 2 n+2)/4).Prime) : False := by
  classical
  obtain ⟨P,pr,balance⟩:=stripped perfect rep seven
  change (2^(padicValNat 2 n)+1)*256*(∏p∈P,(p+1))=2^(padicValNat 2 n+1)*243*(∏p∈P,p) at balance
  generalize padicValNat 2 n = a at large res np balance
  obtain ⟨c,hc⟩ : ∃c:ℕ,c=(a+2)/4 := ⟨_,rfl⟩
  rw [←hc] at np
  obtain ⟨b,hb⟩ : ∃b:ℕ,b=2*c-1 := ⟨_,rfl⟩
  have ab : a=2*b := by omega
  have raw : (2^a+1)*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by
    have pow : (2:ℕ)^(a+1)=256*2^(a-7) := by
      calc 2^(a+1)=2^(8+(a-7)) := by congr 1; omega
           _=256*2^(a-7) := by rw [pow_add]; norm_num
    rw [pow] at balance
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<256)
    linear_combination balance
  obtain ⟨z,hz⟩ : ∃z:ℕ,z=2^c := ⟨_,rfl⟩
  obtain ⟨Z,hZ⟩ : ∃Z:ℕ,Z=2^b := ⟨_,rfl⟩
  have zz : z*z=2*Z := by rw [hz,hZ,←pow_add,←pow_succ']; congr 1; omega
  have big : 2^101*z≤Z := by
    rw [hz,hZ,←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have z1 : 1≤z := by rw [hz]; exact Nat.one_le_two_pow
  have zle : 256*z≤Z := by nlinarith only [big,z1]
  obtain ⟨F,ff⟩ : ∃F:ℕ,F+z=Z+1 := ⟨Z+1-z,by omega⟩
  have fac : F*(Z+1+z)=2^a+1 := by
    have za : 2^a=Z*Z := by rw [hZ,←pow_add]; congr 1; omega
    have t : (F+z)*(Z+1+z)=(Z+1)*(Z+1+z) := by rw [ff]
    rw [za]
    nlinarith only [t,zz]
  obtain ⟨G,hG⟩ : ∃G:ℕ,G=Z+1+z := ⟨_,rfl⟩
  rw [←hG] at fac
  have eqFG : F*G*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by rw [fac]; exact raw
  obtain ⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source P F G _ (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) eqFG
  obtain ⟨u,h,hu,hh,cform,dform⟩:=dyadic_split cd
  have lp : L⊆P := un ▸ subset_union_left
  have rp : R⊆P := un ▸ subset_union_right
  have fl := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
  have gr := source_le (fun p hp=>(pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at gr right
  have norm := aur_normalized hh ab hZ (by omega) hu fl gr (by omega) (by omega)
  have compnorm : a-7-u+((3^(5-h):ℕ).log2)=b := by have := (levels hh).2.2; omega
  have ZQ : (Z:ℚ)=(2:ℚ)^b := by rw [hZ]; push_cast; rfl
  have ffQ : (F:ℚ)+z=Z+1 := by exact_mod_cast ff
  have GQ : (G:ℚ)=Z+1+z := by exact_mod_cast hG
  have bigQ : (2:ℚ)^101*z≤Z := by exact_mod_cast big
  have z1Q : (1:ℚ)≤z := by exact_mod_cast z1
  have flo : (2:ℚ)^b≤(1+1/(2:ℚ)^100)*F := by
    rw [←ZQ]; norm_num at bigQ ⊢; linarith only [bigQ,ffQ,z1Q]
  have fhi : (F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^b := by
    rw [←ZQ]; norm_num at bigQ ⊢; linarith only [bigQ,ffQ,z1Q]
  have glo : (2:ℚ)^b≤(1+1/(2:ℚ)^100)*G := by
    rw [←ZQ]; norm_num at bigQ ⊢; linarith only [bigQ,GQ,z1Q]
  have ghi : (G:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^b := by
    rw [←ZQ]; norm_num at bigQ ⊢; linarith only [bigQ,GQ,z1Q]
  have ex (h u t F : ℕ) (S : Finset ℕ) (choice : h=1 ∨ h=2) (norm : u+((3^h:ℕ).log2)=t)
      (pos : 0<F) (lo : (2:ℚ)^t≤(1+1/(2:ℚ)^100)*F) (hi : (F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^t)
      (sp:∀p∈S,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
      (e:F*(∏q∈S,(q+1))=2^u*3^h*(∏q∈S,q)) : False := by
    apply unfeasible h t F S choice pos lo hi sp
    rw [←norm,pow_add]
    change F*2^(((3^h:ℕ).log2))*(∏q∈S,(q+1))=2^u*2^(((3^h:ℕ).log2))*3^h*(∏q∈S,q)
    linear_combination 2^(((3^h:ℕ).log2))*e
  have lf := fun ch => ex h u b F L ch norm (by omega) flo fhi (fun p hp=>pr p (lp hp)) left
  have rf := fun ch => ex (5-h) (a-7-u) b G R ch compnorm (by omega) glo ghi (fun p hp=>pr p (rp hp)) right
  have l0 : ((3^0:ℕ).log2)=0 := by decide
  interval_cases h
  · rw [l0,Nat.add_zero] at norm
    rw [norm,pow_zero,mul_one] at left
    exact no_zero_prime (c:=c) (w:=2^(c-1)) (by omega) np hz rfl (hb ▸ hZ) ff
      (fun p hp=>⟨(pr p (lp hp)).1,(pr p (lp hp)).2.1⟩) (hZ ▸ left)
  · exact lf (by decide)
  · exact lf (by decide)
  · exact rf (by decide)
  · exact rf (by decide)
  · rw [show 5-5=0 by rfl,l0,Nat.add_zero] at compnorm
    rw [compnorm,show 5-5=0 by rfl,pow_zero,mul_one] at gr
    omega


end SevenAurif

theorem Seed257ParentAssembly.mergedH2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1.H2 := by
  refine ⟨10000,?_⟩
  intro n perfect rep seven _ _ data
  by_contra! h
  exact SevenAurif.aurifeuillian_prime SevenComponents.component_input perfect rep seven (by omega) data.1 data.2
