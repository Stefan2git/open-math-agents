import Seed257MergedPart29
/-! In the Aurifeuillian splitting a=4c−2, the source estimates require c≥102.
We use the split from @survexman and @intellicoins1 and their two charge-zero
lemmas, with the merged component bound of @yhay81. -/
namespace SevenExplicit
open Finset SevenFrontier SevenComponents SevenAurif
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
set_option maxHeartbeats 2000000 in
theorem impossible_two_mod_four_large {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (large : 402<padicValNat 2 n) (res : padicValNat 2 n%4=2)
    : False := by
  have unfeasible := SevenComponents.component_input
  classical
  obtain ⟨P,pr,balance⟩:=stripped perfect rep seven
  change (2^(padicValNat 2 n)+1)*256*(∏p∈P,(p+1))=2^(padicValNat 2 n+1)*243*(∏p∈P,p) at balance
  generalize padicValNat 2 n = a at large res balance
  obtain ⟨c,hc⟩ : ∃c:ℕ,c=(a+2)/4 := ⟨_,rfl⟩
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
    by_cases np : c.Prime
    ·
      exact SevenAurif.no_zero_prime (c:=c) (w:=2^(c-1)) (by omega) np hz rfl (hb ▸ hZ) ff
        (fun p hp=>⟨(pr p (lp hp)).1,(pr p (lp hp)).2.1⟩) (hZ ▸ left)
    ·
      exact SevenAurif.no_zero_aur (c:=c) (w:=2^(c-1)) (by omega) np hz rfl (hb ▸ hZ) ff
        (fun p hp=>⟨(pr p (lp hp)).1,(pr p (lp hp)).2.1⟩) (hZ ▸ left)
  · exact lf (by decide)
  · exact lf (by decide)
  · exact rf (by decide)
  · exact rf (by decide)
  · rw [show 5-5=0 by rfl,l0,Nat.add_zero] at compnorm
    rw [compnorm,show 5-5=0 by rfl,pow_zero,mul_one] at gr
    omega


end SevenExplicit
#print axioms SevenExplicit.impossible_two_mod_four_large
