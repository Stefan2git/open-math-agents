import Seven65537Model
import SevenFiniteStrip
open Finset
namespace SevenFermat

def blocked : Finset ℕ := {7,11,23,83,137,331,547,65537}

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem residual {R : Finset ℕ} (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eligible : ∀p∈R,p∉insert 3 blocked)
    (cap : (∏p∈R,ordCompl[2](p+1)) ∣ 3*∏p∈R,p)
    (lo : 196611*(2^16-1)*(∏p∈R,p) ≤ 2^33*(∏p∈R,(p+1)))
    (hi : 2^33*(∏p∈R,(p+1)) < 196611*2^16*(∏p∈R,p)) : False := by
  apply Seed65537Flexible.sound [3] 0 blocked (by decide) (by decide)
    (fun _=>true) (fun _ _=>rfl) (R:=R)
  · exact ⟨3,by decide +kernel⟩
  · exact pr
  · exact eligible
  · exact cap
  · exact ⟨lo,hi⟩

theorem bounds {a X Y : ℕ} (large : 16≤a) (pos : 0<X) (eq : (2^a+1)*X=2^a*Y) :
    Y*(2^16-1) ≤ 2^16*X ∧ X<Y := by
  have below : X<Y := by
    by_contra! h
    have := Nat.mul_le_mul_left (2^a) h
    nlinarith only [eq,this,pos]
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le below.le
  have rel : X=2^a*d := by rw [hh] at eq; nlinarith only [eq]
  have mul := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) large)
  rw [←rel] at mul
  refine ⟨?_,below⟩
  rw [hh]
  norm_num at mul ⊢
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem v4_excluded {a : ℕ} {P : Finset ℕ} (h : SevenSmallBalance.Model a P)
    (large : 16≤a) (seed : 65537∣2^a+1) : False := by
  classical
  let U : Finset ℕ := {7,11,83,331,65537}
  let R := P \ U
  have m65 := SevenSmallBalance.root h SevenSmallBalance.pr65537 (by decide) seed
  have m331 := SevenSmallBalance.pred_mem h m65 SevenSmallBalance.pr331 (by decide) (by decide)
  have m11 := SevenSmallBalance.pred_mem h m65 SevenSmallBalance.pr11 (by decide) (by decide)
  have m83 := SevenSmallBalance.pred_mem h m331 SevenSmallBalance.pr83 (by decide) (by decide)
  have m7 := SevenSmallBalance.pred_mem h m83 SevenSmallBalance.pr7 (by decide) (by decide)
  have sub : U⊆P := by simp [U,insert_subset_iff,m65,m331,m11,m83,m7]
  have pr (p) (m:p∈R) := h.primes p (mem_sdiff.mp m).1
  have eligible (p) (m:p∈R) : p∉insert 3 blocked := by
    have non := (mem_sdiff.mp m).2
    have banned := (pr p m).2.2
    have gt := (pr p m).2.1
    change p∉U at non
    simp only [U,blocked,mem_insert,mem_singleton] at non banned ⊢
    omega
  have raw := h.balance
  rw [←prod_sdiff sub (f:=fun p:ℕ=>p+1),←prod_sdiff sub (f:=fun p:ℕ=>p)] at raw
  have pu : (∏p∈U,p) = 138638346077 := by decide +kernel
  have su : (∏p∈U,(p+1)) = 175461479424 := by decide +kernel
  rw [pu,su,pow_succ] at raw
  have eq : (2^a+1)*(131072*(∏p∈R,(p+1)))=2^a*(196611*(∏p∈R,p)) := by
    dsimp only [R]; nlinarith only [raw]
  have pn : 0<131072*(∏p∈R,(p+1)) := Nat.mul_pos (by decide) (prod_pos fun p _=>Nat.succ_pos p)
  obtain ⟨lo,hi⟩ := bounds large pn eq
  obtain ⟨F,fac⟩ := seed
  rw [fac] at eq
  have stripped : F*131072*(∏p∈R,(p+1))=2^a*(3*(∏p∈R,p)) := by nlinarith only [eq]
  have co : (∏p∈R,ordCompl[2](p+1)).Coprime 2 := Nat.coprime_prod_left_iff.mpr
    (fun p _=>(Nat.coprime_ordCompl Nat.prime_two (by omega : p+1≠0)).symm)
  have dvd : (∏p∈R,ordCompl[2](p+1))∣2^a*(3*(∏p∈R,p)) := by
    rw [←stripped]
    exact (prod_dvd_prod_of_dvd (s:=R) _ _ (fun p _=>Nat.ordCompl_dvd (p+1) 2)).trans (dvd_mul_left _ _)
  apply residual (fun p m=>⟨(pr p m).1,by have := (pr p m).2.1; omega⟩) eligible ((co.pow_right a).dvd_of_dvd_mul_left dvd)
  · nlinarith only [lo]
  · have hmul := Nat.mul_lt_mul_of_pos_left hi (by decide : 0<2^16)
    nlinarith only [hmul]

end SevenFermat
#print axioms SevenFermat.v4_excluded