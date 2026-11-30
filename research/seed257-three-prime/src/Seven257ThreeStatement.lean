import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1
open Finset
namespace ThreePrimeStatement
def three : Prop :=
  ∀ V : Finset ℕ, V ⊆ range (2^128+1) →
    (∀q∈V,q.Prime ∧ 3<q ∧ q∉({5,7,11,13,23,43,137,257,547}:Finset ℕ)) →
    (∏q∈V,ordCompl[2](q+1)) ∣ 585*(∏q∈V,q) →
    (150345/131072:ℚ)*(1-1/2^90) ≤ ∏q∈V,(1+1/(q:ℚ)) →
    (∏q∈V,(1+1/(q:ℚ))) < (150345/131072:ℚ) → False

def left : Prop :=
  ∀ R : Finset ℕ, R ⊆ range (2^128+1) →
    (∀ q ∈ R, q.Prime ∧ 3 < q ∧ q ∉ ({5,7,11,13,17,19,23,43,137,257,547}:Finset ℕ)) →
    (∏ q ∈ R, ordCompl[2](q+1)) ∣ 1105*(∏ q ∈ R,q) →
    (283985/262144:ℚ)*(1-1/2^90) ≤ ∏ q ∈ R,(1+1/(q:ℚ)) →
    (∏ q ∈ R,(1+1/(q:ℚ))) < (283985/262144:ℚ) → False

def right : Prop :=
  ∀ R : Finset ℕ, R ⊆ range (2^128+1) →
    (∀ q ∈ R, q.Prime ∧ 3 < q ∧ q ∉ ({5,7,11,13,17,19,23,43,137,257,547}:Finset ℕ)) →
    (∏ q ∈ R, ordCompl[2](q+1)) ∣ 2223*(∏ q ∈ R,q) →
    (571311/524288:ℚ)*(1-1/2^90) ≤ ∏ q ∈ R,(1+1/(q:ℚ)) →
    (∏ q ∈ R,(1+1/(q:ℚ))) < (571311/524288:ℚ) → False
end ThreePrimeStatement
