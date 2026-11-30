import BSDGaussianReduction

/-!
Local arithmetic Euler factors of the congruent-number curve of parameter five.
The final comparison treats every rational prime and both actual number-field completions.
The completion residue theorem below was previously proved in the EllipticCurves / LSG
code incorporated by @ysanatomic in Left to Solve PR 8960. Its license is reproduced here.
The remaining sections prove the curve-specific descent, ramification, and factor comparisons.
The imported BSDGaussianReduction.lean is in the same directory.
-/

/- Existing completion results from EllipticCurves / LSG. Extracted from Left to Solve PR 8960 (commit 7ff7a04875c04aa862a82b21046e791d34a20918), with its original license. -/
/-
Portions adapted from EllipticCurves and LSG. LSG copyright (c) 2026. All rights reserved. Both libraries are licensed under the Apache License, Version 2.0.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- EllipticCurves.Mathlib.Basic -/
section
section Group
variable {G H : Type*} [Group G] [Group H]
end Group
section Units
variable {α : Type*} [Monoid α]
end Units
section modPow
namespace Units.modPow
variable {α β : Type*} [CommMonoid α] [CommMonoid β] {a b c : α}
open QuotientGroup
end Units.modPow
end modPow
section Ideal
end Ideal
section LinearAlgebra
end LinearAlgebra
section Valuation
open Polynomial
variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (ν : Valuation L Γ)
  {t a b : L}
end Valuation
section DedekindDomain
open IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable (R) (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra R B]
namespace IsDiscreteValuationRing
variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {A}
end IsDiscreteValuationRing
namespace IsDedekindDomain.HeightOneSpectrum
variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]
 

private def comapOfNeBot (ψ : B →+* C) (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) :
    HeightOneSpectrum B where
  asIdeal := w.asIdeal.comap ψ
  isPrime := w.isPrime.comap ψ
  ne_bot := hne
variable {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]
 

private theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']
end IsDedekindDomain.HeightOneSpectrum
end DedekindDomain
namespace Polynomial
variable {R : Type*} [CommRing R] {g : R[X]}
section
variable [Nontrivial R] {q : R[X]} {n : ℕ}
end
section Sylvester
open Module LinearMap LinearEquiv
variable [Nontrivial R] {p : R[X]} {n : ℕ}
end Sylvester
end Polynomial
open Polynomial LinearMap LinearEquiv
namespace AdjoinRoot
variable {R : Type*} [CommRing R] {g : R[X]} {n : ℕ}
section Map
variable {S : Type*} [CommRing S] (σ : R →+* S)
end Map
end AdjoinRoot
section EtaleDecomposition
open Polynomial UniqueFactorizationMonoid
namespace Polynomial
variable {K : Type*} [Field K] {f : K[X]}
namespace Factors
end Factors
end Polynomial
namespace AdjoinRoot
variable {K : Type*} [Field K] {f : K[X]}
end AdjoinRoot
end EtaleDecomposition
section NumberField
open NumberField
variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable [NumberField K] [FiniteDimensional K L]
end NumberField
section Discriminant
open NumberField Module
variable {K : Type*} [Field K] [NumberField K]
end Discriminant
end

/- EllipticCurves.Mathlib.AdicCompletionExtension -/
section
open Polynomial IsDedekindDomain WithZero
namespace IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
 
theorem valued_irreducible_adicCompletionIntegers {π : v.adicCompletionIntegers K}
    (hπ : Irreducible π) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) = exp (-1) := by
  have hgen : IsLocalRing.maximalIdeal (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰).valuationSubring = Ideal.span {π} := hπ.maximalIdeal_eq
  have huni := Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) hgen
  rwa [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (v.valuedAdicCompletion_surjective K)] at huni
 

theorem valuation_maximalIdeal_adicCompletionIntegers (x : v.adicCompletion K) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
      (v.adicCompletion K) x = Valued.v x := by
  
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := v.adicCompletionIntegers K) x
  rw [map_div₀, map_div₀]
  suffices h : ∀ y : v.adicCompletionIntegers K,
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
        (v.adicCompletion K) (algebraMap _ _ y) = Valued.v (algebraMap _ _ y) by
    rw [h, h]
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hπ
  rw [valuation_of_algebraMap]
  
  have hu1 : (IsDiscreteValuationRing.maximalIdeal
      (v.adicCompletionIntegers K)).intValuation (u : v.adicCompletionIntegers K) = 1 := by
    simp [IsDiscreteValuationRing.maximalIdeal]
  have hu2 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (u : v.adicCompletionIntegers K)) = 1 :=
    (Valuation.valuationSubring.integers (v := Valued.v)).valuation_unit u
  
  have hπ1 : (IsDiscreteValuationRing.maximalIdeal
      (v.adicCompletionIntegers K)).intValuation π = exp (-1) :=
    (IsDiscreteValuationRing.maximalIdeal _).intValuation_singleton hπ.ne_zero
      hπ.maximalIdeal_eq
  have hπ2 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) =
      exp (-1) := v.valued_irreducible_adicCompletionIntegers hπ
  simp only [map_mul, map_pow]
  rw [hu1, hu2, hπ1, hπ2]
 

theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'
 

noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_lt_one (K := K) x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha
end IsDedekindDomain.HeightOneSpectrum
end

#print axioms IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers

namespace BSDIntegralCoordinates
open WeierstrassCurve Polynomial

variable {R K : Type*} [CommRing R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]

private theorem lift_quartic (a b c : R) (x : K)
    (h : x^4 + (algebraMap R K a*x^2 + algebraMap R K b*x + algebraMap R K c)=0) :
    ∃ y : R, algebraMap R K y=x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨X^4 + (C a*X^2+C b*X+C c), monic_X_pow_add (by compute_degree!),?_⟩
  simpa using h

private theorem lift_quadratic (a b : R) (x : K)
    (h : x^2 + (algebraMap R K a*x + algebraMap R K b) = 0) :
    ∃ y : R, algebraMap R K y=x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨X^2 + (C a*X+C b),monic_X_pow_add (by compute_degree!),?_⟩
  simpa using h

/-- If the scaling parameter belongs to the base ring (possibly as a nonunit), the translations also belong to it. -/
theorem lift_coordinates (E M : WeierstrassCurve R) (C : VariableChange K) (v : R)
    (hv : algebraMap R K (v:R) = (C.u:K))
    (change_eq : M.map (algebraMap R K) = C • E.map (algebraMap R K)) :
    ∃ r s t : R, algebraMap R K r=C.r ∧ algebraMap R K s=C.s ∧ algebraMap R K t=C.t := by
  let φ := algebraMap R K
  have weight (n : ℕ) (a b : K) (h : a = (↑C.u⁻¹:K)^n*b) : (C.u:K)^n*a=b := by
    rw [h,←mul_assoc,←mul_pow,Units.mul_inv,one_pow,one_mul]
  have b6 : (C.u:K)^6 * φ M.b₆ = φ E.b₆ + 2*C.r*φ E.b₄+C.r^2*φ E.b₂+4*C.r^3 := by
    apply weight
    rw [← map_b₆,change_eq,variableChange_b₆,map_b₆,map_b₄,map_b₂]
  have b8 : (C.u:K)^8 * φ M.b₈ = φ E.b₈+3*C.r*φ E.b₆+3*C.r^2*φ E.b₄+C.r^3*φ E.b₂+3*C.r^4 := by
    apply weight
    rw [← map_b₈,change_eq,variableChange_b₈,map_b₈,map_b₆,map_b₄,map_b₂]
  obtain ⟨r,hr⟩ := lift_quartic (-E.b₄) (-(2*E.b₆+(v:R)^6*M.b₆))
    ((v:R)^8*M.b₈-E.b₈) C.r (by
      simp only [map_neg,map_add,map_sub,map_mul,map_pow,map_ofNat,hv]
      dsimp only [φ] at b6 b8
      linear_combination b8 - C.r*b6)
  have a2 : (C.u:K)^2 * φ M.a₂ = φ E.a₂-C.s*φ E.a₁+3*C.r-C.s^2 := by
    apply weight
    change (M.map φ).a₂ = _
    rw [change_eq,variableChange_a₂]
    rfl
  obtain ⟨s,hs⟩ := lift_quadratic E.a₁ ((v:R)^2*M.a₂-E.a₂-3*r) C.s (by
    simp only [map_sub,map_mul,map_pow,map_ofNat,hv,hr]
    dsimp only [φ] at a2
    linear_combination a2)
  have a6 : (C.u:K)^6 * φ M.a₆ = φ E.a₆+C.r*φ E.a₄+C.r^2*φ E.a₂+C.r^3
      -C.t*φ E.a₃-C.t^2-C.r*C.t*φ E.a₁ := by
    apply weight
    change (M.map φ).a₆ = _
    rw [change_eq,variableChange_a₆]
    rfl
  obtain ⟨t,ht⟩ := lift_quadratic (E.a₃+r*E.a₁)
    ((v:R)^6*M.a₆-E.a₆-r*E.a₄-r^2*E.a₂-r^3) C.t (by
      simp only [map_add,map_sub,map_mul,map_pow,hv,hr]
      dsimp only [φ] at a6
      linear_combination a6)
  exact ⟨r,s,t,hr,hs,ht⟩

#print axioms lift_coordinates
end BSDIntegralCoordinates

namespace BSDGaussianDyadic

/-- A proposed change of scale by a dyadic uniformizer for y²=x³−25x
makes both a₁ and a₃ vanish on the special fiber. -/
theorem dyadic_coefficients {R : Type*} [CommRing R] [IsDomain R]
    {u e : R} (prime : Prime u) (two : (2:R)=e*u^2)
    (residue_two : ∀ z:R, u ∣ z ∨ u ∣ z-1)
    (r s t a₁ a₂ a₃ a₄ a₆ : R)
    (c1 : u*a₁=2*s) (c2 : u^2*a₂=3*r-s^2) (c3 : u^3*a₃=2*t)
    (c4 : u^4*a₄= -25+3*r^2-2*s*t) (c6 : u^6*a₆=r^3-25*r-t^2) :
    u ∣ a₁ ∧ u ∣ a₃ := by
  have one : u ∣ a₁ := by
    refine ⟨e*s, mul_left_cancel₀ prime.ne_zero ?_⟩
    linear_combination c1 + s*two
  have rform : r-s^2=u^2*(a₂-e*r) := by linear_combination -c2 - r*two
  have nor : ¬ u ∣ r := by
    rintro ⟨r₀,hr⟩
    rw [hr] at c4
    apply prime.not_unit
    rw [isUnit_iff_dvd_one]
    refine ⟨u*(13*e-3*r₀^2+e*s*t+u^2*a₄),?_⟩
    linear_combination -c4 + (13+s*t)*two
  have ds : u ∣ s-1 := (residue_two s).resolve_left (by
    rintro ⟨s₀,hs⟩
    apply nor
    exact ⟨u*(s₀^2+a₂-e*r),by rw [hs] at rform; linear_combination rform⟩)
  obtain ⟨z,hz⟩ := ds
  have seq : s=1+u*z := by linear_combination hz
  let b := a₂-e*r+z^2+e*u*z
  have req : r=1+u^2*b := by
    rw [seq] at rform
    dsimp [b]
    linear_combination rform + u*z*two
  have minus : r-5=u^2*(b-2*e) := by linear_combination req - 2*two
  have plus : r+5=u^2*(b+3*e) := by linear_combination req + 3*two
  let w := r*(b-2*e)*(b+3*e)-u^2*a₆
  have tp : t^2=u^4*w := calc
    _ = r*(r-5)*(r+5)-u^6*a₆ := by linear_combination c6
    _ = _ := by rw [minus,plus]; dsimp [w]; ring
  have dt : u ∣ t := prime.dvd_of_dvd_pow (n:=2) ⟨u^3*w,by rw [tp]; ring⟩
  obtain ⟨k,hk⟩ := dt
  have kp : k^2=u^2*w := by
    apply mul_left_cancel₀ (pow_ne_zero 2 prime.ne_zero)
    rw [hk,mul_pow] at tp
    linear_combination tp
  obtain ⟨j,hj⟩ := prime.dvd_of_dvd_pow (n:=2) (show u ∣ k^2 from ⟨u*w,by rw [kp]; ring⟩)
  refine ⟨one,⟨e*j,mul_left_cancel₀ (pow_ne_zero 3 prime.ne_zero) ?_⟩⟩
  rw [hk,hj] at c3
  linear_combination c3 + u^2*j*two

/-- The candidate smaller model has singular reduction at any residue map killing the scale. -/
theorem singular_model {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    (f : R →+* k) {u e : R} (prime : Prime u) (hu : f u=0) (two : (2:R)=e*u^2)
    (residue_two : ∀ z:R, u ∣ z ∨ u ∣ z-1) (r s t : R) (M : WeierstrassCurve R)
    (c1 : u*M.a₁=2*s) (c2 : u^2*M.a₂=3*r-s^2) (c3 : u^3*M.a₃=2*t)
    (c4 : u^4*M.a₄= -25+3*r^2-2*s*t) (c6 : u^6*M.a₆=r^3-25*r-t^2) :
    ¬ M.IsElliptic := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := dyadic_coefficients prime two residue_two r s t _ _ _ _ _ c1 c2 c3 c4 c6
  have twozero := congrArg f two
  simp only [map_ofNat,map_mul,map_pow,hu,zero_pow (by decide : 2≠0),mul_zero] at twozero
  have fourzero : (4:k)=0 := by rw [show (4:k)=2*2 by norm_num,twozero,zero_mul]
  have zero : f M.Δ=0 := by
    simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
      ha,hb,hu,map_ofNat,twozero,fourzero]
  intro good
  exact (M.isUnit_Δ.map f).ne_zero zero

#print axioms singular_model
#print axioms dyadic_coefficients
end BSDGaussianDyadic

namespace BSDGaussianDyadic
open WeierstrassCurve BSDCMReduction

/-- When the scale descends to a dyadic prime u with 2 divisible by u² and
residue field of order two, the resulting integral equation cannot be smooth. -/
theorem no_smooth_at_scale {R K k : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field k]
    (f : R →+* k) {u e:R} (prime : Prime u) (hu : f u=0) (two : (2:R)=e*u^2)
    (residue_two : ∀ z:R, u ∣ z ∨ u ∣ z-1) (M : WeierstrassCurve R) (C : VariableChange K)
    (scale : algebraMap R K u=(C.u:K))
    (eq : M.map (algebraMap R K) = C • five K) : ¬ M.IsElliptic := by
  let φ := algebraMap R K
  have base : (five R).map φ = five K := by ext <;> simp [five,WeierstrassCurve.map,φ,map_ofNat]
  have eq' : M.map φ = C • (five R).map φ := by rw [base]; exact eq
  obtain ⟨r,s,t,hr,hs,ht⟩ := BSDIntegralCoordinates.lift_coordinates (five R) M C u scale eq'
  have weight (n : ℕ) (a b : K) (h : a = (↑C.u⁻¹:K)^n*b) : (C.u:K)^n*a=b := by
    rw [h,←mul_assoc,←mul_pow,Units.mul_inv,one_pow,one_mul]
  apply singular_model f prime hu two residue_two r s t M
  · apply IsFractionRing.injective R K
    simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,scale,hr,hs,ht]
    rw [← pow_one (C.u:K)]
    apply weight
    have H := congrArg WeierstrassCurve.a₁ eq
    change (M.map φ).a₁ = (C • five K).a₁ at H
    rw [variableChange_a₁] at H
    simp only [five,WeierstrassCurve.map,zero_mul,mul_zero,zero_add,add_zero,sub_zero,pow_one] at H ⊢
    exact H
  · apply IsFractionRing.injective R K
    simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,scale,hr,hs,ht]
    apply weight
    have H := congrArg WeierstrassCurve.a₂ eq
    change (M.map φ).a₂ = (C • five K).a₂ at H
    rw [variableChange_a₂] at H
    simp only [five,WeierstrassCurve.map,zero_mul,mul_zero,zero_add,add_zero,sub_zero,pow_one] at H ⊢
    linear_combination H
  · apply IsFractionRing.injective R K
    simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,scale,hr,hs,ht]
    apply weight
    have H := congrArg WeierstrassCurve.a₃ eq
    change (M.map φ).a₃ = (C • five K).a₃ at H
    rw [variableChange_a₃] at H
    simp only [five,WeierstrassCurve.map,zero_mul,mul_zero,zero_add,add_zero,sub_zero,pow_one] at H ⊢
    linear_combination H
  · apply IsFractionRing.injective R K
    simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,scale,hr,hs,ht]
    apply weight
    have H := congrArg WeierstrassCurve.a₄ eq
    change (M.map φ).a₄ = (C • five K).a₄ at H
    rw [variableChange_a₄] at H
    simp only [five,WeierstrassCurve.map,zero_mul,mul_zero,zero_add,add_zero,sub_zero,pow_one] at H ⊢
    linear_combination H
  · apply IsFractionRing.injective R K
    simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,scale,hr,hs,ht]
    apply weight
    have H := congrArg WeierstrassCurve.a₆ eq
    change (M.map φ).a₆ = (C • five K).a₆ at H
    rw [variableChange_a₆] at H
    simp only [five,WeierstrassCurve.map,zero_mul,mul_zero,zero_add,add_zero,sub_zero,pow_one] at H ⊢
    linear_combination H

#print axioms no_smooth_at_scale
end BSDGaussianDyadic

namespace BSDGaussianDyadic
open WeierstrassCurve BSDCMReduction IsLocalRing

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

/-- A smooth integral candidate for E₅ forces its change of scale to be a
uniformizer when two has ramification index two. -/
theorem forced_scale (π : R) (ε : Rˣ) (two : (2:R)=(ε:R)*π^2) (fiveunit : IsUnit (5:R))
    (M : WeierstrassCurve R) [M.IsElliptic] (C : VariableChange K)
    (eq : M.map (algebraMap R K)=C • five K) :
    ∃ u : R, algebraMap R K u=(C.u:K) ∧ Associated u π := by
  let φ := algebraMap R K
  have disc : (C.u:K)^12*φ M.Δ=(10:K)^6 := by
    calc
      _ = (C.u:K)^12 * (M.map φ).Δ := by rw [map_Δ]
      _ = _ := by rw [eq,variableChange_Δ,five_delta,←mul_assoc,←mul_pow,Units.mul_inv,one_pow,one_mul]
  let a : R := (10:R)^6 * ↑M.Δ'⁻¹
  have power : (C.u:K)^12 = φ a := by
    apply mul_right_cancel₀ (M.isUnit_Δ.map φ).ne_zero
    rw [disc]
    simp only [a,map_mul,map_pow,map_ofNat,mul_assoc,←map_mul,←M.coe_Δ',Units.inv_mul,map_one,mul_one]
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0<12) (show _root_.IsIntegral R ((C.u:K)^12) by rw [power]; exact isIntegral_algebraMap)
  have ud : u^12*M.Δ=(10:R)^6 := by
    apply IsFractionRing.injective R K
    simpa only [map_mul,map_pow,map_ofNat,hu] using disc
  have ep : (10:R)^6 = π^12 * (5*(ε:R))^6 := by
    rw [show (10:R)=5*2 by norm_num,two]; ring
  have both : Associated (u^12) (π^12) := by
    have h := associated_mul_unit_right (u^12) M.Δ M.isUnit_Δ
    rw [ud,ep] at h
    exact h.trans (associated_mul_unit_left _ _ ((fiveunit.mul ε.isUnit).pow 6))
  exact ⟨u,hu,associated_of_dvd_dvd
    ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 12≠0)).mp both.dvd)
    ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 12≠0)).mp both.symm.dvd)⟩

/-- The actual Euler polynomial of E₅ at a dyadic DVR of ramification index
two and residue field of order two is 1. -/
theorem ramified_factor (π : R) (prime : Prime π) (ε : Rˣ) (two : (2:R)=(ε:R)*π^2)
    (residue_two : ∀ z:R, π ∣ z ∨ π ∣ z-1) : (five K).localPolynomial R=1 := by
  apply localPolynomial_of_bad_cm _ (five_c6 K)
  intro good
  let W := five K
  let V := W.minimal R
  let C := (W.exists_isMinimal R).choose
  let M := integralModel R V
  let φ := algebraMap R K
  let p := IsDiscreteValuationRing.maximalIdeal R
  have valM : p.valuation K (φ M.Δ)=1 := by rw [integralModel_Δ_eq]; exact good.goodReduction
  have non := (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K:=K) (v:=p)).mp valM
  change M.Δ ∉ IsLocalRing.maximalIdeal R at non
  let _ : M.IsElliptic := ⟨by simpa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] using non⟩
  have eq : M.map φ = C • five K := baseChange_integralModel_eq R V
  let f := residue R
  have hπ : f π=0 := by
    apply (residue_eq_zero_iff _).mpr
    simpa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] using prime.not_isUnit
  have f2 : f (2:R)=0 := by rw [two,map_mul,map_pow,hπ,zero_pow (by decide),mul_zero]
  have h5 : IsUnit (5:R) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    change f (5:R) ≠ 0
    rw [show (5:R) = 2*2+1 by norm_num,map_add,map_mul,f2,map_one,zero_mul,zero_add]
    exact one_ne_zero
  obtain ⟨u,hu,ass⟩ := forced_scale π ε two h5 M C eq
  have pu := ass.prime_iff.mpr prime
  have hfu : f u=0 := by
    obtain ⟨c,hc⟩ := ass.symm.dvd
    rw [hc,map_mul,hπ,zero_mul]
  obtain ⟨c,hc⟩ := ass.dvd
  have two' : (2:R)=((ε:R)*c^2)*u^2 := by rw [two,hc]; ring
  exact no_smooth_at_scale f pu hfu two' (fun z => (residue_two z).imp
    (ass.dvd_iff_dvd_left.mpr) (ass.dvd_iff_dvd_left.mpr)) M C hu eq inferInstance

#print axioms forced_scale
#print axioms ramified_factor
end BSDGaussianDyadic

namespace BSDGaussianPlace
open WeierstrassCurve BSDCMReduction NumberField IsDedekindDomain
open IsLocalRing

theorem residue_dichotomy {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (prime : Prime π) (size : Nat.card (ResidueField R)=2) :
    ∀ z:R, π ∣ z ∨ π ∣ z-1 := by
  classical
  haveI : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (ResidueField R)
  have card : Fintype.card (ResidueField R)=2 := Nat.card_eq_fintype_card.symm.trans size
  have zero_or_one (x : ResidueField R) : x=0 ∨ x=1 := by
    by_contra! H
    have n := Finset.card_le_univ ({0,1,x} : Finset (ResidueField R))
    simp [card,Ne.symm H.1,Ne.symm H.2] at n
  intro z
  have div (x:R) (h : residue R x=0) : π ∣ x := by
    have mem := (residue_eq_zero_iff _).mp h
    rwa [prime.irreducible.maximalIdeal_eq,Ideal.mem_span_singleton] at mem
  rcases zero_or_one (residue R z) with H|H
  · exact Or.inl (div _ H)
  · exact Or.inr (div _ (by rw [map_sub,map_one,H,sub_self]))

theorem local_uniformizer {A : Type*} [CommRing A] [IsDedekindDomain A] {K : Type*}
    [Field K] [Algebra A K] [IsFractionRing A K] (v : HeightOneSpectrum A)
    (x:A) (nonzero : x≠0) (principal : v.asIdeal=Ideal.span {x}) :
    Prime (algebraMap A (v.adicCompletionIntegers K) x) := by
  let π := algebraMap A (v.adicCompletionIntegers K) x
  let val := (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))
  have weight : val (π : v.adicCompletion K) = WithZero.exp (-1:ℤ) := by
    change Valued.v ((algebraMap A K x : K) : v.adicCompletion K) = _
    rw [v.valuedAdicCompletion_eq_valuation',v.valuation_of_algebraMap,v.intValuation_singleton nonzero principal]
  have uniform : val.IsUniformizer π := by
    rw [Valuation.IsUniformizer.iff,Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (v.valuedAdicCompletion_surjective K)]
    exact weight
  exact ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr uniform.is_generator).prime

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    {ζ : K}

def gaussianPrime (hζ : IsPrimitiveRoot ζ 4) : HeightOneSpectrum (𝓞 K) :=
  ⟨Ideal.span {hζ.toInteger-1},IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one 2 1 hζ,
    IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot 2 1 hζ⟩

/-- The ramified local polynomial in the completion used by the formal number-field Euler product. -/
theorem gaussian_at_two (hζ : IsPrimitiveRoot ζ 4) :
    let v := gaussianPrime hζ
    ((five K).baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)=1 := by
  classical
  let v := gaussianPrime hζ
  let R := v.adicCompletionIntegers K
  let φ := algebraMap (𝓞 K) R
  let x := hζ.toInteger - 1
  have prime : Prime (φ x) := local_uniformizer v x (IsPrimitiveRoot.zeta_sub_one_prime_of_two_pow (k:=1) hζ).ne_zero rfl
  have idx : Module.finrank ℚ K = 2 :=
    (IsCyclotomicExtension.Rat.finrank 4 K).trans (by decide)
  have ideals := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow 2 1 hζ
  rw [Ideal.map_span,Set.image_singleton,map_natCast,idx,Ideal.span_singleton_pow] at ideals
  have rel : Associated (x^2) (2:𝓞 K) := (Ideal.span_singleton_eq_span_singleton.mp ideals).symm
  have mapped := rel.map φ
  rw [map_pow,map_ofNat] at mapped
  obtain ⟨ε,hε⟩ := mapped
  have size : Nat.card (ResidueField R)=2 := by
    have eq := v.residueFieldEquivAdicCompletionIntegers (K:=K)
    exact (Nat.card_congr eq.toEquiv).symm.trans
      (IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one 2 1 hζ)
  have same : (five K).baseChange (v.adicCompletion K) = five (v.adicCompletion K) := by
    ext <;> simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,five,map_ofNat]
  change ((five K).baseChange (v.adicCompletion K)).localPolynomial R=1
  rw [same]
  exact BSDGaussianDyadic.ramified_factor (φ x) prime ε (by rw [←hε,mul_comm]) (residue_dichotomy _ prime size)

#print axioms residue_dichotomy
#print axioms local_uniformizer
#print axioms gaussian_at_two
end BSDGaussianPlace

namespace BSDGaussianOdd
open WeierstrassCurve BSDCMReduction IsDedekindDomain NumberField

variable {K : Type*} [Field K] [NumberField K] (P : HeightOneSpectrum (𝓞 K))
    (p : ℕ) [hp : Fact p.Prime] [P.asIdeal.LiesOver (Ideal.span {(p:ℤ)})]

theorem completion_val_nat (n : ℕ) :
    (IsDiscreteValuationRing.maximalIdeal (P.adicCompletionIntegers K)).valuation
      (P.adicCompletion K) (n:P.adicCompletion K) = P.intValuation (n:𝓞 K) := by
  rw [P.valuation_maximalIdeal_adicCompletionIntegers]
  have h := P.valuedAdicCompletion_eq_valuation' (K:=K) (algebraMap (𝓞 K) K (n:𝓞 K))
  rw [P.valuation_of_algebraMap] at h
  change Valued.v (algebraMap K (P.adicCompletion K) (algebraMap (𝓞 K) K (n:𝓞 K))) = P.intValuation (n:𝓞 K) at h
  simpa only [map_natCast] using h

theorem valuation_rational_prime :
    P.intValuation (p:𝓞 K)=WithZero.exp (-(P.asIdeal.ramificationIdx ℤ : ℤ)) := by
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  have ne : (p:𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have mapI : I.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p:𝓞 K)} := by
    simp only [I,Ideal.map_span,Set.image_singleton,map_natCast]
  have nb : I.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [mapI]; exact Submodule.span_singleton_eq_bot.mp.mt ne
  have m := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity I P.asIdeal nb
  rw [mapI] at m
  rw [P.intValuation_eq_exp_neg_multiplicity ne,←m]

theorem unit_at_coprime (n : ℕ) (hn : ¬ p ∣ n) : P.intValuation (n:𝓞 K)=1 := by
  apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
  intro h
  have hh := (Ideal.mem_of_liesOver P.asIdeal (Ideal.span {(p:ℤ)}) (n:ℤ)).mpr
    (by simpa only [map_natCast] using h)
  rw [Ideal.mem_span_singleton] at hh
  exact hn (Int.natCast_dvd_natCast.mp hh)

local instance prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem gaussian_at_five [IsCyclotomicExtension {4} ℚ K]
    [P.asIdeal.LiesOver (Ideal.span {(5:ℤ)})] :
    ((five K).baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)=1 := by
  have same : (five K).baseChange (P.adicCompletion K) = five (P.adicCompletion K) := by
    ext <;> simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,five,map_ofNat]
  rw [same]
  apply polynomial_five_uniformizer
  rw [show (10:P.adicCompletion K)=2*5 by norm_num,map_mul]
  have hv5 := completion_val_nat P 5
  have hv2 := completion_val_nat P 2
  change _ = P.intValuation (5:𝓞 K) at hv5
  change _ = P.intValuation (2:𝓞 K) at hv2
  have h5 := valuation_rational_prime P 5
  have h2 := unit_at_coprime P 5 2 (by decide)
  have idx := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (m:=4) 5 K P.asIdeal (by decide)
  rw [idx] at h5
  norm_cast at hv5 hv2 h5 h2
  rw [hv2,h2,hv5,h5,one_mul]
  rfl

#print axioms gaussian_at_five
end BSDGaussianOdd

namespace BSDGaussianOdd
open WeierstrassCurve BSDCMReduction IsDedekindDomain NumberField Polynomial IsLocalRing

theorem map_five {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (five A).map f=five B := by ext <;> simp [five,WeierstrassCurve.map,map_ofNat]

variable {K : Type*} [Field K] [NumberField K] (P : HeightOneSpectrum (𝓞 K))
    (p : ℕ) [hp : Fact p.Prime] [P.asIdeal.LiesOver (Ideal.span {(p:ℤ)})]

theorem completed_card :
    Nat.card (ResidueField (P.adicCompletionIntegers K)) = p ^ P.asIdeal.inertiaDeg ℤ := by
  exact (Nat.card_congr (P.residueFieldEquivAdicCompletionIntegers (K:=K)).toEquiv).symm.trans
    (Ideal.pow_inertiaDeg p P.asIdeal).symm

theorem completed_char : CharP (ResidueField (P.adicCompletionIntegers K)) p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  have mem : (p:𝓞 K) ∈ P.asIdeal := by
    have h := (Ideal.mem_of_liesOver P.asIdeal (Ideal.span {(p:ℤ)}) (p:ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    simpa only [map_natCast] using h
  have h := (Ideal.Quotient.eq_zero_iff_mem (I:=P.asIdeal)).mpr mem
  have z : (p:𝓞 K ⧸ P.asIdeal)=0 := by simpa only [map_natCast] using h
  have eq := congrArg (P.residueFieldEquivAdicCompletionIntegers (K:=K)) z
  change (p : (P.adicCompletionIntegers K) ⧸ maximalIdeal (P.adicCompletionIntegers K)) = 0
  simpa only [map_natCast,map_zero] using eq

noncomputable def standardFactor (p:ℕ) [Fact p.Prime] : Polynomial ℤ :=
  1-C ((p:ℤ)+1-Nat.card (five (ZMod p)).toAffine.Point)*X+C (p:ℤ)*X^2

private theorem five_smooth {R : Type*} [CommRing R] [IsLocalRing R]
    [CharP (ResidueField R) p] (good : ¬ p ∣ 10) : (five R).IsElliptic := by
  constructor
  rw [five_delta]
  apply IsUnit.pow
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [map_ofNat]
  exact fun h => good ((CharP.cast_eq_zero_iff (ResidueField R) p 10).mp h)

/-- The degree-one factor, expressed using the rational curve over the prime field. -/
theorem factor_degree_one (good : ¬ p ∣ 10) (degree : P.asIdeal.inertiaDeg ℤ=1) :
    ((five K).baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)
      = standardFactor p := by
  classical
  let R := P.adicCompletionIntegers K
  let _ := completed_char P p
  let _ : (five R).IsElliptic := five_smooth p good
  have size : Nat.card (ResidueField R)=p := by rw [completed_card P p,degree,pow_one]
  let _ : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (size.trans_ne hp.out.ne_zero)
  let _ := Fintype.ofFinite (ResidueField R)
  let e := ZMod.ringEquivOfPrime (ResidueField R) hp.out (Nat.card_eq_fintype_card.symm.trans size)
  have pts := BSDResidueTransport.card_map_equiv (five (ZMod p)) e
  rw [map_five] at pts
  change ((five K).map _).localPolynomial R=_
  rw [map_five,←map_five (algebraMap R (P.adicCompletion K)),BSDIntegralChange.polynomial_of_integral,map_five,size,←pts]
  rfl

/-- For p congruent to three mod four, the local polynomial at a degree-two
prime is (1+pX)², including p=3. -/
theorem factor_degree_two (good : ¬ p ∣ 10) (inert : p%4=3) (degree : P.asIdeal.inertiaDeg ℤ=2) :
    ((five K).baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)
      = (1+C (p:ℤ)*X)^2 := by
  classical
  let R := P.adicCompletionIntegers K
  let _ := completed_char P p
  let _ : (five R).IsElliptic := five_smooth p good
  have size : Nat.card (ResidueField R)=p^2 := by rw [completed_card P p,degree]
  let _ : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (size.trans_ne (pow_ne_zero _ hp.out.ne_zero))
  let _ := Fintype.ofFinite (ResidueField R)
  let _ : Algebra (ZMod p) (ResidueField R) := (ZMod.castHom (dvd_refl p) _).toAlgebra
  have nonzero : (5:ZMod p)≠0 := by
    intro h
    exact good (dvd_trans ((ZMod.natCast_eq_zero_iff 5 p).mp h) (by decide))
  have eq := BSDIntegralChange.polynomial_inert_extension (K:=P.adicCompletion K) (R:=R) (F:=ZMod p)
    (by simpa only [ZMod.card] using inert) (by rw [ZMod.card,←Nat.card_eq_fintype_card]; exact size)
    5 nonzero (five R) (by simp [map_five,five]) (by simp [map_five,five]) (by simp [map_five,five])
    (by rw [map_five]; simp [five,map_ofNat]; norm_num) (by simp [map_five,five])
  change ((five K).map _).localPolynomial R=_
  simpa only [map_five,ZMod.card] using eq

variable [IsCyclotomicExtension {4} ℚ K]

theorem gaussian_good_split (good : ¬ p ∣ 10) (split : p%4=1) :
    ((five K).baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K) = standardFactor p := by
  apply factor_degree_one P p good
  have nd : ¬ p ∣ 4 := by intro h; have := Nat.le_of_dvd (by decide : 0<4) h; have := hp.out.two_le; omega
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m:=4) p K P.asIdeal nd,
    ←ZMod.natCast_mod p 4,split,Nat.cast_one,orderOf_one]

theorem gaussian_good_inert (good : ¬ p ∣ 10) (inert : p%4=3) :
    ((five K).baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K) = (1+C (p:ℤ)*X)^2 := by
  apply factor_degree_two P p good inert
  have nd : ¬ p ∣ 4 := by
    intro h
    have le := Nat.le_of_dvd (by decide : 0<4) h
    have pp : p=3 := by omega
    subst p
    exact (by decide : ¬ 3 ∣ 4) h
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m:=4) p K P.asIdeal nd,←ZMod.natCast_mod p 4,inert]
  exact orderOf_eq_prime (by decide) (by decide)

#print axioms gaussian_good_split
#print axioms gaussian_good_inert
end BSDGaussianOdd

namespace BSDGaussianPlace
open WeierstrassCurve BSDCMReduction NumberField IsDedekindDomain

theorem eulerFactor_one {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (poly : W.localPolynomial R=1) : W.localEulerFactor R=1 := by
  have inv : PowerSeries.invOfUnit (1:PowerSeries ℤ) 1=1 := by
    simpa using PowerSeries.mul_invOfUnit (1:PowerSeries ℤ) 1 (by simp)
  simp [localEulerFactor,localPowerSeries,poly,inv]

variable {K : Type*} [Field K] [NumberField K] [cyc : IsCyclotomicExtension {4} ℚ K]
    (P : HeightOneSpectrum (𝓞 K))

theorem every_gaussian_two [P.asIdeal.LiesOver (Ideal.span {(2:ℤ)})] :
    ((five K).baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)=1 := by
  let hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have eq : P=gaussianPrime hζ := by
    apply HeightOneSpectrum.ext
    exact IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver 2 1 K hζ P.asIdeal
  subst P
  exact gaussian_at_two hζ

theorem dyadic_euler_factor [P.asIdeal.LiesOver (Ideal.span {(2:ℤ)})] :
    ((five K).baseChange (P.adicCompletion K)).localEulerFactor (P.adicCompletionIntegers K)=1 :=
  eulerFactor_one _ (every_gaussian_two P)

theorem euler_factor_above_five [P.asIdeal.LiesOver (Ideal.span {(5:ℤ)})] :
    ((five K).baseChange (P.adicCompletion K)).localEulerFactor (P.adicCompletionIntegers K)=1 :=
  eulerFactor_one _ (BSDGaussianOdd.gaussian_at_five P)

#print axioms dyadic_euler_factor
#print axioms euler_factor_above_five
end BSDGaussianPlace

namespace BSDGaussianEuler
open BSDGaussianOdd BSDGaussianPlace WeierstrassCurve BSDCMReduction
open NumberField IsDedekindDomain IsLocalRing Polynomial

noncomputable def rationalFactor (p : ℕ) [Fact p.Prime] : ArithmeticFunction ℤ :=
  if p ∣ 10 then 1 else ArithmeticFunction.ofPowerSeries p
    (PowerSeries.invOfUnit (standardFactor p) 1)

theorem standard_inert (p : ℕ) [hp : Fact p.Prime] (good : ¬ p ∣ 10) (inert : p%4=3) :
    standardFactor p = 1+C (p:ℤ)*X^2 := by
  let _ : (five (ZMod p)).IsElliptic := ⟨by
    rw [five_delta,isUnit_iff_ne_zero]
    exact pow_ne_zero _ (fun h => good ((ZMod.natCast_eq_zero_iff 10 p).mp h))⟩
  have pts := BSDInertCM.trace_zero (five (ZMod p)) rfl rfl rfl rfl
    (by simpa only [ZMod.card] using inert)
  rw [ZMod.card] at pts
  simp [standardFactor,pts]

/-- Folding a degree-two norm into the prime variable turns the inert factor
into the Dirichlet square of the degree-one factor. -/
theorem inert_reindex (p : ℕ) :
    ArithmeticFunction.ofPowerSeries (p^2) (PowerSeries.invOfUnit
      (↑((1+C (p:ℤ)*X)^2 : Polynomial ℤ) : PowerSeries ℤ) 1) =
    (ArithmeticFunction.ofPowerSeries p (PowerSeries.invOfUnit
      (↑(1+C (p:ℤ)*X^2 : Polynomial ℤ) : PowerSeries ℤ) 1))^2 := by
  let A : PowerSeries ℤ := 1 + PowerSeries.C (p:ℤ)*PowerSeries.X
  let B : PowerSeries ℤ := 1 + PowerSeries.C (p:ℤ)*PowerSeries.X^2
  let f := A^2
  let F := PowerSeries.invOfUnit f 1
  let G := PowerSeries.invOfUnit B 1
  let h := PowerSeries.HasSubst.X_pow (R:=ℤ) (by decide : 2≠0)
  let S : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := PowerSeries.substAlgHom (R:=ℤ) h
  have poly : S A=B := by
    dsimp [S,A,B]
    rw [map_add,map_one,map_mul]
    simp [PowerSeries.coe_substAlgHom,PowerSeries.subst_X h]
  have inverse1 : f*F=1 := PowerSeries.mul_invOfUnit f 1 (by simp [f,A])
  have inverse2 : B*G=1 := PowerSeries.mul_invOfUnit B 1 (by simp [B])
  have left : B^2*S F=1 := by
    have H := congrArg S inverse1
    rw [map_mul,map_one,show f=A^2 from rfl,map_pow,poly] at H
    exact H
  have right : B^2*G^2=1 := by rw [←mul_pow,inverse2,one_pow]
  have same : S F=G^2 := (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one left)) (left.trans right.symm)
  simp only [Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X]
  change ArithmeticFunction.ofPowerSeries (p^2) F = (ArithmeticFunction.ofPowerSeries p G)^2
  rw [ArithmeticFunction.ofPowerSeries_pow p (by decide : 2≠0),←map_pow]
  change PowerSeries.substAlgHom (R:=ℤ) h F = G^2 at same
  rw [PowerSeries.coe_substAlgHom] at same
  exact congrArg _ same

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    (P : HeightOneSpectrum (𝓞 K)) (p : ℕ) [hp : Fact p.Prime] [P.asIdeal.LiesOver (Ideal.span {(p:ℤ)})]

theorem split_factor (good : ¬ p ∣ 10) (split : p%4=1) :
    ((five K).baseChange (P.adicCompletion K)).localEulerFactor (P.adicCompletionIntegers K)=rationalFactor p := by
  rw [localEulerFactor,localPowerSeries,gaussian_good_split P p good split,completed_card P p]
  have nd : ¬ p ∣ 4 := by intro h; have := Nat.le_of_dvd (by decide : 0<4) h; have := hp.out.two_le; omega
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m:=4) p K P.asIdeal nd,
    ←ZMod.natCast_mod p 4,split,Nat.cast_one,orderOf_one,pow_one,rationalFactor,if_neg good]

theorem inert_factor (good : ¬ p ∣ 10) (inert : p%4=3) :
    ((five K).baseChange (P.adicCompletion K)).localEulerFactor (P.adicCompletionIntegers K)=(rationalFactor p)^2 := by
  rw [localEulerFactor,localPowerSeries,gaussian_good_inert P p good inert,completed_card P p]
  have nd : ¬ p ∣ 4 := by
    intro h
    have le := Nat.le_of_dvd (by decide : 0<4) h
    have pp : p=3 := by omega
    subst p
    exact (by decide : ¬ 3 ∣ 4) h
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m:=4) p K P.asIdeal nd,
    ←ZMod.natCast_mod p 4,inert,show orderOf ((3:ℕ):ZMod 4)=2 from orderOf_eq_prime (by decide) (by decide),
    rationalFactor,if_neg good,standard_inert p good inert]
  exact inert_reindex p

#print axioms inert_reindex
#print axioms split_factor
#print axioms inert_factor
end BSDGaussianEuler

namespace BSDGaussianEuler
open BSDGaussianOdd BSDGaussianPlace BSDCMReduction WeierstrassCurve NumberField IsDedekindDomain IsLocalRing

private theorem rational_degree (P : HeightOneSpectrum (𝓞 ℚ)) (p:ℕ) [hp : Fact p.Prime]
    [P.asIdeal.LiesOver (Ideal.span {(p:ℤ)})] : P.asIdeal.inertiaDeg ℤ=1 := by
  have h := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m:=1)
    (hK:=IsCyclotomicExtension.singleton_one_of_algebraMap_bijective (fun x => ⟨x,by simp⟩)) p ℚ P.asIdeal hp.out.not_dvd_one
  rw [h,Subsingleton.elim (p:ZMod 1) 1,orderOf_one]

private theorem rational_e_one (P : HeightOneSpectrum (𝓞 ℚ)) (p:ℕ) [hp : Fact p.Prime]
    [P.asIdeal.LiesOver (Ideal.span {(p:ℤ)})] : P.asIdeal.ramificationIdx ℤ=1 :=
  IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (m:=1)
    (hK:=IsCyclotomicExtension.singleton_one_of_algebraMap_bijective (fun x => ⟨x,by simp⟩)) p ℚ P.asIdeal hp.out.not_dvd_one

private theorem rational_bad (P : HeightOneSpectrum (𝓞 ℚ)) (p n:ℕ) [hp:Fact p.Prime]
    [P.asIdeal.LiesOver (Ideal.span {(p:ℤ)})] (ten : p*n=10) (unit : ¬p∣n) :
    ((five ℚ).baseChange (P.adicCompletion ℚ)).localPolynomial (P.adicCompletionIntegers ℚ)=1 := by
  change ((five ℚ).map _).localPolynomial _=1
  rw [map_five]
  apply polynomial_five_uniformizer
  have h := completion_val_nat P 10
  norm_cast at h
  rw [h,show (10:𝓞 ℚ)=(p:𝓞 ℚ)*(n:𝓞 ℚ) by exact_mod_cast ten.symm,map_mul,valuation_rational_prime P p,
    rational_e_one P p,unit_at_coprime P p n unit,mul_one]
  rfl

/-- The reference factor is the factor of the actual completion of ℚ above p. -/
theorem rational_factor (P : HeightOneSpectrum (𝓞 ℚ)) (p:ℕ) [hp : Fact p.Prime]
    [P.asIdeal.LiesOver (Ideal.span {(p:ℤ)})] :
    ((five ℚ).baseChange (P.adicCompletion ℚ)).localEulerFactor (P.adicCompletionIntegers ℚ)=rationalFactor p := by
  by_cases bad : p ∣ 10
  · rw [rationalFactor,if_pos bad]
    apply eulerFactor_one
    have h : p ∣ 2*5 := bad
    rcases (hp.out.dvd_mul.mp h) with h|h
    · have pp := (Nat.dvd_prime Nat.prime_two).mp h
      rcases pp with pp|pp
      · exact (hp.out.ne_one pp).elim
      · subst p; exact rational_bad P 2 5 rfl (by decide)
    · have pp := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h
      rcases pp with pp|pp
      · exact (hp.out.ne_one pp).elim
      · subst p; exact rational_bad P 5 2 rfl (by decide)
  · rw [localEulerFactor,localPowerSeries,factor_degree_one P p bad (rational_degree P p),
      completed_card P p,rational_degree P p,pow_one,rationalFactor,if_neg bad]

#print axioms rational_factor
end BSDGaussianEuler

namespace BSDGaussianEuler
open NumberField WeierstrassCurve IsDedekindDomain BSDCMReduction BSDGaussianPlace

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    (P : HeightOneSpectrum (𝓞 K)) (p:ℕ) [hp : Fact p.Prime] [P.asIdeal.LiesOver (Ideal.span {(p:ℤ)})]

theorem count_unramified (odd : ¬ p ∣ 4) :
    ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)).ncard * orderOf (p:ZMod 4)=2 := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {4} ℚ K
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p:ℤ)}) (𝓞 K) Gal(K/ℚ)
  have fin : Module.finrank ℚ K = 2 :=
    (IsCyclotomicExtension.Rat.finrank 4 K).trans (by decide)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd (m:=4) p K odd,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd (m:=4) p K odd,one_mul,
    IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K,fin] at h
  exact h

/-- Every place above p contributes the same factor. Taking its power by the number
of such places gives the square of the rational factor, including both bad primes. -/
theorem fiber_factor :
    (((five K).baseChange (P.adicCompletion K)).localEulerFactor (P.adicCompletionIntegers K)) ^
      ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)).ncard = (rationalFactor p)^2 := by
  by_cases bad : p ∣ 10
  · rw [rationalFactor,if_pos bad,one_pow]
    have h : p ∣ 2*5 := bad
    rcases hp.out.dvd_mul.mp h with d|d
    · rcases (Nat.dvd_prime Nat.prime_two).mp d with d|d
      · exact (hp.out.ne_one d).elim
      · subst p; rw [dyadic_euler_factor,one_pow]
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp d with d|d
      · exact (hp.out.ne_one d).elim
      · subst p; rw [euler_factor_above_five,one_pow]
  have nd : ¬ p ∣ 4 := by
    intro h
    have d : p ∣ 2*2 := h
    rcases hp.out.dvd_mul.mp d with d|d <;> exact bad (dvd_trans d (by decide))
  have cnt := count_unramified (K:=K) p nd
  have odd : ¬2∣p := by
    intro h
    rcases (Nat.dvd_prime hp.out).mp h with h|h
    · omega
    · apply bad
      rw [←h]; decide
  have cases : p%4=1 ∨ p%4=3 := by omega
  rcases cases with split|inert
  · rw [←ZMod.natCast_mod p 4,split,Nat.cast_one,orderOf_one,mul_one] at cnt
    rw [cnt,split_factor P p bad split]
  · rw [←ZMod.natCast_mod p 4,inert,show orderOf ((3:ℕ):ZMod 4)=2 from
      orderOf_eq_prime (by decide) (by decide)] at cnt
    have one : ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)).ncard=1 := by omega
    rw [one,pow_one,inert_factor P p bad inert]

theorem fiber_compare (Q : HeightOneSpectrum (𝓞 ℚ)) [Q.asIdeal.LiesOver (Ideal.span {(p:ℤ)})] :
    (((five K).baseChange (P.adicCompletion K)).localEulerFactor (P.adicCompletionIntegers K)) ^
      ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)).ncard =
      (((five ℚ).baseChange (Q.adicCompletion ℚ)).localEulerFactor (Q.adicCompletionIntegers ℚ))^2 := by
  rw [fiber_factor P p,rational_factor Q p]

#print axioms fiber_compare
end BSDGaussianEuler
