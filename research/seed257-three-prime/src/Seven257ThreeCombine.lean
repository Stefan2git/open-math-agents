import Seven257ThreeStatement
import Seven257ThreeSplitLemmas
open Finset
namespace ThreePrimeStatement
theorem combine : left → right → three := by
  intro left right V bounded hp hc lo hi
  rcases Seed257Split.exactly_one hp hc lo hi with ⟨has,absent⟩ | ⟨has,absent⟩
  · let S : Finset ℕ := {17}
    have sub : S ⊆ V := by simpa [S] using has
    obtain ⟨cap,lower,upper⟩ := Seed257Split.peel (S:=S) (U:=V) (D:=1105)
      (T:=(283985/262144:ℚ)) sub (by decide +kernel) (by decide +kernel) hc lo hi
    apply left (V \ S) (fun q h => bounded (mem_sdiff.mp h).1) ?_ cap lower upper
    intro q h
    obtain ⟨inside,outside⟩ := mem_sdiff.mp h
    obtain ⟨prime,large,allow⟩ := hp q inside
    refine ⟨prime,large,?_⟩
    have other : q ≠ 19 := fun e => absent (e ▸ inside)
    simp only [S,mem_insert,mem_singleton] at allow outside ⊢
    tauto
  · let S : Finset ℕ := {19}
    have sub : S ⊆ V := by simpa [S] using has
    obtain ⟨cap,lower,upper⟩ := Seed257Split.peel (S:=S) (U:=V) (D:=2223)
      (T:=(571311/524288:ℚ)) sub (by decide +kernel) (by decide +kernel) hc lo hi
    apply right (V \ S) (fun q h => bounded (mem_sdiff.mp h).1) ?_ cap lower upper
    intro q h
    obtain ⟨inside,outside⟩ := mem_sdiff.mp h
    obtain ⟨prime,large,allow⟩ := hp q inside
    refine ⟨prime,large,?_⟩
    have other : q ≠ 17 := fun e => absent (e ▸ inside)
    simp only [S,mem_insert,mem_singleton] at allow outside ⊢
    tauto

end ThreePrimeStatement
#print axioms ThreePrimeStatement.combine
