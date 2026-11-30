import Seven257ThreeStatement
import Seven257Only17Combined
import Seven257Complete19
namespace ThreePrimeStatement
theorem branch17 : left := by
  intro R _ hp hc lo hi
  exact Seed257Only17.residual Seed257Only17.excluded (fun q h => ⟨(hp q h).1,(hp q h).2.1⟩) (fun q h => (hp q h).2.2) hc lo hi
theorem branch19 : right := Seed257Post31Split.complete
end ThreePrimeStatement
#print axioms ThreePrimeStatement.branch19
