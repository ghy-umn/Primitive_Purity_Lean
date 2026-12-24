import PrimitivePurity

/-!
Prints the axioms that each main theorem depends on. Run from the repository root:

    lake env lean scripts/Axioms.lean

Expected output for each line: `[propext, Classical.choice, Quot.sound]`, the three standard axioms on which
Mathlib's mathematics rests (propositional extensionality, the axiom of choice, quotient soundness).
-/

#print axioms PrimitivePurity.primitivePurity
#print axioms PrimitivePurity.primitivePurity_frobenius
#print axioms PrimitivePurity.primitivePurity_infinite
#print axioms PrimitivePurity.Examples.breuilKisin_φ_finite
