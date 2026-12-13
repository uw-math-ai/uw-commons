module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Prod

/-! # Indexing the two bounds per coordinate -/

public section

namespace UWCommons.KleeMinty.DeformedCube

variable {n : ℕ}

/-- Index the lower bounds first, then the upper bounds. -/
@[expose] def facetIndex (n : ℕ) : (Fin n × Bool) ≃ Fin (n + n) :=
  (Equiv.prodComm (Fin n) Bool).trans ((Equiv.boolProdEquivSum (Fin n)).trans finSumFinEquiv)

@[simp] theorem facetIndex_false (i : Fin n) : facetIndex n (i, false) = Fin.castAdd n i := rfl

@[simp] theorem facetIndex_true (i : Fin n) : facetIndex n (i, true) = Fin.natAdd n i := rfl

end UWCommons.KleeMinty.DeformedCube

namespace UWCommons.KleeMinty.Chvatal

variable {n : ℕ}

open DeformedCube

/-- Label each bound's slack by the endpoint where it is basic. The slack
of the lower bound is basic at the upper endpoint, and conversely. -/
@[expose] def endpointBasicVariableEquiv (n : ℕ) : (Fin n × Bool) ≃ Fin (n + n) :=
  ((Equiv.refl (Fin n)).prodCongr Equiv.boolNot).trans (facetIndex n)

/-- The variable that is positive at the chosen endpoint of coordinate `i`. -/
@[expose] def endpointBasicVariable (i : Fin n) (b : Bool) : Fin (n + n) :=
  endpointBasicVariableEquiv n (i, b)

@[simp] theorem endpointBasicVariable_false (i : Fin n) :
    endpointBasicVariable i false = Fin.natAdd n i := by
  change facetIndex n (i, true) = _
  exact facetIndex_true i

@[simp] theorem endpointBasicVariable_true (i : Fin n) :
    endpointBasicVariable i true = Fin.castAdd n i := by
  change facetIndex n (i, false) = _
  exact facetIndex_false i

theorem facetIndex_eq_endpointBasicVariable (i : Fin n) (b : Bool) :
    facetIndex n (i, b) = endpointBasicVariable i (!b) := by
  change facetIndex n (i, b) = facetIndex n (i, !(!b))
  rw [Bool.not_not]

/-- The normalized coordinate corresponding to an original variable or its slack. -/
@[expose] def variablePair (u : Fin (n + n)) : Fin n :=
  ((endpointBasicVariableEquiv n).symm u).1

@[simp] theorem variablePair_endpointBasicVariable (i : Fin n) (c : Bool) :
    variablePair (endpointBasicVariable i c) = i :=
  congrArg Prod.fst ((endpointBasicVariableEquiv n).symm_apply_apply (i, c))

@[simp] theorem variablePair_castAdd (i : Fin n) : variablePair (Fin.castAdd n i) = i := by
  rw [← endpointBasicVariable_true i, variablePair_endpointBasicVariable]

@[simp] theorem variablePair_natAdd (i : Fin n) : variablePair (Fin.natAdd n i) = i := by
  rw [← endpointBasicVariable_false i, variablePair_endpointBasicVariable]

end UWCommons.KleeMinty.Chvatal
