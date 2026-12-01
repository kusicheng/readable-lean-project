import Lean

namespace EqualityTransport

structure Inventory where
  count : Nat
  label : String

theorem count_of_equal (left right : Inventory) (same : left = right) :
    left.count = right.count :=
  Eq.casesOn (motive := fun item _ => left.count = item.count) same (Eq.refl _)

theorem map_of_equal {α β : Type} (transform : α → β) (left right : α) (same : left = right) :
    transform left = transform right :=
  Eq.ndrec (motive := fun item => transform left = transform item) (Eq.refl _) same

theorem map_of_other_reasons {α β : Type} (transform : α → β) (left right middle : α)
    (fromLeft : left = middle) (fromRight : right = middle) :
    transform left = transform right :=
  Eq.ndrec (motive := fun item => transform left = transform item) (Eq.refl _)
    (fromLeft.trans fromRight.symm)

end EqualityTransport
