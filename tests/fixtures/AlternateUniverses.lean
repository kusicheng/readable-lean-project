namespace AlternateUniverses

theorem original.{u} (A : Sort u) (x : A) : x = x := rfl
theorem renamed.{v} (A : Sort v) (x : A) : x = x := rfl

theorem pair.{u,v} (A : Sort u) (B : Sort v) (x : A) (y : B) : x = x ∧ y = y := ⟨rfl, rfl⟩
theorem reversed.{b,a} (A : Sort a) (B : Sort b) (x : A) (y : B) : x = x ∧ y = y := ⟨rfl, rfl⟩
theorem shared.{a} (A B : Sort a) (x : A) (y : B) : x = x ∧ y = y := ⟨rfl, rfl⟩

end AlternateUniverses
