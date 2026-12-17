import Lean

namespace ReaderPaper

theorem double_even (n : Nat) : 2 ∣ n + n :=
  ⟨n, (Nat.two_mul n).symm⟩

theorem equal_summands_even (n m : Nat) (h : n = m) : 2 ∣ n + m :=
  Eq.mp (congrArg (fun x : Nat => 2 ∣ n + x) h) (double_even n)

theorem logic_reduction (p q : Prop) : p → q → True :=
  Eq.mpr (Eq.trans (congrArg (fun r : Prop => p → r) (implies_true q)) (implies_true p))
    True.intro

end ReaderPaper
