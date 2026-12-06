namespace DefinitionNames

def x : Nat := 1
def scale (n : Nat) : Nat := n + 3

theorem collision (x : Nat) : x + DefinitionNames.x = x + 1 := rfl
theorem aliasCollision (s n : Nat) : s + scale n = s + (n + 3) := rfl

end DefinitionNames

def y : Nat := 2

theorem rootCollision (y : Nat) : y + _root_.y = y + 2 := rfl
