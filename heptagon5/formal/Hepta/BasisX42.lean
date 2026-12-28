module
public import Hepta.TestX42

@[expose] public section
namespace Hepta.X42
theorem combine {p : Nat → Bool} (a : p 0 = true) (b : p 1 = true)
    (c : p 2 = true) (d : p 3 = true) (e : p 4 = true) (f : p 5 = true)
    (g : p 6 = true) : all p = true := by rw [all,a,b,c,d,e,f,g]; rfl

def block (a b : Nat) := all fun c => all (batch a b c)
end Hepta.X42
