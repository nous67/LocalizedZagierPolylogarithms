import GoncharovBoxAlgebra

/-!
# Increments and defects of the weight-two function on field arguments
-/
namespace GoncharovArch

variable (F : Type) [Field F] {V : Type} [AddCommGroup V] (f : F → V)

def inc (v t a : F) : V :=
  f (1+v*(a+t+v*a*t)) - f (1+v*a)

def defect (v x : F) : V :=
  f (1+v*x) + f ((1+v)/(1+v*x)) - f (1+v)

end GoncharovArch
