import Mathlib

/-! # Real inequalities for five simultaneous applications of the five-term relation -/

namespace GoncharovDilogr.Box

def GoodR (p d P Q : ℝ) : Prop :=
  0 < P ∧ 0 < Q ∧ 0 < 1+d*P ∧ 0 < 1+d*Q ∧ 0 < P+Q+d*P*Q ∧
    Q/(P+Q+d*P*Q) ∈ Set.Ioo p (1-p) ∧
    (1+d*P)*(Q/(P+Q+d*P*Q)) ∈ Set.Ioo p (1-p)

def Nice (p x y : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
    (let d := y-x
     let A := 1/x
     let B := 1/(1-y)
     let C := (A+B)/2
     let T := (2*A+B)/3
     let S := (A+B-T+d*A*B)/(1+d*T)
     let D := (A+C-T+d*A*C)/(1+d*T)
     GoodR p d A C ∧ GoodR p d T D ∧ GoodR p d B D ∧ GoodR p d S C ∧ GoodR p d T S)

end GoncharovDilogr.Box
