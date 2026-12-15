import ZagierRadial

/-! # The real Zagier trilogarithm -/
namespace ZagierThree

noncomputable def D (x : ℝ) := ZagierIntegral.globalPeriod 3 (x:ℂ)

end ZagierThree
#print axioms ZagierThree.D
