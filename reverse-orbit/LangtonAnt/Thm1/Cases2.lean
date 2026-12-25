import LangtonAnt.Thm1.Data
/-! Kernel runs for theorem 1, part 2 -/
set_option maxRecDepth 1000000
namespace Langton.Thm1

theorem c2_0 : allK (markK W) t2_0 false false N0 p0 = true := by decide +kernel
theorem c2_1 : allK (markK W) t2_1 false false N0 p0 = true := by decide +kernel
theorem c2_2 : allK (markK W) t2_2 false false N0 p0 = true := by decide +kernel
theorem c2_3 : allK (markK W) t2_3 false false N0 p0 = true := by decide +kernel

end Langton.Thm1
