import LangtonAnt.Thm1.Data
/-! Kernel runs for theorem 1, part 3 -/
set_option maxRecDepth 1000000
namespace Langton.Thm1

theorem c3_0 : allK (markK W) t3_0 false false N0 p0 = true := by decide +kernel
theorem c3_1 : allK (markK W) t3_1 false false N0 p0 = true := by decide +kernel
theorem c3_2 : allK (markK W) t3_2 false false N0 p0 = true := by decide +kernel
theorem c3_3 : allK (markK W) t3_3 false false N0 p0 = true := by decide +kernel

end Langton.Thm1
