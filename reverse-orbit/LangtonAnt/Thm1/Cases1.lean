import LangtonAnt.Thm1.Data
/-! Kernel runs for theorem 1, part 1 -/
set_option maxRecDepth 1000000
namespace Langton.Thm1

theorem c1_0 : allK (markK W) t1_0 false false N0 p0 = true := by decide +kernel
theorem c1_1 : allK (markK W) t1_1 false false N0 p0 = true := by decide +kernel
theorem c1_2 : allK (markK W) t1_2 false false N0 p0 = true := by decide +kernel
theorem c1_3 : allK (markK W) t1_3 false false N0 p0 = true := by decide +kernel

end Langton.Thm1
