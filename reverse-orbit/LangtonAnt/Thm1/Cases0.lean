import LangtonAnt.Thm1.Data
/-! Kernel runs for theorem 1, part 0 -/
set_option maxRecDepth 1000000
namespace Langton.Thm1

theorem seeds_ok : allK (seedK W) seedT false false N0 p0 = true := by decide +kernel
theorem c0_0 : allK (markK W) t0_0 false false N0 p0 = true := by decide +kernel
theorem c0_1 : allK (markK W) t0_1 false false N0 p0 = true := by decide +kernel
theorem c0_2 : allK (markK W) t0_2 false false N0 p0 = true := by decide +kernel
theorem c0_3 : allK (markK W) t0_3 false false N0 p0 = true := by decide +kernel

end Langton.Thm1
