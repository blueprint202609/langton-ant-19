import LangtonAnt.Design.World
/-! Every part of the table can be repeated for ever between infinitely long walls: the finite checks -/
set_option maxRecDepth 1000000
namespace Langton.Design
theorem c_alpha_false : d_alpha.chk false = true := by decide +kernel
theorem e_alpha_false : d_alpha.chk2 false = true := by decide +kernel
theorem c_alpha_true : d_alpha.chk true = true := by decide +kernel
theorem e_alpha_true : d_alpha.chk2 true = true := by decide +kernel
theorem c_beta_false : d_beta.chk false = true := by decide +kernel
theorem e_beta_false : d_beta.chk2 false = true := by decide +kernel
theorem c_beta_true : d_beta.chk true = true := by decide +kernel
theorem e_beta_true : d_beta.chk2 true = true := by decide +kernel
theorem c_gamma_false : d_gamma.chk false = true := by decide +kernel
theorem e_gamma_false : d_gamma.chk2 false = true := by decide +kernel
theorem c_gamma_true : d_gamma.chk true = true := by decide +kernel
theorem e_gamma_true : d_gamma.chk2 true = true := by decide +kernel
theorem c_delta_false : d_delta.chk false = true := by decide +kernel
theorem e_delta_false : d_delta.chk2 false = true := by decide +kernel
theorem c_delta_true : d_delta.chk true = true := by decide +kernel
theorem e_delta_true : d_delta.chk2 true = true := by decide +kernel
end Langton.Design
