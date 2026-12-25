import LangtonAnt.Design.World
/-! Every part of the table can be repeated for ever between infinitely long walls: the finite checks -/
set_option maxRecDepth 1000000
namespace Langton.Design
theorem c_X_false : d_X.chk false = true := by decide +kernel
theorem e_X_false : d_X.chk2 false = true := by decide +kernel
theorem c_X_true : d_X.chk true = true := by decide +kernel
theorem e_X_true : d_X.chk2 true = true := by decide +kernel
theorem c_J_false : d_J.chk false = true := by decide +kernel
theorem e_J_false : d_J.chk2 false = true := by decide +kernel
theorem c_J_true : d_J.chk true = true := by decide +kernel
theorem e_J_true : d_J.chk2 true = true := by decide +kernel
theorem c_N_false : d_N.chk false = true := by decide +kernel
theorem e_N_false : d_N.chk2 false = true := by decide +kernel
theorem c_N_true : d_N.chk true = true := by decide +kernel
theorem e_N_true : d_N.chk2 true = true := by decide +kernel
theorem c_P_false : d_P.chk false = true := by decide +kernel
theorem e_P_false : d_P.chk2 false = true := by decide +kernel
theorem c_P_true : d_P.chk true = true := by decide +kernel
theorem e_P_true : d_P.chk2 true = true := by decide +kernel
theorem c_Q_false : d_Q.chk false = true := by decide +kernel
theorem e_Q_false : d_Q.chk2 false = true := by decide +kernel
theorem c_Q_true : d_Q.chk true = true := by decide +kernel
theorem e_Q_true : d_Q.chk2 true = true := by decide +kernel
end Langton.Design
