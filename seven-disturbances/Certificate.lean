import DirectCore
namespace LangtonAnt
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem directCheck_ok : directCheck = true := by decide +kernel
#print axioms directCheck_ok
end LangtonAnt
