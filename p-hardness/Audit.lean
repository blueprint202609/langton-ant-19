import Size
import Blind
import TextHighway
import RegisterMachine
open AntCircuit Langton Switch12 LogSpaceModel Turing
-- P-completeness
#print axioms cvp_pcomplete
#print axioms cvp_hard
#print axioms cvp_polytime
#print axioms highway_hard
#print axioms periodic_hard
#print axioms tableau_value
#print axioms circuitWord_logspace
#print axioms compileWord_logspace
#print axioms cvp_circuitWord
#print axioms cvp_reduces_to_highway
#print axioms highway_iff_value
#print axioms cut_cell
#print axioms blind_not_hard
#print axioms BlindLogSpace.snoc
#print axioms even_polytime
#print axioms Run.det
#print axioms Run.bounded
-- what the statements say
#print PComplete
#print PHard
#print PolyTime
#print TM
#print Dir
#print Dir.move
#print Config
#print TM.step
#print TM.run
#print TM.init
#print TM.Halted
#print Reduces
#print LogSpace
#print Prog
#print Run
#print put
#print Prog.Blind
#print CVP
#print circuitOf
#print gateOf
#print inputOf
#print HighwayProblem
#print PeriodicProblem
#print boardOf
#check @cvp_pcomplete
#check @highway_hard
#check @periodic_hard
#check @blind_not_hard

-- Review additions (issue #2)
#print axioms Check18.text_highway_hard
#print axioms Check18.hard_between
#print axioms Check18.text_iff_value
#print axioms Check18.run_iff
#print axioms Check18.finite_control
#print axioms Check18.logSpace_iff
#print axioms Check18.not_hard_true
#print axioms Check18.not_hard_false
