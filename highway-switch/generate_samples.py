#!/usr/bin/env python3
"""Generate explicit local route certificates; Lean independently checks them."""
import contextlib, io
from pathlib import Path
with contextlib.redirect_stdout(io.StringIO()):
    import verify_bridge as v
def points(ps):
    return '['+','.join(f'({x},{y})' for x,y in sorted(ps))+']'
def word(w):
    return '['+','.join('true' if b=='L' else 'false' for b in w)+']'
out = ['import RouteCertificate','namespace ConvergenceBridge','open Langton',
       'set_option maxRecDepth 100000','set_option maxHeartbeats 0','']
for a,h in [(-6,4),(-5,5)]:
    A,marks,em,rm,lm,entry,upper,lower=v.router(43,a,-17,7)
    for bit in [0,1]:
        name=f'route{h}'+('L' if bit else 'R')
        ps=marks|({(a,0),(a+1,0)} if bit else set())
        s=v.State(ps,(-17,7,-1,0))
        w=s.run(len(em)+A['steps'][bit]+len(lm if bit else rm))
        b='false' if bit else 'true'
        out += [
            f'def {name}Cells : List (Int × Int) := {points(ps)}',
            f'def {name}Board : State := {{black := fun a c => {name}Cells.contains (a,c), x := -17,y := 7,dx := -1,dy := 0}}',
            f'def {name}Word : List Bool := {word(w)}',
            f'theorem {name}_follow : foll {name}Word {name}Board :=',
            '  followB_sound _ _ (by decide +kernel)',
            f'theorem {name}_foot : ReadsIn (fun a c => ¬ Far (radius 3) a c) {name}Word {name}Board := by',
            f'  have h : (evS {name}Word {name}Board).all (fun e => decide (¬ Far (radius 3) e.1 e.2.1)) = true := by decide +kernel',
            '  intro e hm; exact of_decide_eq_true (List.all_eq_true.1 h e hm)',
            f'theorem {name}_pose : finS {name}Word {name}Board = '+ ('(41,-44,0,-1)' if bit else '(43,44,0,1)')+' := by decide +kernel',
            f'theorem {name}_result : (Highway (attachLocal 3 {name}Board) ↔ {b} = true) ∧',
            f'    (EventuallyPeriodic (attachLocal 3 {name}Board) ↔ {b} = true) :=',
            f'  attachLocal_replay _ 0 {b} _ {name}_follow {name}_foot {name}_pose',
            '']
out += ['end ConvergenceBridge']
(Path(__file__).resolve().parent/'RouteSamples.lean').write_text('\n'.join(out)+'\n')
