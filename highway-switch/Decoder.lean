import BridgeCore

namespace ConvergenceBridge
open Langton

abbrev inRect (h : Int) (x y : Int) : Prop := 0 ≤ x ∧ x < h ∧ 0 ≤ y ∧ y < h

def decoderCells (size : Nat) (b : Bool) : List (Int × Int) :=
  (if size = 4 then [(0,1),(3,2)] else
    [(3,0),(4,0),(2,1),(0,2),(1,2),(2,2),(3,2),(1,3),(2,3),(0,4)]) ++
  if b then [(1,(size:Int)-1),(2,(size:Int)-1)] else []

def decoderState (size : Nat) (b : Bool) : State :=
  {black := fun x y => (decoderCells size b).contains (x,y), x:=0,y:=2,dx:=1,dy:=0}

theorem rect_reads (h : Int) (w : List Bool) (s : State)
    (hc : (evS w s).all (fun e => decide (inRect h e.1 e.2.1)) = true) :
    ReadsIn (inRect h) w s := by
  intro e he
  exact of_decide_eq_true (List.all_eq_true.1 hc e he)

theorem decoder_transfer (size : Nat) (b : Bool) (w : List Bool) (t : State)
    (hf : foll w (decoderState size b))
    (he : ReadsIn (inRect size) w (decoderState size b))
    (hs : SameOn (inRect size) (decoderState size b) t)
    (hp : pose (run w.length (decoderState size b)) = p) :
    foll w t ∧ pose (run w.length t) = p := by
  have hh := foll_same (inRect size) w _ _ hf hs he
  refine ⟨hh.1,?_⟩
  rcases hh.2 with ⟨hx,hy,hdx,hdy,_⟩
  simpa [pose,hx,hy,hdx,hdy] using hp

def decoder4R : List Bool := [false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true]
theorem decoder4R_follow : foll decoder4R (decoderState 4 false) :=
  followB_sound _ _ (by decide +kernel)
theorem decoder4R_reads : ReadsIn (inRect 4) decoder4R (decoderState 4 false) :=
  rect_reads _ _ _ (by decide +kernel)
theorem decoder4R_pose : pose (run decoder4R.length (decoderState 4 false)) = (4,2,1,0) := by decide +kernel
theorem decoder4R_any (t : State) (hs : SameOn (inRect 4) (decoderState 4 false) t) :
    foll decoder4R t ∧ pose (run decoder4R.length t) = (4,2,1,0) :=
  decoder_transfer 4 false decoder4R t decoder4R_follow decoder4R_reads hs decoder4R_pose

def decoder4L : List Bool := [false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true]
theorem decoder4L_follow : foll decoder4L (decoderState 4 true) :=
  followB_sound _ _ (by decide +kernel)
theorem decoder4L_reads : ReadsIn (inRect 4) decoder4L (decoderState 4 true) :=
  rect_reads _ _ _ (by decide +kernel)
theorem decoder4L_pose : pose (run decoder4L.length (decoderState 4 true)) = (4,0,1,0) := by decide +kernel
theorem decoder4L_any (t : State) (hs : SameOn (inRect 4) (decoderState 4 true) t) :
    foll decoder4L t ∧ pose (run decoder4L.length t) = (4,0,1,0) :=
  decoder_transfer 4 true decoder4L t decoder4L_follow decoder4L_reads hs decoder4L_pose

def decoder5R : List Bool := [true,false,true,false,false,true,false,true,false,false,false,false,true,false]
theorem decoder5R_follow : foll decoder5R (decoderState 5 false) :=
  followB_sound _ _ (by decide +kernel)
theorem decoder5R_reads : ReadsIn (inRect 5) decoder5R (decoderState 5 false) :=
  rect_reads _ _ _ (by decide +kernel)
theorem decoder5R_pose : pose (run decoder5R.length (decoderState 5 false)) = (5,3,1,0) := by decide +kernel
theorem decoder5R_any (t : State) (hs : SameOn (inRect 5) (decoderState 5 false) t) :
    foll decoder5R t ∧ pose (run decoder5R.length t) = (5,3,1,0) :=
  decoder_transfer 5 false decoder5R t decoder5R_follow decoder5R_reads hs decoder5R_pose

def decoder5L : List Bool := [true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,true,false,true,false,true,true,false]
theorem decoder5L_follow : foll decoder5L (decoderState 5 true) :=
  followB_sound _ _ (by decide +kernel)
theorem decoder5L_reads : ReadsIn (inRect 5) decoder5L (decoderState 5 true) :=
  rect_reads _ _ _ (by decide +kernel)
theorem decoder5L_pose : pose (run decoder5L.length (decoderState 5 true)) = (5,1,1,0) := by decide +kernel
theorem decoder5L_any (t : State) (hs : SameOn (inRect 5) (decoderState 5 true) t) :
    foll decoder5L t ∧ pose (run decoder5L.length t) = (5,1,1,0) :=
  decoder_transfer 5 true decoder5L t decoder5L_follow decoder5L_reads hs decoder5L_pose

end ConvergenceBridge
