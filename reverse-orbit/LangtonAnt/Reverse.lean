import LangtonAnt.Engine
/-!
# The reverse orbit with labels

Running backwards is the same as running forwards with the ant turned round (`rev_eq_flip`).
`Lab n lab` says that `lab` lists the black squares of the board after `n` inverse steps, each with the
number of the inverse step that painted it (0 for the squares of the seed).
-/
set_option maxRecDepth 100000
namespace Langton

/-- step back one square and turn round -/
def flip (s : State) : State := { black := s.black, x := s.x - s.dx, y := s.y - s.dy, dx := -s.dx, dy := -s.dy }

theorem flip_flip (s : State) : flip (flip s) = s := by
  apply State.ext'
  · intro a c; rfl
  all_goals simp only [flip]; omega

theorem back_eq_flip (s : State) : back s = flip (step (flip s)) := by
  apply State.ext'
  · intro a c; rfl
  all_goals
    show _ = _
    simp only [back, flip, step]
    by_cases h : s.black (s.x - s.dx) (s.y - s.dy) = true
    · simp only [h, Bool.not_true, if_true]; simp <;> omega
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.not_false, if_true]; simp <;> omega

theorem rev_eq_flip (n : Nat) (s : State) : rev n s = flip (run n (flip s)) := by
  induction n with
  | zero => exact (flip_flip s).symm
  | succ n ih => rw [rev, ih, back_eq_flip, flip_flip, run_succ]

/-- the square painted by the inverse step `n + 1` -/
theorem rev_pos (n : Nat) (s : State) :
    (rev (n + 1) s).x = (run n (flip s)).x ∧ (rev (n + 1) s).y = (run n (flip s)).y := by
  rw [rev_eq_flip, run_succ]
  constructor <;> simp only [flip, step] <;> omega

theorem rev_black (n : Nat) (s : State) (a c : Int) : (rev n s).black a c = (run n (flip s)).black a c := by
  rw [rev_eq_flip]; rfl

/-! ### Packed form of `flip` -/

def dl (W : Nat) (d1 d0 : Bool) (p : Nat) : Nat :=
  bif d0 then (bif d1 then Nat.sub p 1 else Nat.add p 1) else (bif d1 then Nat.sub p W else Nat.add p W)

/-- turn round and make one step without looking at the colours -/
def flipK (W : Nat) (k : K) : K := fun d1 d0 N p => k (!d1) d0 N (dl W (!d1) d0 p)

theorem Rel.flip {W o r m d1 d0 N p s} (h : Rel W o r (m + 1) d1 d0 N p s) :
    Rel W o r m (!d1) d0 N (dl W (!d1) d0 p) (flip s) := by
  obtain ⟨h1, h2, h3, hp⟩ := h.pos
  obtain ⟨b, p', dx, dy, l, u, d⟩ := h
  have hW : 0 < W := by omega
  have hrow : W ≤ W * (s.y + r).toNat := Nat.le_mul_of_pos_right _ (by omega)
  have hs : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
  have ha : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
  have e1 : (W : Int) * (s.y - 1 + r) = W * (s.y + r) - W := by
    rw [show s.y - 1 + r = (s.y + r) - 1 by omega, Int.mul_sub, Int.mul_one]
  have e2 : (W : Int) * (s.y + 1 + r) = W * (s.y + r) + W := by
    rw [show s.y + 1 + r = (s.y + r) + 1 by omega, Int.mul_add, Int.mul_one]
  refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases d1 <;> cases d0 <;>
    simp only [Langton.flip, dx, dy, hx, hy, dl, hs, ha, Bool.not_true, Bool.not_false, cond_true, cond_false,
      Int.sub_zero, Int.sub_neg, e1, e2] <;> omega

/-! ### Labels -/

def dec (W : Nat) (o r : Int) (q : Nat) : Int × Int := (((q % W : Nat) : Int) - o, ((q / W : Nat) : Int) - r)

theorem dec_inj {W o r q q'} (h : dec W o r q = dec W o r q') : q = q' := by
  simp only [dec, Prod.mk.injEq] at h
  rw [← Nat.div_add_mod q W, ← Nat.div_add_mod q' W]
  have h1 : q % W = q' % W := by omega
  have h2 : q / W = q' / W := by omega
  rw [h1, h2]

theorem Rel.decode {W o r m d1 d0 N p s} (h : Rel W o r m d1 d0 N p s) : dec W o r p = (s.x, s.y) := by
  obtain ⟨h1, h2, h3, hp⟩ := h.pos
  have hW : 0 < W := by omega
  have e1 : p / W = (s.y + r).toNat := by
    rw [hp, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega)]; omega
  have e2 : p % W = (s.x + o).toNat := by
    rw [hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp only [Langton.dec, e1, e2, Prod.mk.injEq]; omega

/-- squares with labels of the board after `n` steps from `t0` -/
structure Lab (W : Nat) (o r : Int) (t0 : State) (n : Nat) (lab : List (Nat × Nat)) : Prop where
  mem : ∀ a c, (run n t0).black a c = true ↔ ∃ e ∈ lab, dec W o r e.1 = (a, c)
  nodup : (lab.map Prod.fst).Nodup
  le : ∀ e ∈ lab, e.2 ≤ n
  avoid : ∀ e ∈ lab, ∀ t, e.2 ≤ t → t < n → dec W o r e.1 ≠ ((run t t0).x, (run t t0).y)
  paint : ∀ e ∈ lab, ∀ l, e.2 = l + 1 → dec W o r e.1 = ((run l t0).x, (run l t0).y)
  seed : ∀ e ∈ lab, e.2 = 0 → t0.black (dec W o r e.1).1 (dec W o r e.1).2 = true

theorem Lab.hasBlack {W o r t0 n lab} (h : Lab W o r t0 n lab) : HasBlack lab.length (run n t0) := by
  refine ⟨lab.map fun e => dec W o r e.1, ?_, by simp, fun a c => ?_⟩
  · have := h.nodup
    rw [List.Nodup, List.pairwise_map] at this ⊢
    exact this.imp fun hne he => hne (dec_inj he)
  · rw [h.mem, List.mem_map]

theorem Lab.remove {W o r t0 n lab lab' q l'} (h : Lab W o r t0 n lab)
    (hq : dec W o r q = ((run n t0).x, (run n t0).y))
    (hp : lab.Perm ((q, l') :: lab')) : Lab W o r t0 (n + 1) lab' := by
  have hsub : ∀ e ∈ lab', e ∈ lab := fun e he => hp.mem_iff.2 (List.mem_cons_of_mem _ he)
  have hnd := (hp.map Prod.fst).nodup_iff.1 h.nodup
  rw [List.map_cons, List.nodup_cons] at hnd
  have hne : ∀ e ∈ lab', e.1 ≠ q := fun e he h' => by
    have h1 := List.mem_map_of_mem (f := Prod.fst) he
    rw [h'] at h1; exact hnd.1 h1
  refine ⟨fun a c => ?_, hnd.2, fun e he => Nat.le_succ_of_le (h.le e (hsub e he)), fun e he t h1 h2 => ?_,
    fun e he => h.paint e (hsub e he), fun e he => h.seed e (hsub e he)⟩
  · rw [run_succ, step_black]
    by_cases hz : a = (run n t0).x ∧ c = (run n t0).y
    · have hb : (run n t0).black a c = true := by
        rw [h.mem]; exact ⟨_, hp.mem_iff.2 (List.mem_cons_self ..), by rw [hq, hz.1, hz.2]⟩
      rw [if_pos hz, hb]
      constructor
      · intro h; cases h
      · rintro ⟨e, he, hd⟩
        exact (hne e he (dec_inj (hd.trans (by rw [hq, hz.1, hz.2])))).elim
    · rw [if_neg hz, h.mem]
      constructor
      · rintro ⟨e, he, hd⟩
        rcases List.mem_cons.1 (hp.mem_iff.1 he) with rfl | he
        · rw [hq] at hd; simp only [Prod.mk.injEq] at hd; exact (hz ⟨hd.1.symm, hd.2.symm⟩).elim
        · exact ⟨e, he, hd⟩
      · rintro ⟨e, he, hd⟩; exact ⟨e, hsub e he, hd⟩
  · by_cases ht : t = n
    · subst ht; intro hd; exact hne e he (dec_inj (hd.trans hq.symm))
    · exact h.avoid e (hsub e he) t h1 (by omega)

theorem Lab.add {W o r t0 n lab q} (h : Lab W o r t0 n lab)
    (hq : dec W o r q = ((run n t0).x, (run n t0).y)) (hout : ∀ e ∈ lab, e.1 ≠ q) :
    Lab W o r t0 (n + 1) ((q, n + 1) :: lab) := by
  refine ⟨fun a c => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [run_succ, step_black]
    by_cases hz : a = (run n t0).x ∧ c = (run n t0).y
    · have hb : (run n t0).black a c = false := by
        rw [Bool.eq_false_iff]; intro hb; rw [h.mem] at hb
        obtain ⟨e, he, hd⟩ := hb
        exact hout e he (dec_inj (hd.trans (by rw [hq, hz.1, hz.2])))
      rw [if_pos hz, hb]
      exact ⟨fun _ => ⟨_, List.mem_cons_self .., by rw [hq, hz.1, hz.2]⟩, fun _ => rfl⟩
    · rw [if_neg hz, h.mem]
      constructor
      · rintro ⟨e, he, hd⟩; exact ⟨e, List.mem_cons_of_mem _ he, hd⟩
      · rintro ⟨e, he, hd⟩
        rcases List.mem_cons.1 he with rfl | he
        · rw [hq] at hd; simp only [Prod.mk.injEq] at hd; exact (hz ⟨hd.1.symm, hd.2.symm⟩).elim
        · exact ⟨e, he, hd⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, h.nodup⟩
    obtain ⟨e, he, h'⟩ := List.mem_map.1 hm
    exact hout e he h'
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (h.le e he)
  · intro e he t h1 h2
    rcases List.mem_cons.1 he with he' | he'
    · subst he'; simp only at h1; omega
    · by_cases ht : t = n
      · intro hd; rw [ht] at hd; exact hout e he' (dec_inj (hd.trans hq.symm))
      · exact h.avoid e he' t h1 (by omega)
  · intro e he l hl
    rcases List.mem_cons.1 he with rfl | he
    · simp only at hl; obtain rfl : n = l := by omega
      exact hq
    · exact h.paint e he l hl
  · intro e he h0
    rcases List.mem_cons.1 he with rfl | he
    · simp only at h0; omega
    · exact h.seed e he h0

/-- remove `q` from the list, or add it with the label `l` -/
noncomputable def upd (q l : Nat) (lab0 : List (Nat × Nat)) (k : List (Nat × Nat) → Bool) : Bool :=
  List.rec (motive := fun _ => List (Nat × Nat) → Bool) (fun _ => k ((q, l) :: lab0))
    (fun e tl ih acc => cond (Nat.beq e.1 q) (k (List.reverseAux acc tl)) (ih (e :: acc))) lab0 []

theorem upd_spec (q l : Nat) (lab0 : List (Nat × Nat)) (k) (h : upd q l lab0 k = true) :
    (∃ lab' l', lab0.Perm ((q, l') :: lab') ∧ k lab' = true) ∨ ((∀ e ∈ lab0, e.1 ≠ q) ∧ k ((q, l) :: lab0) = true) := by
  have key : ∀ (tl acc : List (Nat × Nat)), lab0 = List.reverseAux acc tl → (∀ e ∈ acc, e.1 ≠ q) →
      List.rec (motive := fun _ => List (Nat × Nat) → Bool) (fun _ => k ((q, l) :: lab0))
        (fun e tl ih acc => cond (Nat.beq e.1 q) (k (List.reverseAux acc tl)) (ih (e :: acc))) tl acc = true →
      (∃ lab' l', lab0.Perm ((q, l') :: lab') ∧ k lab' = true) ∨ ((∀ e ∈ lab0, e.1 ≠ q) ∧ k ((q, l) :: lab0) = true) := by
    intro tl
    induction tl with
    | nil =>
      intro acc h0 h1 h2
      right
      refine ⟨fun e he => h1 e ?_, h2⟩
      rw [h0] at he; simpa [List.reverseAux_eq] using he
    | cons e tl ih =>
      intro acc h0 h1 h2
      have h2 : cond (Nat.beq e.1 q) (k (List.reverseAux acc tl)) _ = true := h2
      cases hb : Nat.beq e.1 q
      · rw [hb] at h2
        refine ih (e :: acc) h0 (fun e' he' => ?_) h2
        rcases List.mem_cons.1 he' with rfl | he'
        · intro h3; rw [h3, Nat.beq_refl] at hb; cases hb
        · exact h1 e' he'
      · rw [hb] at h2
        have := Nat.eq_of_beq_eq_true hb
        left
        refine ⟨_, e.2, ?_, h2⟩
        rw [h0, List.reverseAux_eq, List.reverseAux_eq, ← this]
        exact List.perm_middle
  exact key lab0 [] rfl (fun e he => by cases he) h

/-- follow the reverse orbit for `m` steps with labels; `f n lab` is asked at every step -/
noncomputable def scan (W : Nat) (f : Nat → List (Nat × Nat) → Bool) (m : Nat) : Nat → List (Nat × Nat) → K :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat) → K) (fun n lab _ _ _ _ => f n lab)
    (fun _ ih n lab d1 d0 N p => f n lab && (safe W p
      && upd p (Nat.succ n) lab (fun lab' => sim W 1 (ih (Nat.succ n) lab') d1 d0 N p))) m

theorem scan_spec {W o r t0 f} (m : Nat) : ∀ {n lab d1 d0 N p}, Rel W o r 0 d1 d0 N p (run n t0) →
    Lab W o r t0 n lab → scan W f m n lab d1 d0 N p = true →
    ∀ i, n ≤ i → i ≤ n + m → ∃ lab', Lab W o r t0 i lab' ∧ f i lab' = true := by
  induction m with
  | zero =>
    intro n lab d1 d0 N p _ hl h i h1 h2
    obtain rfl : i = n := by omega
    exact ⟨lab, hl, h⟩
  | succ m ih =>
    intro n lab d1 d0 N p hr hl h i h1 h2
    have h : (f n lab && (safe W p
      && upd p (Nat.succ n) lab (fun lab' => sim W 1 (scan W f m (Nat.succ n) lab') d1 d0 N p))) = true := h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hf, hs, hu⟩ := h
    by_cases hi : i = n
    · subst hi; exact ⟨lab, hl, hf⟩
    have hr32 := hr.safe hs
    have hnext : ∀ lab', Lab W o r t0 (n + 1) lab' → sim W 1 (scan W f m (Nat.succ n) lab') d1 d0 N p = true →
        ∃ lab', Lab W o r t0 i lab' ∧ f i lab' = true := by
      intro lab' hl' hs'
      obtain ⟨_, _, _, _, r1, r2⟩ := sim_spec 1 (m := 0) (hr32.mono (by omega)) hs'
      rw [← run_add] at r1
      exact ih r1 hl' r2 i (by omega) (by omega)
    rcases upd_spec _ _ _ _ hu with ⟨lab', l', hp, h'⟩ | ⟨hout, h'⟩
    · exact hnext lab' (hl.remove hr.decode hp) h'
    · exact hnext _ (hl.add hr.decode hout) h'

end Langton
