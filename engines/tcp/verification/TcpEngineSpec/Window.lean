import TcpEngineSpec.ReceiveMemory

/-!
The receive window fits its buffer. The engine stores the ready text and
the text held above a gap in one ring of `receiveCapacity` positions, from
the first ready octet on. Peer text is kept only inside the honored window
(`retainText`), so it lands in the ring without overwriting ready text
exactly when the ready text and the honored window together fit the buffer
(`Tcb.WindowFits`), and every held position lies inside that window
(`Tcb.HeldWf`). This file proves both are kept by the receive path.

The right edge of the honored window is `edge t`: the furthest of
RCV.NXT + RCV.WND and the largest right edge ever advertised. Receiving text
keeps it, delivery and the FIN only move it right, and the buffer's end,
RCV.NXT - ready + capacity, moves with them.
-/

namespace TcpSpec

set_option pp.structureInstances false

/-- RFC 9293 section 3.8.6.2.2 and RFC 7323 section 2.4: the ready text and
    the honored window fit the receive buffer. -/
def Tcb.WindowFits (t : Tcb) : Prop :=
  t.ready.length + honoredWindow t ≤ t.receiveCapacity

/-- RFC 9293 section 3.10.7.4: each held position is held once, at or after
    RCV.NXT and inside the honored window. -/
def Tcb.HeldWf (t : Tcb) : Prop :=
  (t.held.map Prod.fst).Nodup ∧
    ∀ e ∈ t.held, t.rcvNext ≤ e.1 ∧ e.1 < t.rcvNext + honoredWindow t

/-- The right edge of the honored window. -/
def edge (t : Tcb) : Int := max (t.rcvNext + t.rcvWindow) t.maxRcvRight

theorem honoredWindow_edge (t : Tcb) : t.rcvNext + (honoredWindow t : Int) = max (edge t) t.rcvNext := by
  unfold honoredWindow edge
  omega

theorem windowFits_iff (t : Tcb) :
    t.WindowFits ↔ t.ready.length ≤ t.receiveCapacity ∧
      max (edge t) t.rcvNext ≤ t.rcvNext - t.ready.length + t.receiveCapacity := by
  unfold Tcb.WindowFits
  have := honoredWindow_edge t
  omega

/-! ## Draining held text -/

theorem drain_after (fuel : Nat) (next : Int) (held : List (Int × UInt8)) :
    (drain fuel next held).2.1 = next + (drain fuel next held).1.length := by
  induction fuel generalizing next held with
  | zero => simp [drain]
  | succ fuel ih =>
    simp only [drain]
    split
    · simp
    · rename_i entry found
      have rest := ih (next + 1) (held.filter (fun e => e.1 != next))
      generalize drain fuel (next + 1) (held.filter (fun e => e.1 != next)) = r at *
      rcases r with ⟨bytes, after, remaining⟩
      dsimp only at *
      simp only [List.length_cons]
      omega

/-- Every drained octet was held, at consecutive positions from `next`. -/
theorem drain_present (fuel : Nat) (next : Int) (held : List (Int × UInt8)) :
    ∀ i < (drain fuel next held).1.length, ∃ e ∈ held, e.1 = next + i := by
  induction fuel generalizing next held with
  | zero => simp [drain]
  | succ fuel ih =>
    simp only [drain]
    split
    · simp
    · rename_i entry found
      have rest := ih (next + 1) (held.filter (fun e => e.1 != next))
      generalize drain fuel (next + 1) (held.filter (fun e => e.1 != next)) = r at *
      rcases r with ⟨bytes, after, remaining⟩
      dsimp only at *
      intro i hi
      cases i with
      | zero =>
        refine ⟨entry, List.mem_of_find?_eq_some found, ?_⟩
        simpa using List.find?_some found
      | succ i =>
        obtain ⟨e, member, at_⟩ := rest i (by simpa using hi)
        exact ⟨e, List.mem_of_mem_filter member, by omega⟩

/-- What stays held after draining was held, and is outside the drained run. -/
theorem drain_rest (fuel : Nat) (next : Int) (held : List (Int × UInt8)) :
    (drain fuel next held).2.2.Sublist held ∧
      ∀ e ∈ (drain fuel next held).2.2, e.1 < next ∨ (drain fuel next held).2.1 ≤ e.1 := by
  induction fuel generalizing next held with
  | zero => simp only [drain]; exact ⟨List.Sublist.refl _, fun _ _ => by omega⟩
  | succ fuel ih =>
    simp only [drain]
    split
    · exact ⟨List.Sublist.refl _, fun _ _ => by dsimp only; omega⟩
    · rename_i entry found
      have rest := ih (next + 1) (held.filter (fun e => e.1 != next))
      generalize drain fuel (next + 1) (held.filter (fun e => e.1 != next)) = r at *
      rcases r with ⟨bytes, after, remaining⟩
      dsimp only at *
      refine ⟨rest.1.trans (List.filter_sublist), fun e member => ?_⟩
      have kept := rest.1.subset member
      have other : e.1 ≠ next := by simpa using (List.mem_filter.mp kept).2
      rcases rest.2 e member with below | above
      · omega
      · exact Or.inr above

/-! ## Retaining peer text -/

theorem retainByte_mem {next : Int} {window capacity : Nat} {held : List (Int × UInt8)}
    {position : Int} {byte : UInt8} {e : Int × UInt8}
    (member : e ∈ retainByte next window capacity held position byte) :
    e ∈ held ∨ (next ≤ e.1 ∧ e.1 < next + window) := by
  unfold retainByte at member
  split at member
  · rename_i admitted
    rcases ByteStream.Held.mem_retain member with old | new
    · exact Or.inl old
    · subst new
      exact Or.inr admitted.1
  · exact Or.inl member

theorem retainByte_nodup (next : Int) (window capacity : Nat) {held : List (Int × UInt8)}
    (position : Int) (byte : UInt8) (nodup : (held.map Prod.fst).Nodup) :
    ((retainByte next window capacity held position byte).map Prod.fst).Nodup := by
  unfold retainByte
  split
  · unfold ByteStream.Held.retain
    split
    · exact nodup
    · rename_i absent
      simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨nodup, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      intro same
      subst same
      apply absent
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact List.any_eq_true.mpr ⟨x, hx, by simp⟩
  · exact nodup

theorem retainText_mem {t : Tcb} {p : Segment} {e : Int × UInt8} (member : e ∈ retainText t p) :
    e ∈ t.held ∨ (t.rcvNext ≤ e.1 ∧ e.1 < t.rcvNext + honoredWindow t) := by
  unfold retainText at member
  generalize liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) = base at member
  revert member
  apply foldl_keeps (fun held : List (Int × UInt8) =>
    e ∈ held → e ∈ t.held ∨ (t.rcvNext ≤ e.1 ∧ e.1 < t.rcvNext + honoredWindow t))
  · intro held entry previous member
    by_cases stop : t.heldFin.any (fun f => decide (f ≤ base + entry.2)) = true
    · simp only [stop, ↓reduceIte] at member
      exact previous member
    · simp only [Bool.not_eq_true] at stop; simp only [stop, Bool.false_eq_true, ↓reduceIte] at member
      rcases retainByte_mem member with old | new
      · exact previous old
      · exact Or.inr new
  · exact Or.inl

theorem retainText_nodup {t : Tcb} {p : Segment} (nodup : (t.held.map Prod.fst).Nodup) :
    ((retainText t p).map Prod.fst).Nodup := by
  unfold retainText
  generalize liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) = base
  apply foldl_keeps (fun held : List (Int × UInt8) => (held.map Prod.fst).Nodup)
  · intro held entry previous
    by_cases stop : t.heldFin.any (fun f => decide (f ≤ base + entry.2)) = true
    · simp only [stop, ↓reduceIte]
      exact previous
    · simp only [Bool.not_eq_true] at stop; simp only [stop, Bool.false_eq_true, ↓reduceIte]
      exact retainByte_nodup _ _ _ _ _ previous
  · exact nodup

/-! ## Receiving text -/

theorem receiveText_window (t : Tcb) (p : Segment) (fits : t.WindowFits) (wf : t.HeldWf) :
    (receiveText t p).1.WindowFits ∧ (receiveText t p).1.HeldWf ∧
      edge (receiveText t p).1 = edge t := by
  unfold receiveText
  split
  · exact ⟨fits, wf, rfl⟩
  split
  · exact ⟨fits, wf, rfl⟩
  rename_i _ open_
  dsimp only
  generalize hheld : retainText t p = held
  generalize hfuel : min held.length ((t.heldFin.getD (t.rcvNext + held.length) - t.rcvNext).toNat) = fuel
  have inside : ∀ e ∈ held, t.rcvNext ≤ e.1 ∧ e.1 < t.rcvNext + honoredWindow t := by
    intro e member
    subst hheld
    rcases retainText_mem member with old | new
    · exact wf.2 e old
    · exact new
  have nodup : (held.map Prod.fst).Nodup := hheld ▸ retainText_nodup wf.1
  have after := drain_after fuel t.rcvNext held
  have present := drain_present fuel t.rcvNext held
  have rest := drain_rest fuel t.rcvNext held
  generalize drain fuel t.rcvNext held = r at *
  rcases r with ⟨bytes, next, remaining⟩
  dsimp only at *
  have count : bytes.length ≤ honoredWindow t := by
    cases hb : bytes.length with
    | zero => omega
    | succ k =>
      obtain ⟨e, member, at_⟩ := present k (by omega)
      have := (inside e member).2
      omega
  have fitsIff := windowFits_iff t
  have honored := honoredWindow_edge t
  unfold Tcb.WindowFits Tcb.HeldWf honoredWindow edge at *
  simp only [List.length_append]
  refine ⟨?_, ⟨(List.Sublist.map Prod.fst rest.1).nodup nodup, fun e member => ?_⟩, ?_⟩
  · omega
  · have := inside e (rest.1.subset member)
    rcases rest.2 e member with below | above
    · omega
    · omega
  · omega

/-! ## Delivering and reopening the window -/

/-- RFC 9293 section 3.8.6.2.2: the receiver's SWS rule never shrinks
    RCV.WND, and what it opens fits the free buffer. -/
theorem receiveWindow_bounds (t : Tcb) (room : t.ready.length ≤ t.receiveCapacity) :
    t.rcvWindow ≤ receiveWindow t ∧
      (receiveWindow t = t.rcvWindow ∨ t.ready.length + receiveWindow t ≤ t.receiveCapacity) := by
  unfold receiveWindow
  dsimp only
  split
  · rename_i grow
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at grow
    have more : (t.rcvWindow : Rat) ≤ (min (t.receiveCapacity - t.ready.length - t.held.length)
        (windowCap t) : Nat) := by
      have : (0 : Rat) ≤ max 1 (min (t.receiveFraction * t.receiveCapacity) (payloadLimit t)) :=
        le_trans zero_le_one (le_max_left _ _)
      linarith [grow.2]
    refine ⟨by exact_mod_cast more, Or.inr ?_⟩
    omega
  · exact ⟨le_refl _, Or.inl rfl⟩

/-- Delivery keeps the window inside the buffer: the ready text shrinks,
    RCV.NXT stays, and RCV.WND only grows into the space freed. -/
theorem deliver_window (t : Tcb) (fits : t.WindowFits) (wf : t.HeldWf) :
    (deliver t).1.WindowFits ∧ (deliver t).1.HeldWf ∧ edge t ≤ edge (deliver t).1 := by
  unfold deliver
  dsimp only
  split
  · split <;> exact ⟨fits, wf, le_refl _⟩
  · have room0 := ((windowFits_iff t).mp fits).1
    have bounds := receiveWindow_bounds { t with ready := t.ready.drop (min t.deliveryLimit.toNat t.ready.length) }
      (by simp only [List.length_drop]; omega)
    generalize receiveWindow { t with ready := t.ready.drop (min t.deliveryLimit.toNat t.ready.length) } = w at bounds
    dsimp only at bounds
    unfold Tcb.WindowFits Tcb.HeldWf honoredWindow edge at *
    dsimp only at *
    simp only [List.length_drop] at *
    refine ⟨?_, ⟨wf.1, fun e member => ?_⟩, ?_⟩
    · rcases bounds.2 with same | room
      · subst same; omega
      · omega
    · have := wf.2 e member
      omega
    · omega

/-- Holding or releasing the window (`holdWindow`) recomputes RCV.WND by the
    same rule, so it keeps the window inside the buffer. -/
theorem reopen_window (t : Tcb) (fits : t.WindowFits) (wf : t.HeldWf) :
    let u := { t with rcvWindow := receiveWindow t }
    u.WindowFits ∧ u.HeldWf ∧ edge t ≤ edge u := by
  have bounds := receiveWindow_bounds t ((windowFits_iff t).mp fits).1
  generalize receiveWindow t = w at bounds
  dsimp only
  unfold Tcb.WindowFits Tcb.HeldWf honoredWindow edge at *
  dsimp only at *
  refine ⟨?_, ⟨wf.1, fun e member => ?_⟩, ?_⟩
  · rcases bounds.2 with same | room
    · subst same; omega
    · omega
  · have := wf.2 e member
    omega
  · omega

#print axioms receiveText_window
#print axioms deliver_window
#print axioms reopen_window

end TcpSpec
