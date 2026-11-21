import TcpEngineSpec.ReceiveMemory
import TcpEngineSpec.Agreement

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

/-- RFC 9293 section 3.10.7.4: each held position is held once, after
    RCV.NXT (text at RCV.NXT is taken at once, so it is never left held) and
    inside the honored window, and below a held FIN (eighth step: text past
    the FIN is not part of the stream). -/
def Tcb.HeldWf (t : Tcb) : Prop :=
  (t.held.map Prod.fst).Nodup ∧
    (∀ e ∈ t.held, t.rcvNext < e.1 ∧ e.1 < t.rcvNext + honoredWindow t) ∧
    ∀ f, t.heldFin = some f → ∀ e ∈ t.held, e.1 < f

/-- The receive-side invariant that does not depend on the connection state:
    the receive shift is at most 14 (RFC 7323 section 2.3), so the honored
    window is at most the largest window a 16-bit field can announce, and
    the window and held text fit the buffer. -/
def Tcb.WindowWf (t : Tcb) : Prop :=
  t.receiveScale ≤ 14 ∧ honoredWindow t ≤ largestWindow ∧ t.WindowFits ∧ t.HeldWf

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

theorem drain_le (fuel : Nat) (next : Int) (held : List (Int × UInt8)) :
    (drain fuel next held).1.length ≤ fuel := by
  induction fuel generalizing next held with
  | zero => simp [drain]
  | succ fuel ih =>
    simp only [drain]
    split
    · simp
    · have := ih (next + 1) (held.filter (fun e => e.1 != next))
      generalize drain fuel (next + 1) (held.filter (fun e => e.1 != next)) = r at *
      rcases r with ⟨bytes, after, remaining⟩
      simp only [List.length_cons] at *
      omega

/-- Draining stops early only where RCV.NXT is not held. -/
theorem drain_short (fuel : Nat) (next : Int) (held : List (Int × UInt8))
    (short : (drain fuel next held).1.length < fuel) :
    ∀ e ∈ (drain fuel next held).2.2, e.1 ≠ (drain fuel next held).2.1 := by
  induction fuel generalizing next held with
  | zero => simp at short
  | succ fuel ih =>
    simp only [drain] at short ⊢
    split at short
    · rename_i none_
      intro e member same
      have := List.find?_eq_none.mp none_ e member
      simp [same] at this
    · rename_i entry found
      have rest := ih (next + 1) (held.filter (fun e => e.1 != next))
      generalize drain fuel (next + 1) (held.filter (fun e => e.1 != next)) = r at *
      rcases r with ⟨bytes, after, remaining⟩
      simp only [List.length_cons] at short rest ⊢
      exact rest (by omega)

/-! ## Retaining peer text -/

theorem retainByte_mem {next : Int} {window capacity : Nat} {held : List (Int × UInt8)}
    {position : Int} {byte : UInt8} {e : Int × UInt8}
    (member : e ∈ retainByte next window capacity held position byte) :
    e ∈ held ∨ (e.1 = position ∧ next ≤ e.1 ∧ e.1 < next + window) := by
  unfold retainByte at member
  split at member
  · rename_i admitted
    rcases ByteStream.Held.mem_retain member with old | new
    · exact Or.inl old
    · subst new
      exact Or.inr ⟨rfl, admitted.1⟩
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
    e ∈ t.held ∨ (t.rcvNext ≤ e.1 ∧ e.1 < t.rcvNext + honoredWindow t ∧
      ∀ f, t.heldFin = some f → e.1 < f) := by
  unfold retainText at member
  generalize liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) = base at member
  revert member
  apply foldl_keeps (fun held : List (Int × UInt8) =>
    e ∈ held → e ∈ t.held ∨ (t.rcvNext ≤ e.1 ∧ e.1 < t.rcvNext + honoredWindow t ∧
      ∀ f, t.heldFin = some f → e.1 < f))
  · intro held entry previous member
    by_cases stop : t.heldFin.any (fun f => decide (f ≤ base + entry.2)) = true
    · simp only [stop, ↓reduceIte] at member
      exact previous member
    · simp only [Bool.not_eq_true] at stop; simp only [stop, Bool.false_eq_true, ↓reduceIte] at member
      rcases retainByte_mem member with old | ⟨at_, new⟩
      · exact previous old
      · refine Or.inr ⟨new.1, new.2, fun f hf => ?_⟩
        rw [hf] at stop
        simp only [Option.any_some, decide_eq_false_iff_not] at stop
        omega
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


/-- Receiving text keeps the window inside the buffer and every held
    position after RCV.NXT and below a held FIN. RCV.NXT moves right by what
    was taken, which is inside the honored window, RCV.WND only shrinks, and
    the right edge stays. -/
theorem receiveText_window (t : Tcb) (p : Segment) (fits : t.WindowFits) (wf : t.HeldWf) :
    (receiveText t p).1.WindowFits ∧ (receiveText t p).1.HeldWf ∧
      edge (receiveText t p).1 = edge t ∧
      t.rcvNext ≤ (receiveText t p).1.rcvNext ∧
      (receiveText t p).1.rcvNext ≤ t.rcvNext + honoredWindow t ∧
      (receiveText t p).1.rcvWindow ≤ t.rcvWindow := by
  unfold receiveText
  split
  · exact ⟨fits, wf, rfl, le_refl _, by dsimp only; omega, le_refl _⟩
  split
  · exact ⟨fits, wf, rfl, le_refl _, by dsimp only; omega, le_refl _⟩
  rename_i _ open_
  dsimp only
  generalize hheld : retainText t p = held
  generalize hfuel : min held.length ((t.heldFin.getD (t.rcvNext + held.length) - t.rcvNext).toNat) = fuel
  have inside : ∀ e ∈ held, t.rcvNext ≤ e.1 ∧ e.1 < t.rcvNext + honoredWindow t ∧
      ∀ f, t.heldFin = some f → e.1 < f := by
    intro e member
    subst hheld
    rcases retainText_mem member with old | new
    · have := wf.2.1 e old
      exact ⟨by omega, this.2, fun f hf => wf.2.2 f hf e old⟩
    · exact new
  have nodup : (held.map Prod.fst).Nodup := hheld ▸ retainText_nodup wf.1
  have after := drain_after fuel t.rcvNext held
  have present := drain_present fuel t.rcvNext held
  have rest := drain_rest fuel t.rcvNext held
  have le := drain_le fuel t.rcvNext held
  have storage := drain_storage fuel t.rcvNext held
  have short := drain_short fuel t.rcvNext held
  generalize drain fuel t.rcvNext held = r at *
  rcases r with ⟨bytes, next, remaining⟩
  dsimp only at *
  have count : bytes.length ≤ honoredWindow t := by
    cases hb : bytes.length with
    | zero => omega
    | succ k =>
      obtain ⟨e, member, at_⟩ := present k (by omega)
      have := (inside e member).2.1
      omega
  have notNext : ∀ e ∈ remaining, e.1 ≠ next := by
    intro e member same
    by_cases early : bytes.length < fuel
    · exact short early e member same
    · have bound := inside e (rest.1.subset member)
      have nonempty : remaining.length ≠ 0 := by
        intro zero
        rw [List.eq_nil_of_length_eq_zero zero] at member
        exact List.not_mem_nil member
      cases hf : t.heldFin with
      | none =>
        rw [hf] at hfuel
        simp only [Option.getD_none] at hfuel
        omega
      | some f =>
        rw [hf] at hfuel
        simp only [Option.getD_some] at hfuel
        have below := bound.2.2 f hf
        omega
  have fitsIff := windowFits_iff t
  have honored := honoredWindow_edge t
  unfold Tcb.WindowFits Tcb.HeldWf honoredWindow edge at *
  simp only [List.length_append]
  refine ⟨?_, ⟨(List.Sublist.map Prod.fst rest.1).nodup nodup, fun e member => ?_,
    fun f hf e member => ?_⟩, ?_, ?_, ?_, ?_⟩
  · omega
  · have := inside e (rest.1.subset member)
    have := notNext e member
    rcases rest.2 e member with below | above
    · omega
    · omega
  · exact (inside e (rest.1.subset member)).2.2 f hf
  · omega
  · omega
  · omega
  · omega

theorem receiveText_frame (t : Tcb) (p : Segment) :
    (receiveText t p).1.heldFin = t.heldFin ∧ (receiveText t p).1.state = t.state ∧
      (receiveText t p).1.peerFin = t.peerFin ∧ (receiveText t p).1.maxRcvRight = t.maxRcvRight ∧
      (receiveText t p).1.receiveScale = t.receiveScale ∧
      (receiveText t p).1.receiveCapacity = t.receiveCapacity := by
  unfold receiveText
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Lifting a sequence number from two bases -/

theorem liftSeq_range (base : Int) (s : Seq) :
    base - 2147483648 ≤ liftSeq base s ∧ liftSeq base s < base + 2147483648 ∧
      (liftSeq base s - s.toNat) % 4294967296 = 0 := by
  rw [liftSeq_eq]
  split <;> omega

/-- The lift is the one representative within half a cycle below and
    strictly less than half a cycle above the base. -/
theorem liftSeq_unique (base x : Int) (s : Seq) (congr : (x - s.toNat) % 4294967296 = 0)
    (low : base - 2147483648 ≤ x) (high : x < base + 2147483648) : liftSeq base s = x := by
  rw [liftSeq_eq]
  split <;> omega

/-- A position lifted from a later base inside a window of less than a
    quarter cycle that starts at an earlier base is the same position. -/
theorem liftSeq_shift {a b : Int} (s : Seq) (off : Int) (le : a ≤ b)
    (inside : b ≤ liftSeq b s + off) (bound : liftSeq b s + off < a + 1073741824)
    (offNonneg : 0 ≤ off) : liftSeq a s = liftSeq b s := by
  have range := liftSeq_range b s
  exact liftSeq_unique a _ s range.2.2 (by omega) (by omega)

/-! ## The rest of the receive path -/

theorem largestWindow_value : largestWindow = 1073725440 := by decide

theorem receiveUrgent_shape (t : Tcb) (p : Segment) :
    ∃ up, (receiveUrgent t p).1 = { t with rcvUp := up } := by
  unfold receiveUrgent
  split
  · exact ⟨t.rcvUp, rfl⟩
  · split
    · exact ⟨t.rcvUp, rfl⟩
    · dsimp only
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

theorem enterTimeWait_windowWf (t : Tcb) (wf : t.WindowWf) : (enterTimeWait t).WindowWf := wf

theorem settleFin_windowWf (t : Tcb) (wf : t.WindowWf) : (settleFin t).WindowWf := by
  unfold settleFin
  split
  · exact wf
  · exact wf

theorem settleFin_state (t : Tcb) : (settleFin t).state = t.state := by
  unfold settleFin
  split
  · rename_i h
    exact h.symm
  · rfl

/-- Taking the FIN when nothing is held: RCV.NXT moves over it and the
    honored window shrinks by one position, so the right edge stays. -/
theorem takeFin_windowWf (t : Tcb) (wf : t.WindowWf) (empty : t.held = [])
    (open_ : 0 < honoredWindow t) : (takeFin t).WindowWf := by
  unfold takeFin
  apply settleFin_windowWf
  obtain ⟨scale, largest, fits, heldWf⟩ := wf
  unfold Tcb.WindowWf Tcb.WindowFits Tcb.HeldWf honoredWindow at *
  dsimp only at *
  rw [empty]
  refine ⟨scale, by omega, by omega, List.nodup_nil, fun e member => absurd member (List.not_mem_nil),
    fun _ _ e member => absurd member (List.not_mem_nil)⟩

/-- The state after the FIN step: the FIN moves ESTABLISHED, FIN-WAIT-1 and
    FIN-WAIT-2 on, and a FIN in TIME-WAIT restarts it. -/
def finStates (s : State) : List State := [s, .closeWait, .closing, .timeWait]

theorem takeFin_state (t : Tcb) : (takeFin t).state ∈ finStates t.state := by
  unfold takeFin
  rw [settleFin_state]
  dsimp only
  split <;> simp [finStates]

/-- Text, then FIN, from a state whose held FIN (if any) is no later than a
    FIN this segment would announce inside the window (`fin`). -/
theorem receiveTextFin_window (q : Tcb) (p : Segment) (wf : q.WindowWf)
    (fin : p.fin = true → inWindow q.rcvNext (honoredWindow q)
        (liftSeq q.rcvNext p.seq + (if p.syn then 1 else 0) + p.data.length) →
      ∃ m, q.heldFin = some m ∧
        m ≤ liftSeq q.rcvNext p.seq + (if p.syn then 1 else 0) + p.data.length) :
    (receiveFin (receiveText q p).1 p).1.WindowWf ∧
      (receiveFin (receiveText q p).1 p).1.state ∈ finStates q.state := by
  obtain ⟨scale, largest, fits, heldWf⟩ := wf
  have text := receiveText_window q p fits heldWf
  have frame := receiveText_frame q p
  generalize hv : (receiveText q p).1 = v at text frame
  obtain ⟨vfits, vheld, vedge, vlow, vhigh, vwindow⟩ := text
  obtain ⟨vfin, vstate, vpeer, vright, vscale, vcap⟩ := frame
  have honoredQ := honoredWindow_edge q
  have honoredV := honoredWindow_edge v
  have vlargest : honoredWindow v ≤ largestWindow := by
    unfold honoredWindow at *
    omega
  have vwf : v.WindowWf := ⟨vscale ▸ scale, vlargest, vfits, vheld⟩
  have keep : v.state ∈ finStates q.state := by simp [finStates, vstate]
  unfold receiveFin
  dsimp only
  generalize hpos : liftSeq v.rcvNext p.seq + (if p.syn = true then 1 else 0) + (p.data.length : Int)
    = position
  -- A FIN announced inside the window after the text is the held FIN.
  have same : p.fin = true → inWindow v.rcvNext (honoredWindow v) position →
      ∃ m, v.heldFin = some m ∧ m ≤ position := by
    intro finned window
    rw [largestWindow_value] at largest
    have edgeQ : edge v ≤ q.rcvNext + honoredWindow q := by omega
    have shift := liftSeq_shift p.seq ((if p.syn then 1 else 0) + p.data.length) vlow
      (by omega) (by omega) (by split <;> omega)
    have hq : liftSeq q.rcvNext p.seq + (if p.syn = true then 1 else 0) + (p.data.length : Int)
        = position := by rw [shift, ← hpos]
    rw [vfin]
    obtain ⟨m, hm, below⟩ := fin finned (by rw [hq]; exact ⟨by omega, by omega⟩)
    exact ⟨m, hm, hq ▸ below⟩
  have finEq : (if (p.fin && readable v.state && !v.peerFin &&
        decide (inWindow v.rcvNext (honoredWindow v) position)) = true
      then some (min position (v.heldFin.getD position)) else v.heldFin) = v.heldFin := by
    split
    · rename_i fresh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at fresh
      obtain ⟨m, hm, below⟩ := same fresh.1.1.1 fresh.2
      rw [hm]
      simp only [Option.getD_some, Option.some.injEq]
      omega
    · rfl
  rw [finEq]
  split
  · rename_i taken
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at taken
    have empty : v.held = [] := by
      cases hh : v.held with
      | nil => rfl
      | cons e rest =>
        have low := (vheld.2.1 e (by simp [hh])).1
        have high := vheld.2.2 _ taken.1.2 e (by simp [hh])
        omega
    have taken := takeFin_windowWf v vwf empty taken.2
    have state := takeFin_state v
    rw [vstate] at state
    split
    · exact ⟨taken, state⟩
    · exact ⟨taken, state⟩
  · split
    · exact ⟨vwf, keep⟩
    · split
      · refine ⟨enterTimeWait_windowWf v vwf, ?_⟩
        simp [enterTimeWait, finStates]
      · split
        · exact ⟨vwf, keep⟩
        · exact ⟨vwf, keep⟩

/-- RFC 9293 section 3.10.7.4, sixth to eighth steps: urgent pointer, text
    and FIN keep the window inside the buffer. -/
theorem receiveData_windowWf (t : Tcb) (p : Segment) (wf : t.WindowWf) :
    (receiveData t p).1.WindowWf ∧ (receiveData t p).1.state ∈ finStates t.state ∧
      (readable t.state = false →
        (receiveData t p).1.ready = t.ready ∧ (receiveData t p).1.held = t.held ∧
        (receiveData t p).1.rcvNext = t.rcvNext ∧ (receiveData t p).1.state = t.state) := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  unfold receiveData
  dsimp only
  rw [hu]
  generalize hfa : liftSeq t.rcvNext p.seq + (if p.syn = true then 1 else 0) + (p.data.length : Int)
    = finAt
  obtain ⟨scale, largest, fits, heldWf⟩ := wf
  by_cases rd : readable t.state = true
  · refine (fun (r : _ ∧ _) => ⟨r.1, r.2, fun no => absurd rd (by simp [no])⟩) ?_
    split
    · apply receiveTextFin_window
      · refine ⟨scale, largest, fits, (List.Sublist.map Prod.fst List.filter_sublist).nodup heldWf.1,
          fun e m => heldWf.2.1 e (List.mem_of_mem_filter m), fun f hf e m => ?_⟩
        simp only [Option.some.injEq] at hf
        have below := (List.mem_filter.mp m).2
        simp only [decide_eq_true_eq] at below
        subst hf
        cases hold : t.heldFin with
        | none => simp only [Option.getD_none]; omega
        | some g =>
          have := heldWf.2.2 g hold e (List.mem_of_mem_filter m)
          simp only [Option.getD_some]
          omega
      · intro _ _
        dsimp only
        rw [hfa]
        exact ⟨_, rfl, min_le_left _ _⟩
    · rename_i cond
      apply receiveTextFin_window
      · exact ⟨scale, largest, fits, heldWf⟩
      · intro finned window
        dsimp only at window
        rw [hfa] at window
        apply absurd _ cond
        simp only [finned, rd, Bool.true_and, decide_eq_true_eq]
        exact window
  · have rd' : readable t.state = false := by simpa using rd
    have text : receiveText { t with rcvUp := up } p = ({ t with rcvUp := up }, .none) := by
      unfold receiveText
      simp [rd']
    simp only [rd', Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, text]
    unfold receiveFin
    simp only [rd', Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i timeWait
      simp only [Bool.and_eq_true, beq_iff_eq] at timeWait
      refine ⟨⟨scale, largest, fits, heldWf⟩, ?_, fun _ => ⟨rfl, rfl, rfl, timeWait.2.symm⟩⟩
      simp [enterTimeWait, finStates, timeWait.2]
    · split
      · exact ⟨⟨scale, largest, fits, heldWf⟩, by simp [finStates], fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨⟨scale, largest, fits, heldWf⟩, by simp [finStates], fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩


/-! ## Delivering and reopening the window -/

theorem windowCap_le (t : Tcb) (scale : t.receiveScale ≤ 14) : windowCap t ≤ largestWindow := by
  unfold windowCap largestWindow
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) scale)

/-- RFC 9293 section 3.8.6.2.2: the receiver's SWS rule never shrinks
    RCV.WND, what it opens fits the free buffer, and it opens no further than
    the shift can announce. -/
theorem receiveWindow_bounds (t : Tcb) (room : t.ready.length ≤ t.receiveCapacity) :
    t.rcvWindow ≤ receiveWindow t ∧
      (receiveWindow t = t.rcvWindow ∨ t.ready.length + receiveWindow t ≤ t.receiveCapacity) ∧
      receiveWindow t ≤ max t.rcvWindow (windowCap t) := by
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
    refine ⟨by exact_mod_cast more, Or.inr ?_, ?_⟩
    · omega
    · omega
  · exact ⟨le_refl _, Or.inl rfl, le_max_left _ _⟩

/-- A new RCV.WND from `receiveWindow` keeps the window invariant. -/
theorem reopen_windowWf (t : Tcb) (w : Nat) (wf : t.WindowWf)
    (bounds : t.rcvWindow ≤ w ∧ (w = t.rcvWindow ∨ t.ready.length + w ≤ t.receiveCapacity) ∧
      w ≤ max t.rcvWindow (windowCap t)) :
    ({ t with rcvWindow := w } : Tcb).WindowWf ∧ edge t ≤ edge { t with rcvWindow := w } := by
  obtain ⟨scale, largest, fits, heldWf⟩ := wf
  have cap := windowCap_le t scale
  unfold Tcb.WindowWf Tcb.WindowFits Tcb.HeldWf honoredWindow edge at *
  dsimp only at *
  refine ⟨⟨scale, by omega, ?_, heldWf.1, fun e member => ?_, heldWf.2.2⟩, by omega⟩
  · rcases bounds.2.1 with same | room
    · subst same; omega
    · omega
  · have := heldWf.2.1 e member
    omega

/-- Consuming keeps the window inside the buffer: the ready text shrinks,
    RCV.NXT and the held text stay, and RCV.WND only grows into the space
    freed. -/
theorem consume_windowWf (t : Tcb) (count : Nat) (wf : t.WindowWf) :
    (consume t count).1.WindowWf ∧ edge t ≤ edge (consume t count).1 ∧
      (consume t count).1.held = t.held ∧ (consume t count).1.rcvNext = t.rcvNext ∧
      (consume t count).1.state = t.state ∧
      (consume t count).1.ready.length ≤ t.ready.length := by
  unfold consume
  dsimp only
  split
  · exact ⟨wf, le_refl _, rfl, rfl, rfl, le_refl _⟩
  · have room0 := ((windowFits_iff t).mp wf.2.2.1).1
    let u : Tcb := { t with ready := t.ready.drop (min count t.ready.length) }
    have uwf : u.WindowWf := by
      obtain ⟨scale, largest, fits, heldWf⟩ := wf
      refine ⟨scale, largest, ?_, heldWf⟩
      unfold Tcb.WindowFits at *
      simp only [u, List.length_drop]
      unfold honoredWindow at *
      dsimp only at *
      omega
    have bounds := receiveWindow_bounds u (by simp only [u, List.length_drop]; omega)
    have reopened := reopen_windowWf u _ uwf bounds
    refine ⟨reopened.1, reopened.2, rfl, rfl, rfl, by simp⟩

/-- Telling the end of the stream keeps the window: only `endSent` moves. -/
theorem deliver_windowWf (t : Tcb) (wf : t.WindowWf) :
    (deliver t).1.WindowWf ∧ edge t ≤ edge (deliver t).1 ∧
      (deliver t).1.held = t.held ∧ (deliver t).1.rcvNext = t.rcvNext ∧
      (deliver t).1.state = t.state ∧ (deliver t).1.ready.length ≤ t.ready.length := by
  unfold deliver
  split
  · exact ⟨wf, le_refl _, rfl, rfl, rfl, le_refl _⟩
  · exact ⟨wf, le_refl _, rfl, rfl, rfl, le_refl _⟩

/-- Holding or releasing the window (`holdWindow`) recomputes RCV.WND by the
    same rule, through the actual event, so it keeps the window invariant. -/
theorem holdWindow_windowWf (t : Tcb) (c : Choice) (on : Bool) (wf : t.WindowWf) :
    (stepCore t c (.holdWindow on)).1.WindowWf ∧ edge t ≤ edge (stepCore t c (.holdWindow on)).1 ∧
      (stepCore t c (.holdWindow on)).1.ready = t.ready ∧
      (stepCore t c (.holdWindow on)).1.held = t.held ∧
      (stepCore t c (.holdWindow on)).1.rcvNext = t.rcvNext ∧
      (stepCore t c (.holdWindow on)).1.state = t.state := by
  dsimp only [stepCore]
  have room := ((windowFits_iff t).mp wf.2.2.1).1
  have bounds := receiveWindow_bounds { t with holdWindow := on } room
  have reopened := reopen_windowWf { t with holdWindow := on } _ wf bounds
  exact ⟨reopened.1, reopened.2, rfl, rfl, rfl, rfl⟩

#print axioms receiveText_window
#print axioms receiveTextFin_window
#print axioms receiveData_windowWf
#print axioms consume_windowWf
#print axioms deliver_windowWf
#print axioms holdWindow_windowWf

end TcpSpec
