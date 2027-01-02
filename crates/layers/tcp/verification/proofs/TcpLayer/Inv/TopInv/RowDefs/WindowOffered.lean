import TcpProtoSpec.OfferedWindowSteps

/-! # The receive window of a row against the windows this end has offered

RCV.WND, counted from RCV.NXT, is no wider than a window of a segment we sent (RFC 9293 section 3.8.6). An arrival
moves RCV.NXT up and keeps the right edge (`WindowOffered.received`); an ACK of ours offers a window of its own
(`WindowOffered.sent`). -/

set_option autoImplicit false

open TcpProtoSpec

namespace TcpLayerTopInv

/-- The widest window before our first SYN, which cannot offer more; once it has gone, its window counts. -/
def unsentSpace (p : List Event) : Nat := if ourSyns p = [] then 65535 else 0

/-- `window` octets from RCV.NXT on are within a window this end has offered. -/
def WindowOffered (a : Agreed) (p : List Event) (window : Nat) : Prop :=
  ∀ rs, receiveState a p = some rs → RcvWndOffered (unsentSpace p) a p rs.next window

variable {a : Agreed} {p : List Event}

theorem unsentSpace_received (p : List Event) (x : Rx) : unsentSpace (p ++ [.received x]) = unsentSpace p := by
  rw [unsentSpace, SendStream.ourSyns_received, unsentSpace]

theorem unsentSpace_quiet (p : List Event) {rest : List Event} (still : ∀ e ∈ rest, e.tx? = none ∧ e.rx? = none) :
    unsentSpace (p ++ rest) = unsentSpace p := by
  have none_ : rest.filterMap Event.tx? = [] := List.filterMap_eq_nil_iff.mpr fun e there => (still e there).1
  rw [unsentSpace, ourSyns, txs, List.filterMap_append, none_, List.append_nil]; rfl

/-- Once our SYN has gone, its window counts, and no other before it. -/
theorem WindowOffered.once_sent {window : Nat} {rs : ReceiveState} (offered : WindowOffered a p window)
    (sent : ourSyns p ≠ []) (recv : receiveState a p = some rs) : RcvWndOffered 0 a p rs.next window := by
  simpa only [unsentSpace, ite_eq_right sent] using offered rs recv

/-- The windows offered, read from the same segments under another agreement. -/
theorem WindowOffered.agreed {b : Agreed} {window : Nat} (offered : WindowOffered a p window)
    (recv : receiveState b p = receiveState a p) (acks : sentAcks b p = sentAcks a p) : WindowOffered b p window := by
  unfold WindowOffered RcvWndOffered at *
  rwa [recv, acks]

/-- Entries that are neither sent nor received. -/
theorem WindowOffered.quiet {rest : List Event} {window : Nat} (offered : WindowOffered a p window)
    (still : ∀ e ∈ rest, e.tx? = none ∧ e.rx? = none) (recv : receiveState a (p ++ rest) = receiveState a p) :
    WindowOffered a (p ++ rest) window :=
  fun rs is => unsentSpace_quiet p still ▸ (offered rs (recv ▸ is)).quiet still

/-- An arrival, and what is noted with it: RCV.NXT moves up to `next'`, the right edge stays. -/
theorem WindowOffered.received {x : Rx} {rest : List Event} {rs : ReceiveState} {next next' edge : Nat}
    (offered : WindowOffered a p (edge - next)) (syn : (peerSyn p).isSome = true)
    (recv : receiveState a p = some rs) (at_ : rs.next = .ofNat next) (read : x.d.rcvNxt = rs.next)
    (after : ∀ rs', receiveState a (p ++ .received x :: rest) = some rs' → rs'.next = .ofNat next')
    (up : next ≤ next') (near : edge < next + 2 ^ 31)
    (still : ∀ e ∈ rest, e.tx? = none ∧ e.rx? = none) :
    WindowOffered a (p ++ .received x :: rest) (edge - next') := by
  intro rs' is
  rcases Nat.le_total edge next' with past | inside
  · exact .inl (Nat.sub_eq_zero_of_le past)
  have moved := (offered rs recv).received syn read (k := next' - next) (by omega) (by omega)
  rw [after rs' is, List.append_cons, unsentSpace_quiet _ still, unsentSpace_received]
  rw [at_, ← UInt32.ofNat_add, show next + (next' - next) = next' by omega,
    show edge - next - (next' - next) = edge - next' by omega] at moved
  exact moved.quiet still

/-- The peer's SYN, when we have sent our own or nothing yet. It and what is taken with it move RCV.NXT up to `next'`; the right edge is within the window of
each SYN we sent before, and within the widest a SYN can offer when there is none. -/
theorem WindowOffered.first {x : Rx} {next next' edge : Nat} (fresh : peerSyn p = none) (few : onlySynsSent p = true)
    (syn : peerSyn (p ++ [.received x]) = some x) (start : x.seg.header.seq + 1 = .ofNat next)
    (after : ∀ rs, receiveState a (p ++ [.received x]) = some rs → rs.next = .ofNat next') (up : next ≤ next')
    (near : edge ≤ next + 65535) (ours : ∀ s ∈ ourSyns p, edge ≤ next + s.header.window.toNat) :
    WindowOffered a (p ++ [.received x]) (edge - next') := by
  intro rs is
  rcases Nat.le_total edge next' with past | inside
  · exact .inl (Nat.sub_eq_zero_of_le past)
  rcases none_ : ourSyns p with _ | ⟨s, others⟩
  · exact .inr (.inl ⟨by rw [onlySynsSent_snoc]; exact few, by rw [unsentSpace_received, unsentSpace, ite_eq_left none_]; omega⟩)
  have within := ours s (none_ ▸ List.mem_cons_self)
  have there : (UInt32.ofNat next, s.header.window.toNat) ∈ sentSynWindows (p ++ [.received x]) := by
    rw [sentSynWindows_snoc]
    simp [fresh, syn, none_, start]
  rcases Nat.eq_or_lt_of_le (show next' - next ≤ s.header.window.toNat by omega) with all | room
  · exact .inl (by omega)
  have at_ : rs.next = .ofNat next + .ofNat (next' - next) := by
    rw [after rs is, ← UInt32.ofNat_add, show next + (next' - next) = next' by omega]
  have near' : next' - next < 2 ^ 31 := by omega
  rw [at_]
  exact .inr (.inr ⟨_, List.mem_append_right _ there, _, remainingWindow_add _ room near', rfl, by dsimp only; omega⟩)

/-- An arrival that leaves RCV.NXT and is not the peer's SYN. -/
theorem WindowOffered.unmoved {x : Rx} {window : Nat} (offered : WindowOffered a p window)
    (read : ∀ rs, receiveState a p = some rs → x.d.rcvNxt = rs.next)
    (syn : peerSyn (p ++ [.received x]) = peerSyn p)
    (recv : receiveState a (p ++ [.received x]) = receiveState a p) :
    WindowOffered a (p ++ [.received x]) window := by
  intro rs is
  rw [recv] at is
  have still := offered rs is
  by_cases seen : (peerSyn p).isSome = true
  · simpa [unsentSpace_received] using still.received seen (read rs is) (Nat.zero_le _) (by decide)
  · rw [unsentSpace_received]
    unfold RcvWndOffered at *
    rw [sentAcks_snoc, sentSynWindows_snoc, onlySynsSent_snoc]
    simpa only [syn, seen, Bool.false_eq_true, ite_false] using still

/-- A reset of ours offers nothing. -/
theorem WindowOffered.reset {t : Tx} {window : Nat} (offered : WindowOffered a p window)
    (reset : t.seg.header.flags.rst = true) (syn : t.seg.header.flags.syn = false)
    (recv : receiveState a (p ++ [.sent t]) = receiveState a p) : WindowOffered a (p ++ [.sent t]) window := by
  intro rs is
  rw [recv] at is
  have still := offered rs is
  have syns : ourSyns (p ++ [.sent t]) = ourSyns p := by simp [ourSyns, txs, Event.tx?, Segment.isSyn, syn]
  unfold RcvWndOffered unsentSpace at *
  rw [sentAcks_snoc, sentSynWindows_snoc, onlySynsSent_snoc, syns]
  simpa [reset] using still

/-- A segment of ours. An ACK offers its own window, and the windows offered before stand; before our first SYN
there are none, and then a SYN,ACK goes and offers all of it. -/
theorem WindowOffered.sent {t : Tx} {window old : Nat} (offered : WindowOffered a p old)
    (recv : receiveState a (p ++ [.sent t]) = receiveState a p) (reset : t.seg.header.flags.rst = false)
    (acks : t.seg.header.flags.ack = true → ∀ rs, receiveState a p = some rs → t.seg.header.ack = rs.next)
    (first : ourSyns p = [] → t.seg.isSyn = true ∧ t.seg.header.flags.ack = true ∧ window ≤ t.seg.header.window.toNat)
    (holds : window ≤ old ∨ t.seg.header.flags.ack = true ∧
      window ≤ if t.seg.isSyn = true then t.seg.header.window.toNat
        else t.seg.header.window.toNat * 2 ^ rcvShiftNow a p) :
    WindowOffered a (p ++ [.sent t]) window := by
  intro rs is
  rw [recv] at is
  have own (ack : t.seg.header.flags.ack = true) (le : window ≤ if t.seg.isSyn = true then t.seg.header.window.toNat
      else t.seg.header.window.toNat * 2 ^ rcvShiftNow a p) :
      RcvWndOffered (unsentSpace (p ++ [.sent t])) a (p ++ [.sent t]) rs.next window :=
    .of_window (by rw [sentAcks_snoc]; simp [ack, reset, acks ack rs is]) le
  by_cases none_ : ourSyns p = []
  · obtain ⟨syn, ack, le⟩ := first none_
    exact own ack (by simpa [syn] using le)
  rcases holds with small | ⟨ack, le⟩
  swap
  · exact own ack le
  rcases offered rs is with zero | ⟨-, le⟩ | ⟨w, there, left, at_, begins, le⟩
  · exact .inl (by omega)
  · rw [unsentSpace, ite_eq_right none_] at le
    exact .inl (by omega)
  · by_cases ack : t.seg.header.flags.ack = true
    · rcases List.mem_append.mp there with acked | syn
      · obtain ⟨n, room⟩ := left
        obtain rfl : n = rs.next := begins
        refine .of_window (List.mem_append_left _ ?_) (small.trans le)
        rw [sentAcks_snoc]
        simp only [ack, reset, acks ack rs is, Bool.not_false, Bool.and_true, ite_true]
        exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨w, acked, at_⟩)
      · exact .inr (.inr ⟨w, List.mem_append_right _ (by rwa [sentSynWindows_snoc]), left, at_, begins, small.trans le⟩)
    · refine .inr (.inr ⟨w, ?_, left, at_, begins, small.trans le⟩)
      rw [sentAcks_snoc, sentSynWindows_snoc]
      simpa [ack] using there

end TcpLayerTopInv
