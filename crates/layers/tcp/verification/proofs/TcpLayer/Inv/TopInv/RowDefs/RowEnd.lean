import TcpLayer.Inv.TopInv.RowDefs.ClosedRow

/-! # What a CLOSED row says of its connection's end

`RowEnd` is `ClosedRowOk` for a CLOSED row against the last connection log of its name, and
that a row no OPEN named is empty. It says nothing of an open row: that such a row records no
end, and is released when its application gave the connection up, is
`RowMatchesInc.release_orphaned`. The frames:

* `RowEnd.of_open`: an open row;
* `RowEnd.of_kept`: the row keeps what the clause reads, against the same log;
* `RowEnd.of_closing`: an open row closes and keeps its octets;
* `RowEnd.of_dropped`: the application's ABORT closes it;
* `RowEnd.of_closed_refused`, `RowEnd.of_closed_read`: the calls on a CLOSED row;
* `held_of_match`: the octets and the FIN that `RowEnd.of_closing` asks for. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

/-- The application gave the connection of `inc` up (`Entry.discards`). -/
def gaveUp (inc : Inc Msg) : Bool := (entries inc.log).any Entry.discards

theorem mem_prefixes_split {α : Type} (before after : List α) (e : α) :
    (before, e) ∈ prefixes (before ++ e :: after) := by
  unfold prefixes
  rw [prefixesAux_append]
  exact List.mem_append_right _ (by simp [prefixesAux])

private theorem proj_split (before after : List (Entry Msg)) :
    proj (before ++ after) = proj before ++ proj after := by
  unfold proj; exact List.filterMap_append

private theorem ended_of_prefix (before after : List Event) (over : ended before = true) :
    ended (before ++ after) = true := by
  induction after using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton after e ih =>
    unfold ended at ih ⊢
    rw [← List.append_assoc, withPrefix_snoc_inv, List.any_append, ih, Bool.true_or]

/-- A log not ended before its last protocol event has only `entryAfterEnd` after its end, when
that event's step logged nothing else after it. -/
theorem after_end_of_last {tr es before after : List (Entry Msg)} {p : List Event} {z : Event}
    (split : tr ++ es = before ++ after) (events : proj (tr ++ es) = p ++ [z])
    (live : ended p = false) (last : LastEvent es) (over : ended (proj before) = true) :
    ∀ x ∈ after, entryAfterEnd x = true := by
  have silent : proj after = [] := by
    rcases List.eq_nil_or_concat (proj after) with none | ⟨q, y, some_⟩
    · exact none
    · rw [split, proj_split, some_, List.concat_eq_append, ← List.append_assoc] at events
      have same := (List.append_inj' events rfl).1
      rw [← same, ended_of_prefix _ _ over] at live
      cases live
  have quiet : ∀ x ∈ after, x.event? = none := by
    unfold proj at silent
    exact List.filterMap_eq_nil_iff.mp silent
  obtain ⟨es1, final, es2, rfl, event, rest⟩ := last
  have absent : final ∉ after := fun listed => by rw [quiet final listed] at event; cases event
  rw [← List.append_assoc] at split
  rcases List.append_eq_append_iff.mp split with ⟨c, _, tail⟩ | ⟨c, _, tail⟩
  · cases c with
    | nil => exact (absent (by rw [List.nil_append] at tail; rw [← tail]; simp)).elim
    | cons y c =>
      rw [List.cons_append, List.cons.injEq] at tail
      intro x listed
      exact List.all_eq_true.mp rest x (by rw [tail.2]; exact List.mem_append_right _ listed)
  · exact (absent (by rw [tail]; simp)).elim

/-- An entry that may follow the end keeps the rule. -/
theorem after_end_snoc {tr : List (Entry Msg)} {e : Entry Msg}
    (old : ∀ before after, tr = before ++ after → ended (proj before) = true →
      ∀ x ∈ after, entryAfterEnd x = true)
    (may : entryAfterEnd e = true) (before after : List (Entry Msg))
    (split : tr ++ [e] = before ++ after) (over : ended (proj before) = true) :
    ∀ x ∈ after, entryAfterEnd x = true := by
  rcases List.eq_nil_or_concat after with rfl | ⟨init, y, rfl⟩
  · exact fun _ listed => nomatch listed
  · rw [List.concat_eq_append, ← List.append_assoc] at split
    obtain ⟨front, same⟩ := List.append_inj' split rfl
    obtain rfl : e = y := by simpa using same
    intro x listed
    rw [List.concat_eq_append, List.mem_append, List.mem_singleton] at listed
    rcases listed with prior | rfl
    · exact old before init front over x prior
    · exact may

theorem gaveUp_append {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (log : entries inc'.log = entries inc.log ++ es) (quiet : es.any Entry.discards = false) :
    gaveUp inc' = gaveUp inc := by
  unfold gaveUp
  rw [log, List.any_append, quiet, Bool.or_false]

/-- The log `inc` has an OPEN, unless a SYN in TIME-WAIT reopened its connection in the same record,
whose log starts with that SYN; this host gives such a SYN to a listener. A log that began afresh after
an end has none. -/
def Begun (inc : Inc Msg) : Prop :=
  inc.start.isReopened = false → (entries inc.log).any Entry.openCall = true

/-- The frame: what a log takes later leaves it begun. -/
theorem Begun.append {inc inc' : Inc Msg} {es : List (Entry Msg)} (old : Begun inc)
    (log : entries inc'.log = entries inc.log ++ es) (start : inc'.start = inc.start := by rfl) :
    Begun inc' := fun first => by
  rw [log, List.any_append, old (by rw [← start]; exact first), Bool.true_or]

section

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {lwB : PoolProofs.Lawful bR bM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}

/-- `RowEnd` against one connection log. -/
structure RowEndOk (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn Bf Rn) (inc : Inc Msg) :
    Prop where
  closed : ClosedRowOk lwB row inc
  /-- The log did not end toward LISTEN: a row back in LISTEN is not CLOSED, and its CLOSE ends
  the log it began there. -/
  not_back : nextStart inc.toConn ≠ .listen
  /-- The log is the one the row was open with, not one begun afresh after it. -/
  begun : Begun inc

/-- The clause of a row and its record `L`. -/
structure RowEnd (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn Bf Rn) (L : List (Inc Msg)) :
    Prop where
  /-- The clause against the last connection log of the name an OPEN gave the row. -/
  against : row.state = .Closed → row.generation ≠ 0#u64 → ∀ inc, L.getLast? = some inc →
    RowEndOk lwB row inc
  /-- A CLOSED row that no OPEN gave a name since it was settled keeps nothing. -/
  fresh : row.state = .Closed → row.generation = 0#u64 →
    row.recv_buffer.len = 0#usize ∧ row.recv.fin = false ∧ row.incarnation.ended = none

theorem RowEnd.of_open {L : List (Inc Msg)} (live : row.state ≠ .Closed) : RowEnd lwB row L :=
  ⟨fun closed => (live closed).elim, fun closed => (live closed).elim⟩

/-- A record with no log yet. -/
theorem RowEnd.of_empty {L : List (Inc Msg)} (old : RowEnd lwB row L) : RowEnd lwB row [] :=
  ⟨fun _ _ _ last => (nomatch last), old.fresh⟩

/-- A row with a four-tuple is open. -/
theorem RowEnd.of_four {L : List (Inc Msg)} (four : HasFourTuple row.state) : RowEnd lwB row L :=
  .of_open fun closed => by rw [closed] at four; exact four

theorem RowEnd.of_listen {L : List (Inc Msg)} (listening : row.state = .Listen) :
    RowEnd lwB row L :=
  .of_open fun closed => nomatch listening.symm.trans closed

/-- The row keeps its unread octets, the peer's FIN, the end and the release. -/
theorem RowEndOk.of_bytes (old : RowEndOk lwB row inc)
    (len : row'.recv_buffer.len = row.recv_buffer.len)
    (bytes : ∀ k, k < row.recv_buffer.len.val →
      ringByteAt lwB row'.recv_buffer k = ringByteAt lwB row.recv_buffer k)
    (fin : row'.incarnation.recv.fin = row.incarnation.recv.fin)
    (ended : row'.incarnation.ended = row.incarnation.ended)
    (orphaned : row'.orphaned = row.orphaned) : RowEndOk lwB row' inc where
  closed := by
    obtain ⟨held, dropped⟩ := old.closed
    refine ⟨fun hold current => ?_, fun gone current => ?_⟩
    · have keeps := held hold (orphaned.symm.trans current)
      exact
        { octets := by rw [len]; exact keeps.octets
          bytes := by
            rw [len]
            intro k lt
            rw [bytes k lt]
            exact keeps.bytes k lt
          fin := keeps.fin.trans fin.symm
          why := by
            have why := keeps.why
            rw [ended]
            cases h : row.incarnation.ended with
            | none => rw [h] at why; exact fun noFin => why (fin.symm.trans noFin)
            | some e => rw [h] at why; exact why
          reset := by rw [ended]; exact keeps.reset
          told := by rw [ended]; exact keeps.told
          after_end := keeps.after_end }
    · rw [len, ended]
      obtain ⟨zero, noFin, none⟩ := dropped gone (orphaned.symm.trans current)
      exact ⟨zero, fin.trans noFin, none⟩
  not_back := old.not_back
  begun := old.begun

/-- The row keeps its receive buffer, the peer's FIN, the end and the release. -/
theorem RowEndOk.of_kept (old : RowEndOk lwB row inc)
    (buffer : row'.recv_buffer = row.recv_buffer)
    (fin : row'.incarnation.recv.fin = row.incarnation.recv.fin)
    (ended : row'.incarnation.ended = row.incarnation.ended)
    (orphaned : row'.orphaned = row.orphaned) : RowEndOk lwB row' inc :=
  old.of_bytes (by rw [buffer]) (fun _ _ => by rw [buffer]) fin ended orphaned

/-- The next start of a log reads its protocol events only. -/
theorem nextStart_of_proto (same : inc'.proto = inc.proto) :
    nextStart inc'.toConn = nextStart inc.toConn := by
  have same' : inc'.toConn.proto = inc.toConn.proto := same
  unfold nextStart
  rw [same']

theorem RowEnd.of_bytes {L : List (Inc Msg)} (old : RowEnd lwB row L)
    (len : row'.recv_buffer.len = row.recv_buffer.len)
    (bytes : ∀ k, k < row.recv_buffer.len.val →
      ringByteAt lwB row'.recv_buffer k = ringByteAt lwB row.recv_buffer k)
    (fin : row'.incarnation.recv.fin = row.incarnation.recv.fin)
    (ended : row'.incarnation.ended = row.incarnation.ended)
    (orphaned : row'.orphaned = row.orphaned)
    (state : row'.state = .Closed → row.state = .Closed)
    (generation : row'.generation = row.generation) : RowEnd lwB row' L where
  against closed numbered inc last :=
    (old.against (state closed) (generation ▸ numbered) inc last).of_bytes len bytes fin ended orphaned
  fresh closed zero := by
    obtain ⟨empty, noFin, none⟩ := old.fresh (state closed) (generation.symm.trans zero)
    exact ⟨len.trans empty, fin.trans noFin, ended.trans none⟩

theorem RowEnd.of_kept {L : List (Inc Msg)} (old : RowEnd lwB row L)
    (buffer : row'.recv_buffer = row.recv_buffer)
    (fin : row'.incarnation.recv.fin = row.incarnation.recv.fin)
    (ended : row'.incarnation.ended = row.incarnation.ended)
    (orphaned : row'.orphaned = row.orphaned)
    (state : row'.state = .Closed → row.state = .Closed)
    (generation : row'.generation = row.generation) : RowEnd lwB row' L :=
  old.of_bytes (by rw [buffer]) (fun _ _ => by rw [buffer]) fin ended orphaned state generation

/-- The clause against a record that ends with `inc`. -/
theorem RowEnd.snoc {init : List (Inc Msg)} (last : RowEndOk lwB row inc)
    (fresh : row.state = .Closed → row.generation = 0#u64 →
      row.recv_buffer.len = 0#usize ∧ row.recv.fin = false ∧ row.incarnation.ended = none) :
    RowEnd lwB row (init ++ [inc]) := by
  refine ⟨fun _ _ inc0 isLast => ?_, fresh⟩
  have same : inc = inc0 := Option.some.inj (by simpa using isLast)
  exact same ▸ last

theorem RowEnd.last {init : List (Inc Msg)} (ok : RowEnd lwB row (init ++ [inc]))
    (closed : row.state = .Closed) (numbered : row.generation ≠ 0#u64) : RowEndOk lwB row inc :=
  ok.against closed numbered inc (by simp)

/-- A row no OPEN numbered: nothing is left in it. -/
theorem RowEnd.of_unnumbered {L : List (Inc Msg)} (zero : row.generation = 0#u64)
    (fresh : row.recv_buffer.len = 0#usize ∧ row.recv.fin = false ∧ row.incarnation.ended = none) :
    RowEnd lwB row L :=
  ⟨fun _ numbered => (numbered zero).elim, fun _ _ => fresh⟩

/-- A connection the application gave up is on a released row while the row is open: its log
has no ABORT, which would have closed the row. -/
theorem released_of_match {deviceMtu : U32}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (gave : gaveUp inc = true) :
    row.orphaned = true := by
  refine hm.release_orphaned.1 ?_
  have noAbort := hm.no_abort_call
  unfold gaveUp at gave
  unfold releasedIn
  rw [List.any_eq_true] at gave ⊢
  rw [List.any_eq_false] at noAbort
  obtain ⟨e, listed, given⟩ := gave
  refine ⟨e, listed, ?_⟩
  have quiet := noAbort e listed
  cases e with
  | user t c => cases c <;> first | rfl | exact absurd rfl quiet | cases given
  | reclaimed t => exact absurd rfl quiet
  | _ => cases given

/-- The connection of an open row was begun: `live_sync` for one with a four-tuple,
`listening_eq` for a listener. -/
theorem begun_of_match {deviceMtu : U32}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (open_ : row.state ≠ .Closed) : Begun inc := by
  by_cases listen : row.state = .Listen
  · have waits := hm.listening_eq
    rw [listen] at waits
    unfold listening at waits
    simp only [Bool.and_eq_true] at waits
    have latest := beq_iff_eq.mp waits.1.1.1
    unfold lastCall at latest
    obtain ⟨e, member, read⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? latest)
    refine fun _ => List.any_eq_true.mpr ⟨e, List.mem_reverse.mp member, ?_⟩
    cases e with
    | user _ c => cases c <;> first | rfl | cases read
    | _ => cases read
  · have four : HasFourTuple row.state := by
      cases state : row.state <;> trivial
    have live := (hm.live_sync four).1
    unfold connectionLive at live
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at live
    exact fun first => live.1.resolve_right fun reopened => nomatch first.symm.trans reopened.1

/-- A live connection whose log never ended has no RECEIVE told an end: only a RECEIVE after
the end is (`RefusedOk`). -/
theorem no_end_told {net : Network} {a : Agreed} {tr : List (Entry Msg)} {reopened : Bool}
    (calls : RefusedOk net a tr reopened) (live : ended (proj tr) = false)
    {t : Nat} {d : Bytes} {e : CallError} (listed : Entry.refused t (.receive d) e ∈ tr) :
    e.isEnd = false := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem listed
  have rule := calls (before, .refused t (.receive d) e)
    (mem_prefixes_split before after _)
  cases isEnd : e.isEnd with
  | false => rfl
  | true =>
    have held : heldAfterEnd before = true := by
      cases e <;> first | exact (show EndReportOk a before _ from rule).1 | cases isEnd
    have over : ended (proj before) = true := by
      unfold heldAfterEnd at held
      exact (Bool.and_eq_true _ _ |>.mp held).1
    rw [proj_split, ended_of_prefix _ _ over] at live
    cases live

/-- What the peer's octets and FIN were is the same in the two logs, and so is what the
application was given. A deletion, a reset, a timeout or an ICMP error changes none of it. -/
structure SameReceived (inc inc' : Inc Msg) : Prop where
  octets : rcvdData inc'.agreed inc'.proto = rcvdData inc.agreed inc.proto
  peer : peerOctets inc'.agreed inc'.proto = peerOctets inc.agreed inc.proto
  accepted : acceptedBytes inc'.agreed inc'.proto = acceptedBytes inc.agreed inc.proto
  fin : peerFinSeq inc'.agreed inc'.proto = peerFinSeq inc.agreed inc.proto
  given : receivedStream (entries inc'.log) = receivedStream (entries inc.log)

/-- What a synchronized row holds unread, from its match. -/
theorem held_of_match {deviceMtu : U32}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (synced : row.state ≠ .SynSent) :
    rcvdData inc.agreed inc.proto =
        (receivedStream (entries inc.log)).length + row.recv_buffer.len.val ∧
      (¬ LetGo row → ∀ k, k < row.recv_buffer.len.val →
        let at_ := (receivedStream (entries inc.log)).length + k
        let b := ringByteAt lwB row.recv_buffer k
        (peerOctets inc.agreed inc.proto)[at_]? = some (some b) ∧
          (at_, b) ∈ acceptedBytes inc.agreed inc.proto) ∧
      (peerFinSeq inc.agreed inc.proto).isSome = row.recv.fin := by
  obtain ⟨_, _, _, _, _, fin, _⟩ := hm.rcv_sync four synced
  obtain ⟨octets, _, _, bytes⟩ := hm.recv_buf_bytes four synced
  exact ⟨octets, bytes, fin⟩

/-- An open row closes and keeps the octets and the FIN it has, its log growing by entries
that give nothing up and tell no RECEIVE an end. The step gives why (`why`), as the row
records it and the log has it. -/
theorem RowEnd.of_closing {init' : List (Inc Msg)} {es : List (Entry Msg)}
    (begun : Begun inc)
    (gaveBefore : gaveUp inc = true → row.orphaned = true)
    (held : rcvdData inc.agreed inc.proto =
        (receivedStream (entries inc.log)).length + row.recv_buffer.len.val ∧
      (¬ LetGo row → ∀ k, k < row.recv_buffer.len.val →
        let at_ := (receivedStream (entries inc.log)).length + k
        let b := ringByteAt lwB row.recv_buffer k
        (peerOctets inc.agreed inc.proto)[at_]? = some (some b) ∧
          (at_, b) ∈ acceptedBytes inc.agreed inc.proto) ∧
      (peerFinSeq inc.agreed inc.proto).isSome = row.recv.fin)
    (same : SameReceived inc inc')
    (buffer : row'.recv_buffer = row.recv_buffer)
    (fin : row'.incarnation.recv.fin = row.incarnation.recv.fin)
    (orphaned : row'.orphaned = row.orphaned)
    (over : ended inc'.proto = true)
    (log : entries inc'.log = entries inc.log ++ es)
    {p : List Event} {z : Event} (before : ended p = false) (proto : inc'.proto = p ++ [z])
    (last : LastEvent es)
    (quiet : es.any Entry.discards = false)
    (untold : ∀ t d e, Entry.refused t (.receive d) e ∈ entries inc'.log → e.isEnd = false)
    (why : match row'.incarnation.ended with
      | some e => ∃ e', endError e = some e' ∧ endsWith inc'.agreed inc'.proto e' = true
      | none => row'.recv.fin = false → ∀ e, e.isEnd = true →
          endsWith inc'.agreed inc'.proto e = false)
    (reset : row'.incarnation.ended = some .ConnectionReset →
      (sndState inc'.agreed inc'.proto).synAcked = true)
    (notBack : nextStart inc'.toConn ≠ .listen) (numbered : row'.generation ≠ 0#u64)
    (start : inc'.start = inc.start := by rfl) :
    RowEnd lwB row' (init' ++ [inc']) := by
  have live (current : row'.orphaned = false) : heldAfterEnd (entries inc'.log) = true := by
    have over' : ended (proj (entries inc'.log)) = true := over
    have gave : gaveUp inc' = false := by
      rw [gaveUp_append log quiet]
      cases given : gaveUp inc with
      | false => rfl
      | true => exact nomatch (gaveBefore given).symm.trans (orphaned.symm.trans current)
    unfold heldAfterEnd
    unfold gaveUp at gave
    rw [over', gave]
    rfl
  refine .snoc ⟨⟨fun _ current => ?_, fun gone current => ?_⟩, notBack, begun.append log start⟩
    fun _ zero => (numbered zero).elim
  · exact
      { octets := by rw [same.octets, same.given, buffer]; exact held.1
        bytes := by
          rw [same.peer, same.accepted, same.given, buffer]
          exact held.2.1 (LetGo.not_of_held (orphaned.symm.trans current))
        fin := by rw [same.fin]; exact held.2.2.trans fin.symm
        why := why
        reset := reset
        told := fun t d e listed isEnd => by rw [untold t d e listed] at isEnd; cases isEnd
        after_end := fun front rest split =>
          after_end_of_last (log.symm.trans split)
            (by rw [← log]; exact proto) before last }
  · exact nomatch gone.symm.trans (live current)

/-- The application's ABORT closes the row and empties it. -/
theorem RowEnd.of_dropped {init : List (Inc Msg)} (gone : gaveUp inc' = true) (len : row'.recv_buffer.len = 0#usize)
    (fin : row'.recv.fin = false) (none : row'.incarnation.ended = none)
    (notBack : nextStart inc'.toConn ≠ .listen) (begun : Begun inc') :
    RowEnd lwB row' (init ++ [inc']) :=
  .snoc ⟨⟨fun held => absurd held (by
        unfold heldAfterEnd
        unfold gaveUp at gone
        rw [gone, Bool.not_true, Bool.and_false]
        exact Bool.false_ne_true),
      fun _ _ => ⟨len, fin, none⟩⟩, notBack, begun⟩ fun _ _ => ⟨len, fin, none⟩

/-- The application's RELEASE closes the row, or closes it later: no name is left to ask. -/
theorem RowEnd.of_released {init : List (Inc Msg)} (gone : gaveUp inc' = true)
    (owner : row'.orphaned = true) (notBack : nextStart inc'.toConn ≠ .listen)
    (begun : Begun inc') (numbered : row'.generation ≠ 0#u64) : RowEnd lwB row' (init ++ [inc']) :=
  .snoc ⟨⟨fun held => absurd held (by
        unfold heldAfterEnd
        unfold gaveUp at gone
        rw [gone, Bool.not_true, Bool.and_false]
        exact Bool.false_ne_true),
      fun _ kept => nomatch owner.symm.trans kept⟩, notBack, begun⟩ fun _ zero => (numbered zero).elim

/-- A call on a CLOSED row is refused and the row keeps what it has. A RECEIVE told an end
was told the row's (`told`). -/
theorem RowEnd.of_closed_refused {init init' : List (Inc Msg)} {t : Nat} {c : UserCall}
    {why : CallError} (old : RowEnd lwB row (init ++ [inc])) (closed : row.state = .Closed)
    (numbered : row.generation ≠ 0#u64)
    (buffer : row'.recv_buffer = row.recv_buffer)
    (fin : row'.incarnation.recv.fin = row.incarnation.recv.fin)
    (ended : row'.incarnation.ended = row.incarnation.ended)
    (orphaned : row'.orphaned = row.orphaned)
    (generation : row'.generation = row.generation) (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.refused t c why])
    (told : ∀ d, c = .receive d → why.isEnd = true →
      row.incarnation.ended.bind endError = some why)
    (may : entryAfterEnd (.refused t c why) = true)
    (start : inc'.start = inc.start := by rfl) :
    RowEnd lwB row' (init' ++ [inc']) := by
  have proto : inc'.proto = inc.proto := by
    unfold Conn.proto
    rw [log, proj_split]
    exact List.append_nil _
  have given : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    rw [log, receivedStream_append']
    exact List.append_nil _
  have hold : heldAfterEnd (entries inc'.log) = heldAfterEnd (entries inc.log) := by
    unfold heldAfterEnd
    have same : proj (entries inc'.log) = proj (entries inc.log) := proto
    rw [same, log, List.any_append]
    simp [Entry.discards]
  have kept := ((old.last closed numbered).of_kept buffer fin ended orphaned).closed
  refine .snoc ⟨⟨fun held current => ?_, fun gone => kept.dropped (hold.symm.trans gone)⟩,
    by rw [nextStart_of_proto proto]; exact (old.last closed numbered).not_back,
    (old.last closed numbered).begun.append log start⟩
    (old.of_kept buffer fin ended orphaned (fun _ => closed) generation).fresh
  have keeps := kept.held (hold.symm.trans held) current
  exact
    { octets := by rw [proto, agreed, given]; exact keeps.octets
      bytes := by rw [proto, agreed, given]; exact keeps.bytes
      fin := by rw [proto, agreed]; exact keeps.fin
      why := by rw [proto, agreed]; exact keeps.why
      reset := by rw [proto, agreed]; exact keeps.reset
      told := by
        intro t' d e listed isEnd
        rw [log, List.mem_append, List.mem_singleton] at listed
        rcases listed with before | now
        · exact keeps.told t' d e before isEnd
        · cases now
          rw [ended]
          exact told d rfl isEnd
      after_end := by rw [log]; exact after_end_snoc keeps.after_end may }

/-- A RECEIVE on a CLOSED row gives its first octets `d`. -/
theorem RowEnd.of_closed_read {init init' : List (Inc Msg)} {t : Nat} {d : Bytes}
    (old : RowEnd lwB row (init ++ [inc])) (closed : row.state = .Closed)
    (numbered : row.generation ≠ 0#u64)
    (length : d.length + row'.recv_buffer.len.val = row.recv_buffer.len.val)
    (bytes : ∀ k, k < row'.recv_buffer.len.val →
      ringByteAt lwB row'.recv_buffer k = ringByteAt lwB row.recv_buffer (d.length + k))
    (fin : row'.incarnation.recv.fin = row.incarnation.recv.fin)
    (ended : row'.incarnation.ended = row.incarnation.ended)
    (orphaned : row'.orphaned = row.orphaned)
    (generation : row'.generation = row.generation) (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.user t (.receive d)])
    (start : inc'.start = inc.start := by rfl) :
    RowEnd lwB row' (init' ++ [inc']) := by
  have proto : inc'.proto = inc.proto := by
    unfold Conn.proto
    rw [log, proj_split]
    exact List.append_nil _
  have given : (receivedStream (entries inc'.log)).length =
      (receivedStream (entries inc.log)).length + d.length := by
    rw [log, receivedStream_append', List.length_append]
    simp [receivedStream]
  have hold : heldAfterEnd (entries inc'.log) = heldAfterEnd (entries inc.log) := by
    unfold heldAfterEnd
    have same : proj (entries inc'.log) = proj (entries inc.log) := proto
    rw [same, log, List.any_append]
    simp [Entry.discards]
  have before := (old.last closed numbered).closed
  refine .snoc ⟨⟨fun held current => ?_, fun gone current => ?_⟩,
    by rw [nextStart_of_proto proto]; exact (old.last closed numbered).not_back,
    (old.last closed numbered).begun.append log start⟩
    fun _ zero => (numbered (generation.symm.trans zero)).elim
  · have keeps := before.held (hold.symm.trans held) (orphaned.symm.trans current)
    exact
      { octets := by
          have := keeps.octets
          rw [proto, agreed, given]
          omega
        bytes := by
          intro k lt
          have old := keeps.bytes (d.length + k) (by omega)
          rw [proto, agreed, given, bytes k lt, Nat.add_assoc]
          exact old
        fin := by rw [proto, agreed]; exact keeps.fin.trans fin.symm
        why := by
          have why := keeps.why
          rw [proto, agreed, ended]
          cases h : row.incarnation.ended with
          | none => rw [h] at why; exact fun noFin => why (fin.symm.trans noFin)
          | some e => rw [h] at why; exact why
        reset := by rw [proto, agreed, ended]; exact keeps.reset
        told := by
          intro t' d' e listed isEnd
          rw [log, List.mem_append, List.mem_singleton] at listed
          rcases listed with before | now
          · rw [ended]; exact keeps.told t' d' e before isEnd
          · cases now
        after_end := by rw [log]; exact after_end_snoc keeps.after_end rfl }
  · obtain ⟨len, noFin, none⟩ := before.dropped (hold.symm.trans gone) (orphaned.symm.trans current)
    have zero : row.recv_buffer.len.val = 0 := by rw [len]; rfl
    exact ⟨UScalar.eq_of_val_eq (by change _ = 0; omega), fin.trans noFin, ended.trans none⟩

/-- `RowEnd` of the row a step leaves, from that of the row before: the row stays open, or it
keeps what the clause reads. A step that closes the row gives the clause itself. -/
macro "row_end_kept" : tactic =>
  `(tactic| (intro oldEnd; first
    | exact oldEnd
    | exact TcpLayerTopInv.RowEnd.of_four (by assumption)
    | exact TcpLayerTopInv.RowEnd.of_four (by trivial)
    | exact TcpLayerTopInv.RowEnd.of_listen (by first | assumption | rfl)
    | exact TcpLayerTopInv.RowEnd.of_open (by assumption)
    | exact TcpLayerTopInv.RowEnd.of_kept oldEnd rfl rfl rfl rfl id rfl))

end

#print axioms RowEnd.of_closed_refused
#print axioms RowEnd.of_closed_read
#print axioms RowEnd.of_kept
#print axioms released_of_match
#print axioms RowEnd.of_closing
#print axioms RowEnd.of_dropped
#print axioms no_end_told
#print axioms held_of_match

end TcpLayerTopInv
