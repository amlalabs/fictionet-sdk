import TcpLayer.Lemmas.ReceiveGives.Carried
import TcpLayer.Lemmas.ReceiveGives.Quiet

/-! # A connection that has not begun has no octet

A connection begins with its OPEN, or with the first segment that it processes. RFC 9293 takes no SEND before the OPEN or in LISTEN
(3.10.2), and a RECEIVE gives what processed segments brought (3.10.7.4). So a log that has neither has no octet, given or received
(`none_unbegun`); nor has a connection that only starts while no segment comes and no OPEN passes (`Still`, `none_at_start`), though it
may take over the OPEN of a LISTEN. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}

/-- The event is no arrival and no OPEN. -/
def Still (e : Ev M) : Prop := e.isOpen = false ∧ e.isRebuilt = false ∧ ∀ x m, e ≠ .entry (.received x m)

/-- The connection has not begun: its log has no OPEN and no segment that it processed. -/
def Unbegun (log : List (Entry M)) : Prop := ∀ e ∈ log, e.openCall = false ∧ ∀ x m, e = .received x m → x.d.action ≠ .process

theorem Unbegun.append {l l' : List (Entry M)} (first : Unbegun l) (then_ : Unbegun l') : Unbegun (l ++ l') := fun e here =>
  (List.mem_append.mp here).elim (first e) (then_ e)

theorem unbegun_of_still {es : List (Ev M)} (still : ∀ e ∈ es, Still e) : Unbegun (entries es) := fun e listed => by
  obtain ⟨v, inside, of_⟩ := mem_entries.mp listed
  obtain ⟨noOpen, whole, noArrival⟩ := still v inside
  cases v with
  | entry e' =>
    obtain rfl := List.mem_singleton.mp of_
    refine ⟨?_, fun x m is => (noArrival x m (is ▸ rfl)).elim⟩
    cases e with
    | user _ call => cases call <;> first | rfl | cases noOpen
    | _ => rfl
  | dropped => cases of_
  | reset =>
    obtain rfl := List.mem_singleton.mp of_
    exact ⟨rfl, by simp⟩
  | rebuilt => cases whole

private theorem actively_stays {before more : List (Entry M)} (none_ : ∀ e ∈ more, e.openCall = false) :
    openedActively (before ++ more) = openedActively before := by
  unfold openedActively
  rw [lastCall_append, show lastCall more _ = none from ?_, Option.none_or]
  unfold lastCall
  rw [List.filterMap_eq_nil_iff.mpr ?_]; · rfl
  intro e member
  have := none_ e (List.mem_reverse.mp member)
  cases e with
  | user _ call => cases call <;> first | rfl | cases this
  | _ => rfl

section Step

variable {net : Network} {a : Agreed} {before after : List (Entry M)} {reopened handedOff cookie : Bool}
  {staleOffer : Nat → List (Option Bool)}

/-- A connection sends its SYN from the start only after an active OPEN: an initial one is sent "for an active OPEN" alone, and a
<SYN,ACK> answers a SYN (RFC 9293 3.10.1, 3.10.7.2). -/
theorem active_of_syn {x : Tx} {m : SendMore}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (before ++ .sent x m :: after) reopened staleOffer handedOff cookie)
    (start : isStartPhase (proj before) = true) (syn : x.seg.isSyn = true) : openedActively before = true := by
  have event : (proj before, Event.sent x) ∈ withPrefix (proj (before ++ .sent x m :: after)) := by
    rw [proj_append]; exact mem_withPrefix_split _ _ _
  obtain ⟨_, _, _, _, _, synAck, _⟩ := (trace.valid_trace.event_ok event).sent_rules
  cases ack : x.seg.header.flags.ack with
  | false => exact trace.syn_requires_open _ (mem_prefixes_split _ _ _) (by simp_all [Segment.isInitialSyn, Segment.isSyn])
  | true =>
    have := (synAck syn ack).1
    simp_all [isStartPhase]

/-- It processes nothing in the start but a SYN without an ACK (RFC 9293 3.10.7.2). -/
theorem initial_of_processed {x : Rx} {m : RecvMore}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (before ++ .received x m :: after) reopened staleOffer handedOff cookie)
    (start : isStartPhase (proj before) = true) (process : x.d.action = .process) : x.seg.isInitialSyn = true := by
  have event : (proj before, Event.received x) ∈ withPrefix (proj (before ++ .received x m :: after)) := by
    rw [proj_append]; exact mem_withPrefix_split _ _ _
  have action := (trace.valid_trace.event_ok event).2.2.2.2.2.2.action
  simp only [ActionOk, beq_iff_eq.mp ((phase_eq_start_iff a _).trans start), process] at action
  unfold Segment.isInitialSyn
  grind

/-- So with no active OPEN only a SYN that the connection processes leaves the start. -/
theorem start_step {e : Entry M}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (before ++ e :: after) reopened staleOffer handedOff cookie)
    (start : isStartPhase (proj before) = true) (passive : openedActively before = false)
    (untaken : ∀ x m, e = .received x m → ¬ (x.seg.isInitialSyn = true ∧ x.d.action = .process)) :
    isStartPhase (proj (before ++ [e])) = true := by
  have none_ : peerSyn (proj [e]) = none ∧ ourSyns (proj [e]) = [] := by
    cases e with
    | received x m =>
      have := fun process => untaken x m rfl ⟨initial_of_processed trace start process, process⟩
      exact ⟨by simpa [proj, Entry.event?, peerSyn, rxs, Event.rx?] using fun _ => this, rfl⟩
    | sent x m =>
      have := mt (active_of_syn trace start) (Bool.eq_false_iff.mp passive)
      simpa [proj, Entry.event?, peerSyn, rxs, ourSyns, txs, Event.rx?, Event.tx?] using this
    | wire v =>
      have shape := trace.1 _ (List.mem_append_right _ List.mem_cons_self)
      cases v <;> first | exact shape.elim | exact ⟨rfl, rfl⟩
    | user t c => cases c <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  have taken : peerSyn (proj before ++ proj [e]) = peerSyn (proj before) := by
    rw [peerSyn, rxs, List.filterMap_append, List.find?_append, ← rxs, ← rxs, ← peerSyn, ← peerSyn, none_.1, Option.or_none]
  have sent : ourSyns (proj before ++ proj [e]) = ourSyns (proj before) := by
    rw [← List.append_nil (ourSyns (proj before)), ← none_.2]; simp [ourSyns, txs]
  rwa [isStartPhase, proj_append, taken, sent]

end Step

/-- While no segment is processed and no OPEN passes, a connection that no active OPEN opened stays in the start. -/
theorem start_stays {net : Network} {a : Agreed} {tr before after : List (Entry M)} {reopened handedOff cookie : Bool}
    {staleOffer : Nat → List (Option Bool)}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (start : isStartPhase (proj before) = true) (passive : openedActively before = false) {more : List (Entry M)}
    (split : tr = before ++ more ++ after) (still : Unbegun more) :
    isStartPhase (proj (before ++ more)) = true := by
  induction more using List.reverseRecOn generalizing after with
  | nil => rwa [List.append_nil]
  | append_singleton more e ih =>
    have calm : Unbegun more := fun e here => still e (List.mem_append_left _ here)
    have split' : tr = (before ++ more) ++ e :: after := by rw [split]; simp
    rw [← List.append_assoc]
    exact start_step (split' ▸ trace) (ih split' calm) ((actively_stays fun e here => (calm e here).1).trans passive)
      fun x m is taken => (still e (List.mem_append_right _ (List.mem_singleton_self _))).2 x m is taken.2

/-- **A connection that was not opened actively and has not got past the start has no octet** while it processes no segment and no OPEN
passes. -/
private theorem none_from_start {net : Network} {a : Agreed} {tr before more after : List (Entry M)} {reopened handedOff cookie : Bool}
    {staleOffer : Nat → List (Option Bool)}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (start : isStartPhase (proj before) = true) (passive : openedActively before = false) (split : tr = before ++ more ++ after)
    (still : Unbegun more) : sendStream more = [] ∧ receivedStream more = [] := by
  have at_ {front : List (Entry M)} {e : Entry M} {rest : List (Entry M)} (cut : more = front ++ e :: rest) :
      tr = (before ++ front) ++ e :: (rest ++ after) ∧ isStartPhase (proj (before ++ front)) = true ∧
        openedActively (before ++ front) = false := by
    have calm : Unbegun front := fun x here => still x (cut ▸ List.mem_append_left _ here)
    have whole : tr = before ++ front ++ e :: (rest ++ after) := by rw [split, cut]; simp
    exact ⟨whole, start_stays trace start passive whole calm, (actively_stays fun x here => (calm x here).1).trans passive⟩
  constructor
  · refine sendStream_nil fun t d urgent push member => ?_
    obtain ⟨front, rest, cut⟩ := List.append_of_mem member
    obtain ⟨whole, started, passive⟩ := at_ cut
    exact Bool.false_ne_true (passive.symm.trans (active_of_send (whole ▸ trace.user_calls_state) started))
  · refine receivedStream_nil fun t d member => ?_
    obtain ⟨front, rest, cut⟩ := List.append_of_mem member
    obtain ⟨whole, started, -⟩ := at_ cut
    have most := (trace.receive_data (before ++ front, .user t (.receive d)) (whole ▸ mem_prefixes_split _ _ _)).1
    dsimp only at most
    rw [rcvdData_of_start started] at most
    exact List.eq_nil_of_length_eq_zero (by omega)

variable {cfgOf : Secret → NamedConfig} {cookies : Option Cookie.Tag} {log : List (HostEv M)} {cs : Nat → List (Inc M)} {nm : Nat} {z : Inc M}
  (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
include reads named

/-- A log that begins afresh or in LISTEN took over no segment and no active OPEN. -/
theorem carried_start {k : Nat} (at_ : (cs nm)[k]? = some z) (fromStart : z.start.isReopened = false) :
    isStartPhase (proj (entries z.carried)) = true ∧ openedActively (entries z.carried) = false := by
  have record := reads.1 nm named
  cases k with
  | zero => rw [(first_of_recReads record at_).2]; exact ⟨rfl, rfl⟩
  | succ k =>
    obtain ⟨b, before⟩ : ∃ b, (cs nm)[k]? = some b :=
      ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)⟩
    obtain ⟨_, ⟨-, how, carried⟩, -⟩ := follows_at none _ k b z record.2.1 before at_
    have inside := List.mem_of_getElem? before
    split at carried
    · rw [carried]; exact ⟨rfl, rfl⟩
    · next start =>
      obtain ⟨front, after, split⟩ := List.append_of_mem inside
      obtain ⟨-, passive, -⟩ := TcpLayerTopRecoverable.listen_start_facts reads named split
        (TcpLayerTopRecoverable.carried_not_ended reads named b inside) (how.elim (·.symm.trans start) And.left)
      rw [listenCarried_eq] at carried
      rw [carried, entries_append, proj_append, settingsCarried_proj, List.append_nil]
      refine ⟨startPrefix_start _ _, (actively_stays fun e listed => ?_).trans passive⟩
      obtain ⟨v, inside, of_⟩ := mem_entries.mp listed
      have set := (List.mem_filter.mp inside).2
      cases v with
      | entry e' | rebuilt e' =>
        obtain rfl := List.mem_singleton.mp of_
        cases e with
        | user _ call => cases call <;> first | rfl | cases set
        | _ => rfl
      | dropped | reset => cases set
    · next start => cases (congrArg Start.isReopened start).symm.trans fromStart
    · exact carried.elim

/-- **A connection that only starts has no octet yet**: no SEND is taken and a RECEIVE gives nothing. -/
theorem none_at_start {k : Nat} (at_ : (cs nm)[k]? = some z) (fromStart : z.start.isReopened = false) {u v : List (Ev M)}
    (own : z.own = u ++ v) (still : ∀ e ∈ u, Still e) :
    sendStream (entries u) = [] ∧ receivedStream (entries u) = [] := by
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 z (List.mem_of_getElem? at_)
  obtain ⟨phase, passive⟩ := carried_start reads named at_ fromStart
  exact none_from_start trace phase passive (after := entries v)
    (by unfold Conn.log; rw [own, entries_append, entries_append, List.append_assoc]) (unbegun_of_still still)

/-- **A connection that has not begun has no octet.** -/
theorem none_unbegun (inside : z ∈ cs nm) {log after : List (Entry M)} (begins : entries z.log = log ++ after) (none_ : Unbegun log) :
    sendStream log = [] ∧ receivedStream log = [] := by
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 z inside
  exact none_from_start trace (before := []) rfl rfl begins none_

end TcpLayerReceiveGives
