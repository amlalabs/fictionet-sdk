import RfcFormTcpHeldCalls
import TcpLayer.Lemmas.ReceiveGives.BeforeOpen
import TcpLayer.Lemmas.ReceiveGives.Told
import TcpLayer.Lemmas.Recoverable.ListenStart
import TcpProtoSpec.ReceiveGives

/-! # A connection log takes over no octet of the program

`carried_streams`, from the rules alone: a log that goes on in LISTEN or reopened takes over settings and what came before
the first segment. In LISTEN no SEND is taken (RFC 9293 3.10.2), and before the ESTABLISHED state no RECEIVE gives an
octet (3.10.7.4). So the octets on a record are those of its logs, one after the other (`octets_of_logs`), and each log has
those of its own events (`log_streams`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpProtoSpec.SendStream (sendStream_append receivedStream_append)

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}

/-- While a connection opened actively lives, its last OPEN stays the active one. -/
theorem active_stays {a : Agreed} {reopened : Bool} {before more after : List (Entry M)}
    (calls : UserCallsStateOk a (before ++ more ++ after) reopened) (active : openedActively before = true)
    (live : ended (proj (before ++ more)) = false) : openedActively (before ++ more) = true := by
  induction more using List.reverseRecOn generalizing after with
  | nil => rwa [List.append_nil]
  | append_singleton more e ih =>
    rw [← List.append_assoc] at calls live ⊢
    rw [proj_append] at live
    have still : ended (proj (before ++ more)) = false := TcpLayerTopRecoverable.ended_prefix_false _ _ live
    have old := ih (after := [e] ++ after) (by rwa [List.append_assoc] at calls) still
    have rule := calls (before ++ more, e) (by rw [List.append_assoc]; exact mem_prefixes_split _ e after)
    unfold openedActively at old ⊢
    rw [lastCall_append]
    cases e with
    | user t call =>
      cases call with
      | openPassive _ =>
        refine (rule ?_).elim
        obtain ⟨_, call, inside, read⟩ := lastCall_some (beq_iff_eq.mp old)
        have opened : (before ++ more).any Entry.openCall = true :=
          List.any_eq_true.mpr ⟨_, inside, by cases call <;> first | rfl | cases read⟩
        exact (Bool.and_eq_true _ _).mpr ⟨(Bool.or_eq_true _ _).mpr (.inl opened), (Bool.not_eq_true' _).mpr still⟩
      | _ => first | exact old | rfl
    | _ => exact old

private theorem opened_either {tr : List (Entry M)} (opened : tr.any Entry.openCall = true) :
    openedActively tr = true ∨ openedPassively tr = true := by
  induction tr using List.reverseRecOn with
  | nil => cases opened
  | append_singleton tr e ih =>
    rw [List.any_append] at opened
    unfold openedActively openedPassively at ih ⊢
    rw [lastCall_append, lastCall_append]
    cases e with
    | user _ call => cases call <;> first | exact .inl rfl | exact .inr rfl | exact ih (by simpa [Entry.openCall] using opened)
    | _ => exact ih (by simpa [Entry.openCall] using opened)

/-- Before the first segment only a connection opened actively takes a SEND: "error: connection does not exist" without an OPEN,
and in LISTEN the rules have none (RFC 9293 3.10.2). -/
theorem active_of_send {a : Agreed} {reopened : Bool} {front after : List (Entry M)} {t : Nat} {d : Bytes} {u p : Bool}
    (calls : UserCallsStateOk a (front ++ .user t (.send d u p) :: after) reopened) (start : isStartPhase (proj front) = true) :
    openedActively front = true := by
  obtain ⟨open_, -, notListening⟩ := calls (front, .user t (.send d u p)) (mem_prefixes_split front _ _)
  unfold connectionLive at open_
  rw [show (phase a (proj front) != .start) = false by rw [bne, phase_eq_start_iff, start]; rfl,
    Bool.and_false, Bool.or_false, Bool.and_eq_true] at open_
  obtain ⟨noPeer, noOwn⟩ := (Bool.and_eq_true _ _).mp start
  exact (opened_either open_.1).resolve_right fun passive =>
    Bool.false_ne_true (notListening.symm.trans ((Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨passive, open_.2⟩, noPeer⟩, noOwn⟩))

/-- What a log takes over from one that went back to LISTEN has no SEND. -/
private theorem no_send_before {cookies : Option Cookie.Tag} {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat} (named : nm ∈ names log) {b : Inc M}
    (inside : b ∈ cs nm) (back : nextStart b.toConn = .listen) :
    sendStream (entries (startPrefix b.agreed b.log)) = [] := by
  obtain ⟨before, after, split⟩ := List.append_of_mem inside
  obtain ⟨start, passive, live⟩ := TcpLayerTopRecoverable.listen_start_facts reads named split
    (TcpLayerTopRecoverable.carried_not_ended reads named b inside) back
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 b inside
  obtain ⟨rest, whole⟩ := startPrefix_prefix b.agreed b.log
  change phase b.agreed (proj (entries (startPrefix b.agreed b.log))) = .start at start
  change activeOpen (startPrefix b.agreed b.log) = false at passive
  change ended (proj (entries (startPrefix b.agreed b.log))) = false at live
  have calls := trace.user_calls_state
  rw [← whole, entries_append] at calls
  refine sendStream_nil fun t d u p member => ?_
  obtain ⟨front, more, cut⟩ := List.append_of_mem member
  rw [cut] at calls live start
  rw [proj_append] at start live
  have active := active_of_send (after := more ++ entries rest) (by rwa [List.append_assoc, List.cons_append] at calls)
    (isStartPhase_prefix ((phase_eq_start_iff _ _).symm.trans (beq_iff_eq.mpr start)))
  have := active_stays calls active (proj_append .. ▸ live)
  rw [← cut] at this
  exact Bool.false_ne_true (passive.symm.trans this)

variable {cookies : Option Cookie.Tag} {log : List (HostEv M)} {cs : Nat → List (Inc M)} {nm : Nat} {z : Inc M}
  (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
include reads named

theorem carried_streams (inside : z ∈ cs nm) :
    sendStream (entries z.carried) = [] ∧ receivedStream (entries z.carried) = [] := by
  have record := reads.1 nm named
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨_, _, _, trace⟩ := record.2.2.2.2.2.2.2.2 z inside
  -- Nothing was given before the connection was established.
  have unread (waits : phase z.agreed (proj (entries z.carried)) ≠ .synchronized) : receivedStream (entries z.carried) = [] := by
    have given := Received.received_prefix trace.receive_data (entries z.carried) (entries z.own) (entries_append _ _)
    rwa [peerOctets_of_unsynchronized waits, List.prefix_nil, List.map_eq_nil_iff] at given
  cases k with
  | zero => rw [(first_of_recReads record at_).2]; exact ⟨rfl, rfl⟩
  | succ k =>
    obtain ⟨b, before⟩ : ∃ b, (cs nm)[k]? = some b :=
      ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)⟩
    obtain ⟨_, ⟨-, how, carried⟩, -⟩ := follows_at none _ k b z record.2.1 before at_
    split at carried
    · rw [carried]; exact ⟨rfl, rfl⟩
    · next start =>
      have back : nextStart b.toConn = .listen := how.elim (·.symm.trans start) And.left
      rw [listenCarried_eq] at carried
      refine ⟨?_, unread ?_⟩
      · rw [carried, entries_append, sendStream_append,
          no_send_before reads named (List.mem_of_getElem? before) back, List.nil_append]
        exact sendStream_settings _
      · rw [carried, entries_append, proj_append, settingsCarried_proj, List.append_nil,
          eq_of_beq ((phase_eq_start_iff _ _).trans (startPrefix_start _ _))]
        nofun
    · obtain ⟨_, y, m, -, -, carried⟩ := carried
      refine ⟨?_, unread ?_⟩
      · rw [carried, reopenCarried, entries_append, sendStream_append, sendStream_settings]; rfl
      · rw [carried, reopenCarried_proj]
        unfold phase
        rw [established_false_of_txs_nil _ _ rfl, show ourFinSeq [.received y] = none from rfl]
        cases (peerSyn [.received y]).isSome <;> simp [ourSyns, txs, Event.tx?]
    · exact carried.elim
where
  sendStream_settings (l : List (Ev M)) : sendStream (entries (settingsCarried l)) = [] := by
    refine sendStream_nil fun t d u p member => ?_
    obtain ⟨v, inside, of_⟩ := mem_entries.mp member
    have set := (List.mem_filter.mp inside).2
    cases v <;> simp only [entries, List.mem_singleton, List.not_mem_nil] at of_ <;> cases of_ <;> cases set

/-- The octets that the program gave and was given in a log are those of its own events. -/
theorem log_streams (inside : z ∈ cs nm) : sendStream (entries z.log) = sendStream (entries z.own) ∧
    receivedStream (entries z.log) = receivedStream (entries z.own) := by
  obtain ⟨sent, received⟩ := carried_streams reads named inside
  simp [Conn.log, entries_append, sendStream_append, receivedStream_append, sent, received]

/-- **The octets on a record**, those that the program gave and those that it was given, are those of its connection logs, one
after the other. -/
theorem octets_of_logs :
    sendStream (entries ((subLog nm log).map Tagged.ev)) = (cs nm).flatMap (fun c => sendStream (entries c.log)) ∧
      receivedStream (entries ((subLog nm log).map Tagged.ev)) = (cs nm).flatMap fun c => receivedStream (entries c.log) := by
  rw [(reads.1 nm named).2.2.2.2.2.1]
  have own := fun z inside => log_streams (z := z) reads named inside
  generalize cs nm = zs at own
  induction zs with
  | nil => exact ⟨rfl, rfl⟩
  | cons z rest ih =>
    obtain ⟨sent, received⟩ := ih fun z inside => own z (List.mem_cons_of_mem _ inside)
    obtain ⟨sentZ, receivedZ⟩ := own z List.mem_cons_self
    rw [List.map_cons, List.flatten_cons, entries_append, sendStream_append, receivedStream_append, sent, received,
      List.flatMap_cons, List.flatMap_cons, sentZ, receivedZ]
    exact ⟨rfl, rfl⟩

end TcpLayerReceiveGives
