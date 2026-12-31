import CoreProofs.Lemmas.CountedLength
import TcpLayer.Effect.Tcp.SeatSynIssNumber
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Top.Calls.DialNumber
import TcpLayer.Top.Calls.NumberClock
import TcpLayer.Top.Calls.RecordPlaces
import TcpLayer.Top.Calls.SynOfOpen
import TcpLayer.Top.Join.RecordOpened

/-! # The number of a listener's connection that took a SYN

It is the clock's at the time of the SYN (`clockNumber`). But a SYN between the ends of a connection in TIME-WAIT, which
ended for it, gets a number past the last one of that connection: the clock's if that is past it, else one 2 past it
(`TakenOver`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open TcpLayerTopHandshakeHostLog (totalOwn)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The SYN `syn`, the event `at_` of the log and one for `nm`, ended a connection in TIME-WAIT between the ends of `pair`, whose last
number is `last`. -/
def TakenOver (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (log : List (HostEv Msg)) (nm at_ : Nat) (syn : Rx) (pair : Lookup.Pair Address) (last : UInt32) : Prop :=
  ∃ past cs prior c, ∃ over : HostHandoffAtOffset past cs nm prior c, past <+: log ∧ over.index + 1 = at_ ∧ over.syn = syn ∧
    (∃ who, over.previousName = tcpNameId who) ∧ over.previous.pair = pair ∧
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig past cs (tcpCookieTags cookieKey) ∧
    (∀ nm ∈ names past, Uniq.AllReopenClean (cs nm) ∧ Uniq.AllListenStartClean (cs nm)) ∧
    last = (sndState over.previous.agreed (proj (entries over.previousLog))).nxt - 1

/-- The number `seq` of a connection between the ends of `pair` whose SYN `syn`, the event `at_` of the log, came when the clock showed
`time` microseconds. -/
def SynNumbered (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (log : List (HostEv Msg)) (nm at_ : Nat) (syn : Rx) (pair : Lookup.Pair Address) (time : Nat) (seq : UInt32) : Prop :=
  clockNumber key pair time = some seq ∨ ∃ last chosen, TakenOver config key cookieKey deviceMtu log nm at_ syn pair last ∧
    clockNumber key pair time = some chosen ∧ lt32 last chosen = false ∧ seq = last + 2

/-- Connections that keep their buffers keep them for a shorter log. -/
theorem sizes_of_prefix {a b : Std.Array U8 32#usize → NamedConfig} {past log : List (HostEv Msg)} (sizes : SameFor (names log) a b)
    (begins : past <+: log) : SameFor (names past) a b :=
  sizes.mono fun _ named => by obtain ⟨_, rfl⟩ := begins; rw [Uniq.names_append]; exact List.mem_append_left _ named

/-- The log goes on, and its connections keep their buffers. -/
theorem SynNumbered.grows {config' : TcpHostConfig} {log more : List (HostEv Msg)} {nm at_ : Nat} {syn : Rx}
    {pair : Lookup.Pair Address} {time : Nat} {seq : UInt32}
    (numbered : SynNumbered config key cookieKey deviceMtu log nm at_ syn pair time seq)
    (sizes : SameFor (names log) (tcpNamedConfigOf config.receive_bytes deviceMtu)
      (tcpNamedConfigOf config'.receive_bytes deviceMtu)) (grown : log <+: more) :
    SynNumbered config' key cookieKey deviceMtu more nm at_ syn pair time seq :=
  numbered.imp_right fun ⟨last, chosen, ⟨past, cs, prior, c, over, begins, at_, is, who, ends, reads, rest⟩, number⟩ =>
    ⟨last, chosen, ⟨past, cs, prior, c, over, begins.trans grown, at_, is, who, ends,
      (sizes_of_prefix sizes begins).reads reads, rest⟩, number⟩

/-- The log of a hand-over's SYN is the one that the record is in there, and that SYN is its first. -/
private theorem of_receipt {log : List (HostEv Msg)} {nm prior : Nat} (member : prior ∈ incPriorLens (cs nm) inc)
    (over : HostHandoffAtOffset log cs nm prior inc) :
    incAt (cs nm) (subLog nm (log.take (over.index + 1))).length = some inc ∧ peerSyn inc.proto = some over.syn := by
  constructor
  · obtain ⟨before, after, split, offset⟩ := PrivateHelpers.incPriorLens_go_split _ 0 _ _ member
    have : ∀ before : List (Inc Msg), incAt (before ++ inc :: after) (before.foldl (fun a d => a + d.own.length) 0 + over.ownIndex) =
        some inc := fun before => by
      induction before with
      | nil => simp [incAt, over.ownBound]
      | cons b before ih =>
        rw [← ih, List.foldl_cons, List.cons_append, incAt, foldl_own_length_eq, foldl_own_length_eq _ 0, ite_eq_right (by omega)]
        congr 1; omega
    rw [over.offset, split, ← this before, ← offset]
  · have current_ := (Prod.mk.inj (Option.some.inj (over.listenerCurrent.symm.trans (current_incPriorLens member over.ownBound)))).2
    have split : inc.log = over.listenLog ++ .entry (.received over.syn over.more) :: inc.own.drop (over.ownIndex + 1) := by
      obtain ⟨bound, is⟩ := List.getElem?_eq_some_iff.mp over.ownEvent
      rw [current_, ← over.receives, ← is, List.append_assoc, List.getElem_cons_drop, List.take_append_drop]; rfl
    rw [show inc.proto = proj (entries inc.log) from rfl, split, Uniq.entries_append, Uniq.proj_append]
    have syn := over.initialSyn
    exact peerSyn_taken (TcpLayerTopCloseReopen.peerSyn_none_of_phase_start over.listenerStart).1
      (by simp_all [Segment.isInitialSyn, Segment.isSyn]) over.processes

private theorem clockNumber_of_isn {ends : conn.Ends} {time : U64} {chosen : U32}
    (run : fictionet_layer_tcp.isn key ends time = ok chosen) :
    clockNumber key (endsToPair ends) time.val = some (.ofNat chosen.val) := by
  obtain ⟨_, again, value⟩ := TcpLayerTopTimersEmitRow.isn_spec key ends time
  obtain rfl := Library.ok_inj (again.symm.trans run)
  rw [value, show (2 : Nat) ^ 32 = 4294967296 from rfl, TcpLayerArrive.ofNat_mod, Nat.add_comm]
  unfold clockNumber endsToPair network
  cases ends.network <;> rfl

/-- **The number of a row that took its SYN in this call.** That is the last SYN on record, `x`. -/
theorem numbered_of_took {micros now : U64} (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (took : TcpEffect.TookSyn key micros now row)
    (none_ : ourSyns inc.proto = [])
    (four : HasFourTuple row.state) {before after : List (HostEv Msg)} {x : Tagged Msg} {syn : Rx}
    (split : toHostLog l = before ++ .conn (slotRecordId i row) x :: after)
    (known : peerSyn inc.proto = some syn) (taken : TakenSyn syn x)
    (last : ∀ z, .conn (slotRecordId i row) z ∈ after → ∀ rx, ¬ TakenSyn rx z) :
    SynNumbered config key cookieKey deviceMtu (toHostLog l) (slotRecordId i row) before.length syn (endsToPair row.incarnation.ends)
      (numberClock now.val micros) (.ofNat row.incarnation.send.iss.val) := by
  obtain ⟨chosen, number, clock, is, seats⟩ := took.number
  have clocked := isnTime_val now micros ▸ clockNumber_of_isn clock
  have iss : UInt32.ofNat row.incarnation.send.iss.val = .ofNat number.val := by
    have sum := Counted.uscalar_add_ok seats
    rw [TcpLayerArrive.ofNat32_eq]
    simp_all [seq.CYCLE_val]
  rw [iss]
  rcases is with rfl | ⟨reopened, _, last', top, less, low, behind, high, rfl⟩
  · exact .inl clocked
  obtain ⟨present, all⟩ := hostHandedOff_eq_true_iff.mp (rows.1.handoff_recipient i row inc active reopened)
  have ⟨_, _, lastInc, matched⟩ := active
  obtain ⟨init, logs⟩ := List.getLast?_eq_some_iff.mp lastInc
  have member : totalOwn init ∈ incPriorLens (cs (slotRecordId i row)) inc := by
    rw [logs, PrivateHelpers.incPriorLens_append_singleton, foldl_own_length_eq]; simp [totalOwn]
  obtain ⟨over⟩ := hostHandedOffAtOffset_receipt.mp (all _ member)
  obtain ⟨there, first⟩ := of_receipt member over
  obtain ⟨c, evs, previous, -, positive, floor⟩ := rows.1.handoff_isn_floor over.index _ _ over.time i row inc _ active
    over.atClose over.closes
    over.hasRecipient over.atRecipient there (SendStream.iss_none_of_ourSyns_nil _ none_)
  have at_ : over.index + 1 = before.length := by
    have record := reads.1 _ matched.in_names
    have atX : (toHostLog l)[before.length]? = some (.conn (slotRecordId i row) x) := by rw [split]; simp
    obtain less | same | late := Nat.lt_trichotomy (over.index + 1) before.length
    · -- The connection would take a second SYN.
      obtain ⟨⟨m, isX⟩, initial, process⟩ := taken
      have least := count_mono (slotRecordId i row) (toHostLog l) (Nat.succ_le_of_lt less)
      rw [count_succ over.atRecipient, over.offset] at least
      obtain ⟨d, count⟩ := Nat.exists_eq_add_of_le least
      have event := congrArg (·[(subLog (slotRecordId i row) ((toHostLog l).take before.length)).length]?) record.ownEvents
      simp only [List.getElem?_map, in_record atX, Option.map_some, logs, List.map_append, List.flatten_append] at event
      rw [List.getElem?_append_right (by change totalOwn init ≤ _; omega), isX] at event
      obtain ⟨_, _, _, trace⟩ := record.2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? lastInc)
      have again : inc.own[(subLog (slotRecordId i row) ((toHostLog l).take before.length)).length - totalOwn init]? =
          some (.entry (.received syn m)) := by simpa [totalOwn] using event.symm
      exact nomatch initial.symm.trans (untaken_twice trace (by omega) (over.ownEvent.trans (congrArg some over.receives)) over.initialSyn
        over.processes again process)
    · exact same
    · refine (last over.recipient ?_ over.syn ⟨⟨_, over.receives⟩, over.initialSyn, over.processes⟩).elim
      have there : (before ++ .conn _ x :: after)[over.index + 1]? = _ := (congrArg (·[over.index + 1]?) split).symm.trans over.atRecipient
      rw [List.getElem?_append_right late.le, List.getElem?_cons, ite_eq_right (by omega)] at there
      exact List.mem_of_getElem? there
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (previous.symm.trans over.previousCurrent))
  refine .inr ⟨_, _, ⟨_, cs, _, inc, over, List.prefix_refl _, at_, Option.some.inj (first.symm.trans known),
    let ⟨who, is, _⟩ := rows.1.names_given _ (mem_names_of_conn_mem (List.mem_of_getElem? over.atClose)); ⟨who, is⟩,
    over.connectionPair.symm.trans (matched.pair_eq four).symm, reads,
    fun _ named => ⟨rows.1.reopen_no_syn_data _ named, rows.1.listen_start_clean _ named⟩, floor⟩, clocked, ?_, ?_⟩
  · rw [TcpLayerTopCloseArriveSpec.seq_lt32_spec, TcpEffect.wire_val low, TcpEffect.sub0_val less] at behind
    exact Library.ok_inj behind
  · rw [TcpLayerArrive.ofNat_mod]
    have := TcpEffect.wire_val high
    apply UInt32.toNat_inj.mp
    simp [core.num.U32.wrapping_add_val_eq, UScalar.size_def]
    omega

end TcpTop
