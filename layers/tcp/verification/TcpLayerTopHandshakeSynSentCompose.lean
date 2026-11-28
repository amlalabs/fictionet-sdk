import TcpLayerTopHandshakeSynSentFolded
import TcpLayerTopHandshakeSynSentDue
import TcpLayerTopHandshakeSynSentZeroMss
import TcpLayerTopHandshakeSynSentZeroMssAbort
import TcpLayerTopHandshakeSynSentCrossingArrive
import TcpLayerTopHandshakeSynSentEstArrive
import TcpLayerTopHandshakeSynSentEstArriveRecords
import TcpLayerTopHandshakeSynSentEstText
import TcpLayerTopHandshakeSynSentProcess
import TcpLayerTopTimersProgressWrap

/-! # SYN-SENT Taken-Arrival Bridges & Process Composition (`TcpLayerTopHandshakeSynSentCompose`)

Upgrades the quiet `SYN-SENT` process arms of
`TcpLayerTopHandshakeSynSentProcess.arrive_synSent_process` from `ArriveObl` to
`TakenArriveObl` whenever the reset ring has room (`s.owed_len.val < cap`, and in
particular when `after.owed_len.val = 0` after a due-timer tick), discharging
`TcpLayerTopHandshakeSynSentDue.SynSentDueInputs.processTakenEmptyQueue`
(`takenEmpty` in `TcpLayerTopHandshakeSynSentProcess.synSentRemainder_of`)
completely:

* **Section 1 (`synSent_unsent_quiet_ack_arriveObl`):** The provable slice of
  `synSentUnsent` — a quiet unsent `SYN-SENT` row (`row.send.max ≤ row.send.iss`)
  receiving a non-`<RST>` `<ACK>` when `OwesPrepare` holds.
* **Section 2 (`takenArriveObl_of_arriveObl_of_queued_reset`,
  `arrive_synSent_zeroMss_bare_taken`, `arrive_synSent_zeroMss_synAck_taken`):**
  Zero-duplication Bridge A (`ArriveObl → TakenArriveObl` for arrivals that
  deterministically queue a reset in the owed ring while preserving per-slot
  `reset`), applied to both zero-MSS bare `<SYN>`
  (`arrive_synSent_zeroMss_bare`) and zero-MSS `<SYN,ACK>`
  (`arrive_synSent_zeroMss_synAck`).
* **Section 3 (`takenArriveObl_of_arriveObl_of_synSent_peerSyn`,
  `takenArriveObl_of_arriveObl_of_synSent_crossing`,
  `takenArriveObl_of_arriveObl_of_synSent_est`,
  `arrive_synSent_crossing_taken`, `arrive_synSent_synAck_bare_taken`,
  `arrive_synSent_synAck_text_taken`, `arrive_synSent_synAck_taken`):**
  Zero-duplication Bridge B/C (`ArriveObl → TakenArriveObl` for arrivals that
  transition a sent `SYN-SENT` row into `.SynReceived`, `.Established`, or
  `.CloseWait` at the same `generation`), ruling out the `.offered` branch via
  `recReads_proto_align_at` + `own_ext_no_received` because the offered log has
  no `.received` event while the new state's phase requires
  `(peerSyn inc'.proto).isSome = true`. Applied to crossing `<SYN>`, bare
  `<SYN,ACK>`, and textual `<SYN,ACK>`.
* **Section 4 (`SynSentComposeInputs`, `synSentComposeInputs_of_process`,
  `arrive_synSent_process_taken_of_arms`, `arrive_synSent_process_taken`,
  `takenEmpty_of_process`, `connected_synSent_of_process`):** Full 4-arm taken
  dispatcher for non-full reset rings over `TcpTopInvPlus`, `takenEmpty` on a
  ticked host that carries the row records, and top-level
  `connected_synSent_of_process` connecting directly to
  `TcpLayerTopHandshakeSynSentProcess.synSentRemainder_of`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopHandshakeSynSentDue
open TcpLayerTopHandshakeSynSentZeroMss
open TcpLayerTopHandshakeSynSentZeroMssAbort
open TcpLayerTopHandshakeSynSentCrossingArrive
open TcpLayerTopHandshakeSynSentEstArrive
open TcpLayerTopHandshakeSynSentEstText
open TcpLayerTopHandshakeSynSentProcess
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1)
open TcpLayerTopHandshakeSpecs (step_clock_spec step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerTopTimersTickFrame (SlotUpdate)
open TcpLayerTopTimersChosen (effNow)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentCompose

open TcpLayerArrive (ok_inj)

/-! ## Basic helpers -/

/-- Any `TakenArriveObl` immediately yields `ArriveObl` via its `Or.inl` branch. -/
theorem arriveObl_of_takenArriveObl {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    (ht : TakenArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨s', es, harr, hrel, hat, hot⟩ := ht
  exact ⟨.Done, s', harr, trivial,
    Or.inl ⟨es, hrel, hat, hot, (fun hc => by cases hc), (fun _ hc => by cases hc)⟩⟩

private theorem slot_row_eq {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (ok_inj readB)

/-! ## Section 1: Unsent `SYN-SENT` (quiet non-`<RST>` `<ACK>` with `OwesPrepare`) -/

/-- A non-RST ACK for an unsent SYN requires a reset. The full reset ring
leaves the segment untaken after ticking the selected row. -/
theorem take_general_syn_sent_unsent_ack_full {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp start stepped : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (now effective : U64) (slot : Usize)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (row : conn.Conn Bf Rn) (ring : Slice Owed)
    (clock : Tcp.step_clock mem tcp now = ok (effective, start))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (segment : arrive.seg_of d (Slice.len bytes) = ok sg)
    (admitted : syn_ignored sg.flags sy net = ok false)
    (find : Tcp.find_for mem start net d.fields.source_port d.fields.destination_port =
      ok (some slot))
    (tick : Tcp.tick_row_for_take mem start slot effective = ok (false, stepped))
    (selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row stepped.rows slot = ok (some row))
    (state : row.state = .SynSent)
    (unaBound : row.send.una.val < 2 ^ 62)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true)
    (readRing : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref stepped.owed = ok ring)
    (full : stepped.owed_len = Slice.len ring) :
    Tcp.take_general mem tcp net bytes sy ce now = ok (.Untaken, stepped) := by
  obtain ⟨ack, _, reset⟩ := TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec
    mem stepped slot row sg selected state unaBound
  have outside : ((ack <= row.send.iss) || (ack > row.send.max)) = true := by
    apply Bool.or_eq_true_iff.mpr
    by_cases below : ack.val ≤ row.send.iss.val
    · exact Or.inl (decide_eq_true below)
    · exact Or.inr (decide_eq_true (show row.send.max.val < ack.val by omega))
  have owesReset : Tcp.row_would_owe_reset mem stepped slot sg = ok true := by
    simpa only [noRst, ackSet, Bool.false_eq_true, ↓reduceIte, outside] using reset
  exact TcpLayerTier1.take_general_reset_queue_full mem tcp start stepped net bytes sy ce
    now effective slot d sg ring clock decode segment admitted find tick readRing full true owesReset
    (fun impossible => by cases impossible)

/-- When `syn_sent_unsent` is `true` after the row tick, `Tcp.take_general`
leaves the segment untaken and returns the ticked host state. -/
theorem take_general_syn_sent_unsent {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp start stepped : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (now effective : U64) (slot : Usize)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (clock : Tcp.step_clock mem tcp now = ok (effective, start))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (segment : arrive.seg_of d (Slice.len bytes) = ok sg)
    (admitted : syn_ignored sg.flags sy net = ok false)
    (find : Tcp.find_for mem start net d.fields.source_port d.fields.destination_port =
      ok (some slot))
    (tick : Tcp.tick_row_for_take mem start slot effective = ok (false, stepped))
    (unsent : Tcp.syn_sent_unsent mem stepped slot = ok true) :
    Tcp.take_general mem tcp net bytes sy ce now = ok (.Untaken, stepped) := by
  unfold Tcp.take_general
  rw [clock, bind_ok]
  simp only [uncurry_apply_pair]
  rw [decode, bind_ok]
  dsimp only
  rw [segment, bind_ok, admitted, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases stamp : sg.stamps
  case' some p => cases p
  all_goals
    simp only [bind_ok, uncurry_apply_pair, find, tick, Bool.false_eq_true, ↓reduceIte]
    rw [unsent, bind_ok]
    simp only [↓reduceIte]

private theorem lastCall_append_singleton {Message α : Type}
    (init : List (Entry Message)) (e : Entry Message) (f : UserCall → Option α) :
    lastCall (init ++ [e]) f =
      match e with
      | .user _ c =>
        match f c with
        | some v => some v
        | none => lastCall init f
      | _ => lastCall init f := by
  unfold lastCall
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  cases e with
  | user t c =>
    simp only [List.filterMap_cons]
    cases f c <;> rfl
  | _ => rfl

private theorem activeOpen_of_openCall_not_listens {Message : Type}
    {tr : List (Entry Message)}
    (hopen : tr.any Entry.openCall = true)
    (hnotPass : (lastCall tr (fun c => match c with
      | .openPassive _ => some true
      | .openActive .. => some false
      | _ => none) == some true) = false) :
    (lastCall tr (fun c => match c with
      | .openActive .. => some true
      | .openPassive _ => some false
      | _ => none) == some true) = true := by
  let fP : UserCall → Option Bool := fun c => match c with
    | .openPassive _ => some true
    | .openActive .. => some false
    | _ => none
  let fA : UserCall → Option Bool := fun c => match c with
    | .openActive .. => some true
    | .openPassive _ => some false
    | _ => none
  have hdual : ∀ xs : List (Entry Message),
      xs.any Entry.openCall = true →
      (lastCall xs fP = some true ∧ lastCall xs fA = some false) ∨
      (lastCall xs fP = some false ∧ lastCall xs fA = some true) := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => intro h; cases h
    | append_singleton init e ih =>
      intro h
      rw [lastCall_append_singleton, lastCall_append_singleton]
      cases e with
      | user t c =>
        cases c with
        | openActive local_ b route =>
          exact Or.inr ⟨rfl, rfl⟩
        | openPassive b =>
          exact Or.inl ⟨rfl, rfl⟩
        | _ =>
          simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false,
            Entry.openCall] at h
          exact ih h
      | _ =>
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false,
          Entry.openCall] at h
        exact ih h
  rcases hdual tr hopen with ⟨hP, _⟩ | ⟨_, hA⟩
  · exfalso
    have : (lastCall tr fP == some true) = true := by rw [hP]; rfl
    rw [this] at hnotPass
    cases hnotPass
  · change (lastCall tr fA == some true) = true
    rw [hA]
    rfl

/-- Any non-`<RST>` `<ACK>` segment targeting an unsent `SYN-SENT` row
(`row.state = .SynSent`, `row.send.max.val ≤ row.send.iss.val`) satisfies
`HostCalls.form.controlOnly` (branch 3a: `phase = .start ∧ activeOpen = true ∧
hdr.flags.ack = true`). -/
theorem synSent_unsent_ack_controlOnly {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  have wf := (rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, inc, last, matched, _⟩ := wf
  have hphase : phase inc.agreed inc.proto = .start := by
    have hp := matched.phase_eq
    unfold rowPhase at hp
    rw [state] at hp
    have hnot : ¬ (row.send.iss.val < row.send.max.val) := Nat.not_lt.mpr unsent
    simp only [hnot, ↓reduceIte] at hp
    exact hp
  have hlive := matched.live_sync four
  have hopenCall : (entries inc.log).any Entry.openCall = true := by
    have hcl := hlive.1
    unfold connectionLive at hcl
    have hphS : phase inc.agreed (proj (entries inc.log)) = .start := hphase
    rw [hphS] at hcl
    simp only [bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hcl
    exact hcl.1
  have hactive : activeOpen inc.log = true :=
    activeOpen_of_openCall_not_listens hopenCall (hlive.2 state)
  obtain ⟨pre, split⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net
      decoded.fields.source_port decoded.fields.destination_port slot row find selected four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ :=
    TcpLayerTopCloseArriveUntaken.dg_addresses_ok dg
  rw [addr] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (ok_inj readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  have pairEq := matched.pair_eq four
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨readSeg, read, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := ok_inj read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, noReset] at nativeRst
  have noRstSpec : spec.header.flags.rst = false := by
    rw [header, ← flags]
    exact (ok_inj nativeRst).symm
  have nativeAck := TcpLayerArrive.has_ack seg.flags
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, ackSet] at nativeAck
  have ackSpec : spec.header.flags.ack = true := by
    rw [header, ← flags]
    exact (ok_inj nativeAck).symm
  obtain ⟨input, readBelow, dataRead, _⟩ :=
    below_transport_eq h proto dg addr network data
  have parsed : parseHeader input.bytes = spec.header := by
    rw [dataRead]
    exact (TcpLayerTopCloseArriveCommon.received_netSwap wire).2.2.2.2.2.1.symm
  let nm := slotRecordId slot row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  rw [readBelow]
  exact ⟨cs, reads, Or.inr (Or.inr ⟨by rw [parsed]; exact noRstSpec,
    nm, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    pairEq ▸ local_, pairEq ▸ remote,
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [localPort],
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [remotePort],
    Or.inl ⟨Or.inr (Or.inr ⟨hphase, hactive⟩), by rw [parsed]; exact ackSpec⟩⟩)⟩

/-- **Provable slice of `synSentUnsent`:** a non-`<RST>` `<ACK>` arriving for a
quiet unsent `SYN-SENT` row (`row.send.max ≤ row.send.iss`) when `OwesPrepare`
holds leaves the segment offered (`.Untaken`) and advances the host and row
clocks. -/
theorem synSent_unsent_quiet_ack_arriveObl_with {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (owe : OwesPrepare (tcpTakes mem) s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (noRst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false)
    (ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key
      (TcpLayerTopArriveOver.RowBumpAt mem laws config key s cs) s l h
      now (.Upward (.Transport proto dg)) := by
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  have finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
        else Tcp.take mem s net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
    intro r after take
    refine takes_arrive_of_take_with_ce mem s after now proto dg (r := r) addresses network datagram
      syns ceRead ?_ unicast
    cases ce <;> simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using take
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have selectedFields := selected
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selectedFields
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  have equivFields := equiv
  obtain ⟨_, _, _, _, _, _, _, reports, advice, _, _, startClock, startCount, startRows⟩ := equivFields
  change start.clock = eff at startClock
  have startRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row start.rows slot = ok (some row) :=
    (startRows slot).trans rowRun
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, startRead⟩
  have startFind := TcpLayerTopDataTake.find_for_congr mem s start net _ _ startCount startRows _ find
  obtain ⟨_, backward, read, rowMut⟩ := laws.rows.1 start.rows slot
  rw [startRead] at read
  obtain rfl := ok_inj read
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  let next : Tcp M Bf Rn Rw Ow := { start with rows := backward (some stepped) }
  obtain ⟨nextCount, nextRows⟩ := laws.rows.2.1 start.rows slot row backward rowMut stepped
  have update : SlotUpdate mem start next slot stepped := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nextCount, ?_, ?_⟩
    · intro j other
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backward (some stepped)) j = _
      rw [nextRows j, ite_eq_right other]
    · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backward (some stepped)) slot = _
      rw [nextRows slot, ite_eq_left rfl]
  have rows := hrows
  have notBefore := hnb
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max now.val ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected (by simp [state])).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row selected) clockLe
  have rowNow : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq
      rename_i notGt
      change ¬ row.now.val < eff.val at notGt
      omega
  have reportFlag : (row.reports.pending || start.reports_owed) = start.reports_owed := by
    cases h : start.reports_owed
    · have no := rel.host_queue.reports_owed_sound (reports.symm.trans h) slot row selected
      simp [no]
    · simp
  have adviceFlag : (row.retrans.negative_advice_owed || start.advice_owed) = start.advice_owed := by
    cases h : start.advice_owed
    · have no := rel.host_queue.advice_owed_sound (advice.symm.trans h) slot row selected
      simp [no]
    · simp
  have tick : Tcp.tick_row_for_take mem start slot eff = ok (false, next) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem start slot eff row backward
      rowMut wake (by rw [twFar]; simp) (by change row.state ≠ .Closed; simp [state])]
    simp only [rowNow, reportFlag, adviceFlag, stepped, next]
  have clockStart : Tcp.step_clock mem start eff = ok (eff, start) := by
    unfold Tcp.step_clock
    simp [startClock]
  have headerFits : 4 * decoded.fields.data_offset.val ≤ (Slice.len bytes).val := by
    have fits := wire.2.2.2.1
    rw [← wire.2.2.2.2.2.1, header] at fits
    simpa [Slice.len_val, Slice.length, tcpOcts] using fits
  have offsetFits : decoded.fields.data_offset.val ≤ 15 := by
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader, byteAt] at offset
    have byteFits : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, segRead, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopHandshakeRowSpecs.seg_of_spec decoded (Slice.len bytes) offsetFits headerFits
  have segAdmitted : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact admitted
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨_, _, unaNext, nextMax, _, _⟩ :=
    (rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 tuple
  have unaEqIss : row.send.una = row.send.iss :=
    (rows.syn_una_iss_sync slot row selected tuple).1 (Or.inl state)
  have maxEqIss : row.send.max = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have h1 : row.send.una.val = row.send.iss.val := congrArg UScalar.val unaEqIss
    omega
  have unsentTrue : Tcp.syn_sent_unsent mem next slot = ok true := by
    rw [TcpLayerTier1.syn_sent_unsent_spec mem next slot stepped update.at_row]
    change ok (match row.state with
      | .SynSent => decide (row.send.max = row.send.iss)
      | _ => false) = ok true
    simp [state, maxEqIss]
  have taken := take_general_syn_sent_unsent mem start start next net bytes sy ce eff eff slot
    decoded sg clockStart decode segRead segAdmitted startFind tick unsentTrue
  have arrive := finish .Untaken next (takeEq.trans taken)
  have control := synSent_unsent_ack_controlOnly (proto := proto) rel selected state unsent
    addresses network datagram decode segRead find (by rw [flags]; exact noRst)
    (by rw [flags]; exact ackSet)
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes key).clock l now)
  obtain ⟨clockRel, timing, onTime, reads1, rows1, nb1, due1⟩ := step_noop_event_with
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff event rel effVal
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ impossible => by simp [event] at impossible)
    (unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 (by simp [event]))
    (by simp [event, CallsEv.below, tookBelow]) (by simp [event, CallsEv.above, tookAbove])
    (by simp [event, CallsEv.up, ups]) (by simp [event, CallsEv.down, downs])
    hreads hrows hnb hdue
  obtain ⟨startRel, startRowsInv, startNb, startDue⟩ :=
    tcpTopRel_of_rowsEquiv_with equiv clockRel rows1 nb1 due1
  obtain ⟨nextRel, nextRowsInv, nextNb, nextDue⟩ :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump_with startRel reads1 startRowsInv startNb
      startDue startSelected update rfl rfl rowLe (by rw [startClock])
  exact ⟨.Done, next, arrive, trivial, Or.inr ⟨rfl, owe, control, [event],
    ⟨nextRel, reads1, nextRowsInv, nextNb, nextDue, update.count.trans startCount, slot, row, eff,
      selected, rowLe, fun j other => (update.other j other).trans (startRows j), update.at_row⟩,
    timing, onTime⟩⟩


theorem synSent_unsent_quiet_ack_arriveObl {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (owe : OwesPrepare (tcpTakes mem) s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (noRst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false)
    (ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := rel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowBump
    (synSent_unsent_quiet_ack_arriveObl_with rel owe addresses network datagram decode unicast syns admitted find selected state unsent quiet noRst ackSet
      hreads hrows hnb hdue)

#print axioms synSent_unsent_quiet_ack_arriveObl_with

/-! ## Section 3: Unconditional zero-MSS full-reset-ring arm (`SynSentProcessGuard`) -/

/-- **Unconditional Arm 1 of `SynSentProcessGuard`:** a quiet sent `SYN-SENT`
row receiving a peer `<SYN>` or `<SYN,ACK>` (`SynSentProcessGuard`) that leaves
effective send MSS `0` while the reset ring is full (`s.owed_len = cap`) leaves
the packet offered (`.Untaken`) and advances the host and row clocks. -/
theorem arrive_synSent_zeroMss_full_reset_with {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment)
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key
      (TcpLayerTopArriveOver.RowBumpAt mem laws config key s cs) s l h
      now (.Upward (.Transport proto dg)) := by
  obtain ⟨synSet, noRst, acceptable⟩ := proc
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  have finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
        else Tcp.take mem s net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
    intro r after take
    refine takes_arrive_of_take_with_ce mem s after now proto dg (r := r) addresses network datagram
      syns ceRead ?_ unicast
    cases ce <;> simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using take
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have selectedFields := selected
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selectedFields
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  have equivFields := equiv
  obtain ⟨owed, _, owedLen, _, _, _, _, reports, advice, _, _, startClock, startCount, startRows⟩ :=
    equivFields
  change start.clock = eff at startClock
  have startRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row start.rows slot = ok (some row) :=
    (startRows slot).trans rowRun
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, startRead⟩
  have startFind := TcpLayerTopDataTake.find_for_congr mem s start net _ _ startCount startRows _ find
  obtain ⟨_, backward, read, rowMut⟩ := laws.rows.1 start.rows slot
  rw [startRead] at read
  obtain rfl := ok_inj read
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  let next : Tcp M Bf Rn Rw Ow := { start with rows := backward (some stepped) }
  obtain ⟨nextCount, nextRows⟩ := laws.rows.2.1 start.rows slot row backward rowMut stepped
  have update : SlotUpdate mem start next slot stepped := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nextCount, ?_, ?_⟩
    · intro j other
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backward (some stepped)) j = _
      rw [nextRows j, ite_eq_right other]
    · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backward (some stepped)) slot = _
      rw [nextRows slot, ite_eq_left rfl]
  have rows := hrows
  have notBefore := hnb
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max now.val ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected (by simp [state])).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row selected) clockLe
  have rowNow : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq
      rename_i notGt
      change ¬ row.now.val < eff.val at notGt
      omega
  have reportFlag : (row.reports.pending || start.reports_owed) = start.reports_owed := by
    cases h : start.reports_owed
    · have no := rel.host_queue.reports_owed_sound (reports.symm.trans h) slot row selected
      simp [no]
    · simp
  have adviceFlag : (row.retrans.negative_advice_owed || start.advice_owed) = start.advice_owed := by
    cases h : start.advice_owed
    · have no := rel.host_queue.advice_owed_sound (advice.symm.trans h) slot row selected
      simp [no]
    · simp
  have tick : Tcp.tick_row_for_take mem start slot eff = ok (false, next) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem start slot eff row backward
      rowMut wake (by rw [twFar]; simp) (by change row.state ≠ .Closed; simp [state])]
    simp only [rowNow, reportFlag, adviceFlag, stepped, next]
  have clockStart : Tcp.step_clock mem start eff = ok (eff, start) := by
    unfold Tcp.step_clock
    simp [startClock]
  have headerFits : 4 * decoded.fields.data_offset.val ≤ (Slice.len bytes).val := by
    have fits := wire.2.2.2.1
    rw [← wire.2.2.2.2.2.1, header] at fits
    simpa [Slice.len_val, Slice.length, tcpOcts] using fits
  have offsetFits : decoded.fields.data_offset.val ≤ 15 := by
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader, byteAt] at offset
    have byteFits : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, segRead, _, wireAck, flags, _, _, _, _, stampsEq⟩ :=
    TcpLayerTopHandshakeRowSpecs.seg_of_spec decoded (Slice.len bytes) offsetFits headerFits
  have segAdmitted : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact admitted
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨_, _, unaNext, nextMax, maxLimit, _⟩ :=
    (rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 tuple
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have legacyFalse : Tcp.row_would_owe_reset mem next slot sg = ok false := by
    obtain ⟨ack, lift, resetEq⟩ :=
      TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec mem next slot stepped sg
        update.at_row state unaLimit
    rw [wireAck] at lift
    rw [resetEq, flags, noRst]
    by_cases ackFlag : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · have hacc := acceptable ackFlag ack lift
      simp only [Bool.false_eq_true, ↓reduceIte, ackFlag]
      exact congrArg ok hacc
    · simp only [Bool.false_eq_true, ↓reduceIte, ackFlag]
  have zeroStepped : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst stepped decoded.options.mss sg.stamps.isSome =
      ok 0#u64 := by
    have hst : sg.stamps.isSome = core.option.Option.is_some decoded.options.timestamps := by
      rw [stampsEq]
      cases decoded.options.timestamps <;> rfl
    rw [hst]
    exact zero
  have synFlagSpec : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true := by
    have h1 := TcpLayerArrive.has_syn sg.flags
    have hs : ((sg.flags &&& arrive.SYN) != 0#u8) = true := by rw [flags]; exact synSet
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, hs] at h1
    exact (ok_inj h1).symm
  have rstFlagSpec : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
    have h1 := TcpLayerArrive.has_rst sg.flags
    have hr : ((sg.flags &&& arrive.RST) != 0#u8) = false := by rw [flags]; exact noRst
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, hr] at h1
    exact (ok_inj h1).symm
  have coldTrue : Tcp.listen_syn_would_owe_reset mem next slot sg decoded.options.mss = ok true := by
    rw [TcpLayerTier1.syn_sent_syn_would_owe_reset_spec mem next slot stepped sg
      decoded.options.mss update.at_row state 0#u64 zeroStepped]
    simp [synFlagSpec, rstFlagSpec]
  have fullNext : next.owed_len = Slice.len ((owedLaw laws).view next.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, update.owed, update.owed_len, owed, owedLen]
    exact full
  have taken := TcpLayerTier1.take_general_reset_queue_full mem start start next net bytes sy ce
    eff eff slot decoded sg _ clockStart decode segRead segAdmitted startFind tick
    ((owedLaw laws).as_ref next.owed) fullNext false legacyFalse (fun _ => coldTrue)
  have arrive := finish .Untaken next (takeEq.trans taken)
  have control := synSent_sent_controlOnly (proto := proto) rel selected state sent
    addresses network datagram decode segRead find (by rw [flags]; exact noRst)
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes key).clock l now)
  obtain ⟨clockRel, timing, onTime, reads1, rows1, nb1, due1⟩ := step_noop_event_with
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff event rel effVal
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ impossible => by simp [event] at impossible)
    (unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 (by simp [event]))
    (by simp [event, CallsEv.below, tookBelow]) (by simp [event, CallsEv.above, tookAbove])
    (by simp [event, CallsEv.up, ups]) (by simp [event, CallsEv.down, downs])
    hreads hrows hnb hdue
  obtain ⟨startRel, startRowsInv, startNb, startDue⟩ :=
    tcpTopRel_of_rowsEquiv_with equiv clockRel rows1 nb1 due1
  obtain ⟨nextRel, nextRowsInv, nextNb, nextDue⟩ :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump_with startRel reads1 startRowsInv startNb
      startDue startSelected update rfl rfl rowLe (by rw [startClock])
  have owe := prepare (by rw [full]; exact rel.clock_inv.owed_cap_pos)
  exact ⟨.Done, next, arrive, trivial, Or.inr ⟨rfl, owe, control, [event],
    ⟨nextRel, reads1, nextRowsInv, nextNb, nextDue, update.count.trans startCount, slot, row, eff,
      selected, rowLe, fun j other => (update.other j other).trans (startRows j), update.at_row⟩,
    timing, onTime⟩⟩


theorem arrive_synSent_zeroMss_full_reset {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment)
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := rel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowBump
    (arrive_synSent_zeroMss_full_reset_with rel prepare addresses network datagram decode unicast syns admitted find selected state sent quiet proc zero full
      hreads hrows hnb hdue)

#print axioms arrive_synSent_zeroMss_full_reset_with

/-! ## Section 4: Zero-duplication `ArriveObl → TakenArriveObl` bridges -/

private theorem tookBelow_append_offered {h : List LayerEv} {b : Bl} :
    tookBelow tcpReading [] (h ++ [.offered b]) = tookBelow tcpReading [] h := by
  have hgo : ∀ (acc : List LayerEv) (xs : List LayerEv),
      tookBelow tcpReading acc (xs ++ [.offered b]) = tookBelow tcpReading acc xs := by
    intro acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons x rest ih => cases x <;> simp [tookBelow, ih]
  exact hgo [] h

private theorem tookAbove_append_offered {h : List LayerEv} {b : Bl} :
    tookAbove tcpReading [] (h ++ [.offered b]) = tookAbove tcpReading [] h := by
  have hgo : ∀ (acc : List LayerEv) (xs : List LayerEv),
      tookAbove tcpReading acc (xs ++ [.offered b]) = tookAbove tcpReading acc xs := by
    intro acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons x rest ih => cases x <;> simp [tookAbove, ih]
  exact hgo [] h

private theorem downs_append_offered {h : List LayerEv} {b : Bl} :
    downs (h ++ [.offered b]) = downs h := by
  unfold downs
  rw [List.filterMap_append]
  simp [Ev.asDown]

private theorem silent_own_of_offered {rb : Usize} {key : Std.Array U8 32#usize}
    {l es : List (CallsEv Msg)} {h : List LayerEv} {b : Bl}
    (h1 : Kept (tcpHostForm rb key) tcpReading l h)
    (h2 : Kept (tcpHostForm rb key) tcpReading (l ++ es) (h ++ [.offered b])) :
    (∀ e ∈ es, (tcpHostForm rb key).Own e) ∧
    (∀ e ∈ es, (tcpHostForm rb key).down e = []) := by
  have hbel : es.flatMap (tcpHostForm rb key).below = [] := by
    have h1b := h1.below
    have h2b := h2.below
    rw [List.flatMap_append, tookBelow_append_offered, ← h1b] at h2b
    exact List.append_cancel_left (by simpa only [List.append_nil] using h2b)
  have hab : es.flatMap (tcpHostForm rb key).above = [] := by
    have h1a := h1.above
    have h2a := h2.above
    rw [List.flatMap_append, tookAbove_append_offered, ← h1a] at h2a
    exact List.append_cancel_left (by simpa only [List.append_nil] using h2a)
  have hdn : es.flatMap (tcpHostForm rb key).down = [] := by
    have hl1 := h1.down.length_eq
    have hl2 := h2.down.length_eq
    rw [downs_append_offered] at hl2
    have hlen : ((l ++ es).flatMap (tcpHostForm rb key).down).length =
        (l.flatMap (tcpHostForm rb key).down).length := hl2.symm.trans hl1
    rw [List.flatMap_append, List.length_append] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  refine ⟨fun e he => ⟨?_, ?_⟩, fun e he => ?_⟩
  · exact List.flatMap_eq_nil_iff.mp hbel e he
  · exact List.flatMap_eq_nil_iff.mp hab e he
  · exact List.flatMap_eq_nil_iff.mp hdn e he

private theorem eraseFirstAbort_length {nm : Nat} {xs : List (Nat × QueuedReply)} {p : Nat × QueuedReply}
    (hf : xs.find? (fun q => q.1 == nm) = some p) :
    (eraseFirstAbort nm xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hf
  | cons q rest ih =>
    simp only [List.find?] at hf
    by_cases hq : (q.1 == nm) = true
    · simp [eraseFirstAbort, hq]
    · have hqf : (q.1 == nm) = false := Bool.eq_false_iff.mpr hq
      rw [hqf] at hf
      simp only [eraseFirstAbort, hqf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih hf
      omega

private theorem owedStep_own_card_le {rb : Usize} {key : Std.Array U8 32#usize}
    {st st' : OwedState} {e : CallsEv Msg}
    (hown : (tcpHostForm rb key).Own e)
    (hdown : (tcpHostForm rb key).down e = [])
    (hstep : HostCalls.owedStep st e = some st') :
    st'.replies.length + st'.aborts.length ≤ st.replies.length + st.aborts.length := by
  cases e with
  | host he =>
    by_cases hnd : noDeferredReply he = true
    · simp only [HostCalls.owedStep, hnd, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep; exact Nat.le_refl _
    · simp only [HostCalls.owedStep, hnd] at hstep
      cases hstep
  | closedOwe _ _ _ _ =>
    exfalso; have := hown.1; simp [tcpHostForm, HostCalls.form, CallsEv.below] at this
  | listenOwe _ _ _ _ _ =>
    exfalso; have := hown.1; simp [tcpHostForm, HostCalls.form, CallsEv.below] at this
  | connRstOwe _ _ _ _ _ _ _ =>
    exfalso; have := hown.1; simp [tcpHostForm, HostCalls.form, CallsEv.below] at this
  | abortOwe _ _ _ _ _ =>
    exfalso; have := hown.2; simp [tcpHostForm, HostCalls.form, CallsEv.above] at this
  | flushAbort _ nm =>
    simp only [HostCalls.owedStep] at hstep
    cases hf : st.aborts.find? (fun p => p.1 == nm) with
    | none => rw [hf] at hstep; cases hstep
    | some p =>
      rw [hf] at hstep
      obtain rfl := Option.some.inj hstep
      have hel := eraseFirstAbort_length hf
      simp only [List.length_append, List.length_singleton]
      omega
  | sendReply _ _ _ _ =>
    exfalso; simp [tcpHostForm, HostCalls.form, CallsEv.down] at hdown
  | unsentReply _ _ _ _ _ =>
    exfalso; have := hown.1; simp [tcpHostForm, HostCalls.form, CallsEv.below] at this
  | sendConnReply _ _ _ _ _ =>
    exfalso; simp [tcpHostForm, HostCalls.form, CallsEv.down] at hdown
  | unsentConnReply _ _ _ _ _ _ =>
    exfalso; have := hown.1; simp [tcpHostForm, HostCalls.form, CallsEv.below] at this
  | unsentSeg _ _ _ _ _ =>
    exfalso; have := hown.1; simp [tcpHostForm, HostCalls.form, CallsEv.below] at this
  | deferred _ _ | queueReport _ _ _ | negativeAdvice _ _ _ | pullReport _ _ _
  | unmatchedIcmp _ _ | unmatchedPath _ _ _ _ _ | hostRefused _ _ _ | localSetting _ _
  | clockTick _ | upperRefusal _ =>
    simp only [HostCalls.owedStep, Option.some.injEq] at hstep
    subst hstep
    exact Nat.le_refl _

private theorem owedState_append_own_card_le {rb : Usize} {key : Std.Array U8 32#usize}
    {l es : List (CallsEv Msg)} {st st' : OwedState}
    (h1 : HostCalls.owedState l = some st)
    (h2 : HostCalls.owedState (l ++ es) = some st')
    (hown : ∀ e ∈ es, (tcpHostForm rb key).Own e)
    (hdown : ∀ e ∈ es, (tcpHostForm rb key).down e = []) :
    st'.replies.length + st'.aborts.length ≤ st.replies.length + st.aborts.length := by
  have hgo : ∀ (xs : List (CallsEv Msg)) (s0 s1 : OwedState),
      HostCalls.owedFrom s0 xs = some s1 →
      (∀ e ∈ xs, (tcpHostForm rb key).Own e) →
      (∀ e ∈ xs, (tcpHostForm rb key).down e = []) →
      s1.replies.length + s1.aborts.length ≤ s0.replies.length + s0.aborts.length := by
    intro xs
    induction xs with
    | nil =>
      intro s0 s1 h _ _
      obtain rfl := Option.some.inj h
      exact Nat.le_refl _
    | cons x rest ih =>
      intro s0 s1 h ho hd
      unfold HostCalls.owedFrom at h
      cases hx : HostCalls.owedStep s0 x with
      | none => rw [hx] at h; cases h
      | some sm =>
        rw [hx] at h
        have h1le := owedStep_own_card_le (ho x List.mem_cons_self) (hd x List.mem_cons_self) hx
        have h2le := ih sm s1 h (fun e he => ho e (List.mem_cons_of_mem _ he))
          (fun e he => hd e (List.mem_cons_of_mem _ he))
        omega
  unfold HostCalls.owedState at h1 h2
  rw [HostCalls.owedFrom_append, h1] at h2
  exact hgo es st st' h2 hown hdown

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    have hrest : ∀ b ∈ rest, b ∈ ys.erase a := by
      intro b hb
      exact (List.mem_erase_of_ne (a := b) (b := a) (fun hba => hnd.1 (hba ▸ hb))).mpr
        (hsub b (List.mem_cons_of_mem _ hb))
    have hle := ih hnd.2 hrest
    have hlen : (ys.erase a).length + 1 = ys.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- **Bridge A (`ArriveObl → TakenArriveObl` for queued resets):** if a
`.Done` arrival deterministically increments `owed_len` by `1` while keeping
every slot's `(slotRecordId, reset)` unchanged, then any `ArriveObl` proof for
it cannot take the `.offered` branch and must be a `TakenArriveObl`. -/
theorem takenArriveObl_of_arriveObl_of_queued_reset {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    (rel : TcpTopRel mem laws config key s l h)
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (hlen : after.owed_len.val = s.owed_len.val + 1)
    (hresets : ∀ i r ends seqNo tos hop ts_p ts_v ts_e,
      SlotSome mem s i r →
      r.reset = conn.Reset.Owed ends seqNo tos hop ts_p ts_v ts_e →
      ∃ r', SlotSome mem after i r' ∧ slotRecordId i r' = slotRecordId i r ∧
        r'.reset = conn.Reset.Owed ends seqNo tos hop ts_p ts_v ts_e)
    (hobl : ArriveObl mem laws config key s l h now b) :
    TakenArriveObl mem laws config key s l h now b := by
  obtain ⟨out, s', harr', -, hbranch⟩ := hobl
  rw [harr] at harr'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj harr')
  rcases hbranch with ⟨es, hrel', hat, hot, -, -⟩ | ⟨-, -, -, es, afterRel, -, -⟩
  · exact ⟨after, es, harr, hrel', hat, hot⟩
  · exfalso
    obtain ⟨hown, hdown⟩ := silent_own_of_offered rel.kept afterRel.kept
    obtain ⟨ost, host, hrep, -, hnd, habOf, -⟩ := rel.host_queue.owed_match
    obtain ⟨ost', host', hrep', -, -, -, habTo⟩ := afterRel.host_queue.owed_match
    have hcard := owedState_append_own_card_le host host' hown hdown
    have hsub : ∀ nm ∈ ost.aborts.map Prod.fst, nm ∈ ost'.aborts.map Prod.fst := by
      intro nm hnm
      obtain ⟨⟨nm0, entry⟩, hmem, rfl⟩ := List.mem_map.mp hnm
      obtain ⟨i, r, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hslot, hid, hreset, -⟩ :=
        habOf nm0 entry hmem
      obtain ⟨r', hslot', hid', hreset'⟩ := hresets i r ends seqNo tos hop ts_p ts_v ts_e hslot hreset
      obtain ⟨entry', hmem', -⟩ := habTo i r' ends seqNo tos hop ts_p ts_v ts_e hslot' hreset'
      rw [hid', hid] at hmem'
      exact List.mem_map.mpr ⟨(nm0, entry'), hmem', rfl⟩
    have habLe : ost.aborts.length ≤ ost'.aborts.length := by
      have hle := nodup_length_le_of_subset hnd hsub
      simpa only [List.length_map] using hle
    omega

/-- Zero-duplication `TakenArriveObl` wrapper for
`TcpLayerTopHandshakeSynSentZeroMss.arrive_synSent_zeroMss_bare`. -/
theorem arrive_synSent_zeroMss_bare_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (hpath : 12 < row.send_cold.path_mss.val)
    (guard : SynSentZeroBareGuard laws s row decoded)
    (stampsOff : row.agreed.stamps = .Off) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    refine arrive_synSent_zeroMss_bare rel target state sent quiet hpath ?_ stampsOff
    intro proto' dg' src' dst' net' bytes' decoded' hb haddr' hnet' hdg' hdec'
    have hdgEq : dg' = dg := by cases hb; rfl
    subst dg'
    rw [addresses] at haddr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr')
    rw [network] at hnet'; obtain rfl := Option.some.inj (ok_inj hnet')
    rw [datagram] at hdg'; obtain rfl := ok_inj hdg'
    rw [decode] at hdec'
    have hdecEq : decoded = decoded' := by have eq := ok_inj hdec'; cases eq; rfl
    subst decoded'
    exact guard
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  obtain ⟨owed, owedStart, owedLen, _, _, _, _, _, _, _, _, startClock, startCount, startRows⟩ := equiv
  change start.clock = eff at startClock
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selected
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, (startRows slot).trans rowRun⟩
  have startFind : Tcp.find_for mem { start with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot) :=
    TcpLayerTopDataTake.find_for_congr mem s { start with clock := eff } net _ _
      startCount startRows _ find
  obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨_, _, unaNext, nextMax, maxLimit, _⟩ :=
    (rows.slot_wf slot row ⟨count, countRun, indexBound, rowRun⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 tuple
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max now.val ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row ⟨count, countRun, indexBound, rowRun⟩ (by simp [state])).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row ⟨count, countRun, indexBound, rowRun⟩) clockLe
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segRead, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  obtain ⟨_, receivedSwap, _, _, dataEq, _, _, _, _, textEq, stampsEq, _, _, _, _, _, _⟩ :=
    decode_received_ok_spec_facts decode segRead
  have textBound : sg.text.val < 4294967296 := by
    have := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 receivedSwap dataEq textEq
    omega
  obtain ⟨noAck, noRst, synSet, zero, room⟩ := guard
  have zeroAt : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64 := by
    rw [send_mss_for_frame, stampsEq, isSome_map]
    exact zero
  have geom := rel.clock_inv
  obtain ⟨after, rowsFinal, _, _, _, _, _, _, htg, hframe, hcnt, hatRow, hother, hq, _⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_zeroMss_bare
      mem laws start net bytes sy ce eff decode segRead (by rw [flags]; exact admitted)
      startFind startSelected state sent (by rw [startClock, Nat.max_self]) rowLe wake
      (by rw [twFar]; simp) unaLimit textBound (by rw [flags]; exact noAck)
      (by rw [flags]; exact noRst) (by rw [flags]; exact synSet) zeroAt
      (by rw [owed]; exact geom.owed_cap_pos) (by rw [owed]; exact geom.owed_cap_ok)
      (by rw [owed, owedStart]; exact geom.owed_start_lt) (by rw [owed, owedLen]; exact room)
      stampsOff
  have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, after) := by
    refine takes_arrive_of_take_with_ce mem s after now proto dg (r := .Row slot)
      addresses network datagram syns ceRead ?_ unicast
    cases ce <;> simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using (takeEq.trans htg)
  refine takenArriveObl_of_arriveObl_of_queued_reset rel harr
    (by rw [hq.2.1, owedLen]) ?_ hobl
  intro i r ends seqNo tos hop ts_p ts_v ts_e hslot_i hreset_i
  obtain ⟨n, hn, hlt, hr⟩ := hslot_i
  by_cases hi : i = slot
  · subst hi
    have hrEq : r = row := slot_row_eq ⟨n, hn, hlt, hr⟩ ⟨count, countRun, indexBound, rowRun⟩
    subst hrEq
    refine ⟨{ r with now := eff, owes := true },
      ⟨n, by rw [hframe]; exact hcnt.trans (startCount.trans hn), hlt,
        by rw [hframe]; exact hatRow⟩, rfl, hreset_i⟩
  · refine ⟨r,
      ⟨n, by rw [hframe]; exact hcnt.trans (startCount.trans hn), hlt,
        by rw [hframe]; exact (hother i hi).trans ((startRows i).trans hr)⟩, rfl, hreset_i⟩

/-- Zero-duplication `TakenArriveObl` wrapper for
`TcpLayerTopHandshakeSynSentZeroMssAbort.arrive_synSent_zeroMss_synAck`. -/
theorem arrive_synSent_zeroMss_synAck_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (hpath : 12 < row.send_cold.path_mss.val)
    (guard : SynSentZeroSynAckGuard laws s row decoded) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    refine arrive_synSent_zeroMss_synAck rel target state sent quiet hpath ?_
    intro proto' dg' src' dst' net' bytes' decoded' hb haddr' hnet' hdg' hdec'
    have hdgEq : dg' = dg := by cases hb; rfl
    subst dg'
    rw [addresses] at haddr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr')
    rw [network] at hnet'; obtain rfl := Option.some.inj (ok_inj hnet')
    rw [datagram] at hdg'; obtain rfl := ok_inj hdg'
    rw [decode] at hdec'
    have hdecEq : decoded = decoded' := by have eq := ok_inj hdec'; cases eq; rfl
    subst decoded'
    exact guard
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  obtain ⟨owed, owedStart, owedLen, _, _, _, _, _, _, _, _, startClock, startCount, startRows⟩ := equiv
  change start.clock = eff at startClock
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selected
  have selected' : SlotSome mem s slot row := ⟨count, countRun, indexBound, rowRun⟩
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, (startRows slot).trans rowRun⟩
  have startFind : Tcp.find_for mem { start with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot) :=
    TcpLayerTopDataTake.find_for_congr mem s { start with clock := eff } net _ _
      startCount startRows _ find
  obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨_, _, unaNext, nextMax, maxLimit, _⟩ :=
    (rows.slot_wf slot row selected').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 tuple
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have sameUna : row.send.una = row.send.iss :=
    (rows.syn_una_iss_sync slot row selected' tuple).1 (Or.inl state)
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max now.val ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected' (by simp [state])).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row selected') clockLe
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segRead, _, ackBits, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  obtain ⟨_, _, _, _, _, _, _, _, _, _, stampsEq, _, _, _, _, _, _⟩ :=
    decode_received_ok_spec_facts decode segRead
  obtain ⟨ackSet, noRst, synSet, acceptable, zero, room⟩ := guard
  have zeroAt : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64 := by
    rw [send_mss_for_frame, stampsEq, isSome_map]
    exact zero
  have geom := rel.clock_inv
  obtain ⟨after, closed, rowsFinal, _, _, _, _, _, _, resetRun, _, htg, hframe, hcnt, hatRow, hother, hq, _⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_zeroMss_synAck
      mem laws start net bytes sy ce eff decode segRead (by rw [flags]; exact admitted)
      startFind startSelected state sent (by rw [startClock, Nat.max_self]) rowLe wake
      (by rw [twFar]; simp) unaLimit sameUna (by rw [flags]; exact ackSet)
      (by rw [flags]; exact noRst) (by rw [flags]; exact synSet)
      (by rw [ackBits]; exact acceptable) zeroAt
      (by rw [owed]; exact geom.owed_cap_pos) (by rw [owed]; exact geom.owed_cap_ok)
      (by rw [owed, owedStart]; exact geom.owed_start_lt) (by rw [owed, owedLen]; exact room)
  obtain ⟨cm, resetRun0, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := eff, owes := true }
    (by show row.state ≠ .SynReceived; rw [state]; intro h0; cases h0)
  have hclosedEq := ok_inj (resetRun.symm.trans resetRun0)
  have hclosedGen : closed.generation = row.generation := by rw [hclosedEq]
  have hclosedReset : closed.reset = row.reset := by rw [hclosedEq]
  have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, after) := by
    refine takes_arrive_of_take_with_ce mem s after now proto dg (r := .Row slot)
      addresses network datagram syns ceRead ?_ unicast
    cases ce <;> simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using (takeEq.trans htg)
  refine takenArriveObl_of_arriveObl_of_queued_reset rel harr
    (by rw [hq.2.1, owedLen]) ?_ hobl
  intro i r ends seqNo tos hop ts_p ts_v ts_e hslot_i hreset_i
  obtain ⟨n, hn, hlt, hr⟩ := hslot_i
  by_cases hi : i = slot
  · subst hi
    have hrEq : r = row := slot_row_eq ⟨n, hn, hlt, hr⟩ selected'
    subst hrEq
    refine ⟨closed,
      ⟨n, by rw [hframe]; exact hcnt.trans (startCount.trans hn), hlt,
        by rw [hframe]; exact hatRow⟩,
      by unfold slotRecordId; rw [hclosedGen],
      by rw [hclosedReset]; exact hreset_i⟩
  · refine ⟨r,
      ⟨n, by rw [hframe]; exact hcnt.trans (startCount.trans hn), hlt,
        by rw [hframe]; exact (hother i hi).trans ((startRows i).trans hr)⟩, rfl, hreset_i⟩

/-! ## Section 3: Bridge B & C (`ArriveObl → TakenArriveObl` for `SynSent → SynReceived / Established / CloseWait`) -/

private theorem rxs_nil_of_no_rx {p : List Event}
    (h : ∀ e ∈ p, match e with | .received _ => False | _ => True) :
    rxs p = [] := by
  unfold rxs
  rw [List.filterMap_eq_nil_iff]
  intro e he
  have hne := h e he
  cases e with
  | received _ => exact False.elim hne
  | _ => rfl

private theorem peerSyn_none_of_no_rx {p : List Event}
    (h : ∀ e ∈ p, match e with | .received _ => False | _ => True) :
    peerSyn p = none := by
  unfold peerSyn
  rw [rxs_nil_of_no_rx h]
  rfl

private theorem peerSyn_append_no_rx {p q : List Event}
    (hp : peerSyn p = none)
    (hq : ∀ e ∈ q, match e with | .received _ => False | _ => True) :
    peerSyn (p ++ q) = none := by
  unfold peerSyn at hp ⊢
  have hr : rxs (p ++ q) = rxs p ++ rxs q := List.filterMap_append
  rw [hr, rxs_nil_of_no_rx hq, List.append_nil]
  exact hp

private theorem listenCarried_proj_eq {Message : Type} {a : Agreed} {l : List (Ev Message)}
    (hclean : proj (entries (startPrefix a l)) = []) :
    proj (entries (listenCarried a l)) = [] := by
  unfold listenCarried
  rw [TcpProtoSpec.HostCalls.Uniq.entries_append, TcpProtoSpec.HostCalls.Uniq.proj_append,
    hclean, List.nil_append]
  have hgo : ∀ xs : List (Ev Message),
      proj (entries (xs.filter fun
        | .entry (.user _ c) => isListenerSetting c
        | _ => false)) = [] := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      cases x with
      | entry e =>
        cases e with
        | user t c =>
          by_cases hc : isListenerSetting c = true
          · have hcons : proj (entries (Ev.entry (Entry.user t c) ::
                rest.filter fun | .entry (.user _ c) => isListenerSetting c | _ => false)) =
                proj (entries (rest.filter fun
                  | .entry (.user _ c) => isListenerSetting c | _ => false)) := by
              cases c <;> simp only [isListenerSetting] at hc <;> first | exact Bool.noConfusion hc | rfl
            simp only [List.filter_cons, hc, ↓reduceIte, hcons]
            exact ih
          · simp only [List.filter_cons, hc, Bool.false_eq_true, ↓reduceIte]
            exact ih
        | _ =>
          simp only [List.filter_cons]
          exact ih
      | _ =>
        simp only [List.filter_cons]
        exact ih
  exact hgo _

private theorem linked_suffix {Message : Type} {b : Option (Conn Message)}
    {xs ys : List (Conn Message)} (h : Linked b (xs ++ ys)) :
    ∃ b', Linked b' ys := by
  induction xs generalizing b with
  | nil => exact ⟨b, h⟩
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact ⟨some x, trivial⟩
      | cons y ys' => exact ⟨some x, h.2⟩
    | cons x2 rest' =>
      exact ih h.2

private theorem linked_init_ended {Message : Type} {b : Option (Conn Message)}
    {init : List (Conn Message)} {last : Conn Message}
    (h : Linked b (init ++ [last])) :
    ∀ (k : Nat) (c : Conn Message), init[k]? = some c → ended c.proto = true := by
  induction init generalizing b with
  | nil => intro k c hk; cases hk
  | cons x rest ih =>
    intro k c hk
    rw [List.cons_append] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      cases rest with
      | nil => exact h.1.1
      | cons _ _ => exact h.1.1
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      cases rest with
      | nil => cases hk
      | cons _ _ => exact ih h.2 k' c hk

private theorem ended_nil_false : ended [] = false := rfl

private theorem proj_entries_flatten_pevs {Message : Type} (xs : List (Inc Message)) :
    proj (entries (xs.map fun c => c.own).flatten) =
      (xs.map HostCalls.Uniq.pevs).flatten := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.flatten_cons, TcpProtoSpec.HostCalls.Uniq.entries_append,
      TcpProtoSpec.HostCalls.Uniq.proj_append, ih]
    rfl

private theorem nextStart_eq_none_of_ne_reopened {Message : Type}
    {prev : Conn Message} {bef : Option (Conn Message)}
    (hSt : prev.start ≠ .reopened) :
    nextStart prev bef = nextStart prev none := by
  unfold nextStart
  cases hgl : prev.proto.getLast? with
  | none => rfl
  | some ev =>
    cases ev with
    | received x =>
      simp only [hSt, ↓reduceIte]
    | closed _ k =>
      cases k with
      | toListenTimeout => simp only [hSt, ↓reduceIte]
      | hardIcmp _ => rfl
      | _ => rfl
    | _ => rfl

private theorem nextStart_ne_reopened_and_resumed {Message : Type}
    {prev : Conn Message} {bef : Option (Conn Message)}
    (hSt : prev.start ≠ .reopened)
    (hEnd : ∀ x, prev.proto.getLast? = some (.received x) → x.d.action ≠ .reopen) :
    nextStart prev bef ≠ .reopened ∧ ∀ r, nextStart prev bef ≠ .resumed r := by
  unfold nextStart
  cases hgl : prev.proto.getLast? with
  | none =>
    exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
  | some ev =>
    cases ev with
    | received x =>
      dsimp only
      by_cases htl : x.d.action = .toListen
      · simp only [htl, ↓reduceIte, hSt, Bool.false_eq_true]
        exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
      · by_cases hre : x.d.action = .reopen
        · exact False.elim (hEnd x hgl hre)
        · simp only [htl, hre, ↓reduceIte]
          exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
    | closed _ k =>
      cases k with
      | toListenTimeout =>
        simp only [hSt, ↓reduceIte, Bool.false_eq_true]
        exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
      | hardIcmp passive =>
        cases passive <;> exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
      | _ =>
        exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
    | _ =>
      exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩

private theorem tail_no_rx_of_suffix {Message : Type}
    {before : Option (Conn Message)} {c₂ : Inc Message} {rest₂ : List (Inc Message)}
    (hL : Linked before ((c₂ :: rest₂).map Inc.toConn))
    (hClean : ∀ c ∈ c₂ :: rest₂, nextStart c.toConn = .listen →
      proj (entries (startPrefix c.agreed c.log)) = [])
    (hStart : c₂.start ≠ .reopened)
    (hPeer : peerSyn c₂.proto = none)
    (hNotReopenEnd : ∀ x, c₂.proto.getLast? = some (.received x) → x.d.action ≠ .reopen)
    (hOwn : ∀ d ∈ rest₂, ∀ e ∈ HostCalls.Uniq.pevs d,
      match e with | .received _ => False | _ => True) :
    ∀ d ∈ c₂ :: rest₂, peerSyn d.proto = none := by
  have hstep : ∀ (prev d : Inc Message) (tail : List (Inc Message)) (bef : Option (Conn Message)),
      Linked bef ((prev :: d :: tail).map Inc.toConn) →
      (∀ c ∈ prev :: d :: tail, nextStart c.toConn = .listen →
        proj (entries (startPrefix c.agreed c.log)) = []) →
      prev.start ≠ .reopened →
      (∀ x, prev.proto.getLast? = some (.received x) → x.d.action ≠ .reopen) →
      (∀ c ∈ d :: tail, ∀ e ∈ HostCalls.Uniq.pevs c,
        match e with | .received _ => False | _ => True) →
      ∀ c ∈ d :: tail,
        c.start ≠ .reopened ∧
        (∀ e ∈ c.proto, match e with | .received _ => False | _ => True) := by
    intro prev d tail
    induction tail generalizing prev d with
    | nil =>
      intro bef hLk hCl hSt hEnd hOw c hc
      have hF : Follows bef prev.toConn d.toConn := hLk.1
      obtain ⟨hNsRe, hNsRes⟩ := nextStart_ne_reopened_and_resumed (bef := bef) hSt hEnd
      have hNotRe : d.start ≠ .reopened := by
        intro hre
        rcases hF.2.1 with heq | ⟨_, hf⟩
        · exact hNsRe (heq.symm.trans hre)
        · rw [hre] at hf; cases hf
      have hNotRes : ∀ r, d.start ≠ .resumed r := by
        intro r hres
        rcases hF.2.1 with heq | ⟨_, hf⟩
        · exact hNsRes r (heq.symm.trans hres)
        · rw [hres] at hf; cases hf
      have hcar : proj (entries d.carried) = [] := by
        cases hds : d.start with
        | fresh =>
          have hc0 := hF.2.2
          simp only [hds] at hc0
          change d.carried = [] at hc0
          rw [hc0]; rfl
        | listen =>
          have hns : nextStart prev.toConn = .listen := by
            rcases hF.2.1 with heq | ⟨h1, h2⟩
            · rw [hds, nextStart_eq_none_of_ne_reopened hSt] at heq; exact heq.symm
            · rw [hds] at h2; cases h2
          have hc0 := hF.2.2
          simp only [hds] at hc0
          change d.carried = listenCarried prev.agreed prev.log at hc0
          rw [hc0]
          exact listenCarried_proj_eq (hCl prev List.mem_cons_self hns)
        | reopened => exact False.elim (hNotRe hds)
        | resumed r => exact False.elim (hNotRes r hds)
      have hdNoRx : ∀ e ∈ d.proto, match e with | .received _ => False | _ => True := by
        have hdproto : d.proto = HostCalls.Uniq.pevs d := by
          unfold Conn.proto Conn.log HostCalls.Uniq.pevs
          rw [TcpProtoSpec.HostCalls.Uniq.entries_append, TcpProtoSpec.HostCalls.Uniq.proj_append,
            hcar, List.nil_append]
        rw [hdproto]
        exact hOw d List.mem_cons_self
      simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨hNotRe, hdNoRx⟩
    | cons d2 tail' ih =>
      intro bef hLk hCl hSt hEnd hOw c hc
      have hF : Follows bef prev.toConn d.toConn := hLk.1
      obtain ⟨hNsRe, hNsRes⟩ := nextStart_ne_reopened_and_resumed (bef := bef) hSt hEnd
      have hNotRe : d.start ≠ .reopened := by
        intro hre
        rcases hF.2.1 with heq | ⟨_, hf⟩
        · exact hNsRe (heq.symm.trans hre)
        · rw [hre] at hf; cases hf
      have hNotRes : ∀ r, d.start ≠ .resumed r := by
        intro r hres
        rcases hF.2.1 with heq | ⟨_, hf⟩
        · exact hNsRes r (heq.symm.trans hres)
        · rw [hres] at hf; cases hf
      have hcar : proj (entries d.carried) = [] := by
        cases hds : d.start with
        | fresh =>
          have hc0 := hF.2.2
          simp only [hds] at hc0
          change d.carried = [] at hc0
          rw [hc0]; rfl
        | listen =>
          have hns : nextStart prev.toConn = .listen := by
            rcases hF.2.1 with heq | ⟨h1, h2⟩
            · rw [hds, nextStart_eq_none_of_ne_reopened hSt] at heq; exact heq.symm
            · rw [hds] at h2; cases h2
          have hc0 := hF.2.2
          simp only [hds] at hc0
          change d.carried = listenCarried prev.agreed prev.log at hc0
          rw [hc0]
          exact listenCarried_proj_eq (hCl prev List.mem_cons_self hns)
        | reopened => exact False.elim (hNotRe hds)
        | resumed r => exact False.elim (hNotRes r hds)
      have hdNoRx : ∀ e ∈ d.proto, match e with | .received _ => False | _ => True := by
        have hdproto : d.proto = HostCalls.Uniq.pevs d := by
          unfold Conn.proto Conn.log HostCalls.Uniq.pevs
          rw [TcpProtoSpec.HostCalls.Uniq.entries_append, TcpProtoSpec.HostCalls.Uniq.proj_append,
            hcar, List.nil_append]
        rw [hdproto]
        exact hOw d List.mem_cons_self
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨hNotRe, hdNoRx⟩
      · refine ih d d2 (some prev.toConn) hLk.2
          (fun c0 hc0 => hCl c0 (List.mem_cons_of_mem _ hc0))
          hNotRe
          (fun x hgl _ => False.elim (hdNoRx (.received x) (List.mem_of_getLast? hgl)))
          (fun c0 hc0 => hOw c0 (List.mem_cons_of_mem _ hc0))
          c hc'
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd'
  · exact hPeer
  · cases rest₂ with
    | nil => cases hd'
    | cons d1 tail =>
      exact peerSyn_none_of_no_rx ((hstep c₂ d1 tail before hL hClean hStart hNotReopenEnd hOwn d hd').2)

/-- **Unified Bridge B/C (`ArriveObl → TakenArriveObl` for peer-`<SYN>` transitions):**
if a `.Done` arrival deterministically transitions a sent `SYN-SENT` row at
`slot` into `.SynReceived`, `.Established`, or `.CloseWait` while keeping
`generation` (so `slotRecordId` is unchanged), then any `ArriveObl` proof for it
cannot take the `.offered` branch and must be a `TakenArriveObl`. -/
theorem takenArriveObl_of_arriveObl_of_synSent_peerSyn {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {slot : Usize} {row afterRow : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (afterSelected : SlotSome mem after slot afterRow)
    (afterState : afterRow.state = .SynReceived ∨ afterRow.state = .Established ∨
      afterRow.state = .CloseWait)
    (sameGen : afterRow.generation = row.generation)
    (hobl : ArriveObl mem laws config key s l h now b) :
    TakenArriveObl mem laws config key s l h now b := by
  obtain ⟨out, s', harr', -, hbranch⟩ := hobl
  rw [harr] at harr'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj harr')
  rcases hbranch with ⟨es, hrel', hat, hot, -, -⟩ | ⟨-, -, -, es, afterRel, -, -⟩
  · exact ⟨after, es, harr, hrel', hat, hot⟩
  · exfalso
    obtain ⟨hown, -⟩ := silent_own_of_offered rel.kept afterRel.kept
    obtain ⟨cs, reads, rows, -, -⟩ := rel.witness
    obtain ⟨cs', reads', rows', -, -⟩ := afterRel.witness
    have four : HasFourTuple row.state := by rw [state]; trivial
    obtain ⟨inc, last, matched, -⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected four
    have four' : HasFourTuple afterRow.state := by
      rcases afterState with hst | hst | hst <;> rw [hst] <;> trivial
    obtain ⟨inc', last', matched', -⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows' afterSelected four'
    let nm := slotRecordId slot row
    have hnmEq : slotRecordId slot afterRow = nm := by
      unfold nm slotRecordId; rw [sameGen]
    rw [hnmEq] at last' matched'
    have hph : phase inc.agreed inc.proto = .synSent := by
      have hp := matched.phase_eq
      unfold rowPhase at hp
      rw [state] at hp
      simp only [sent, ↓reduceIte] at hp
      exact hp
    have hnoPeer : peerSyn inc.proto = none :=
      TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
    have hne : inc.proto ≠ [] := by
      intro hemp
      rw [hemp] at hph
      have hstart0 : phase inc.agreed [] = .start := rfl
      rw [hstart0] at hph
      cases hph
    have hsomePeer' : (peerSyn inc'.proto).isSome = true := by
      have hp := matched'.phase_eq
      unfold rowPhase at hp
      unfold phase established at hp
      cases hps : (peerSyn inc'.proto).isSome
      · exfalso
        simp only [hps, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hp
        rcases afterState with h1 | h1 | h1 <;> rw [h1] at hp <;> dsimp only at hp <;>
          split at hp <;> cases hp
      · rfl
    have hnm1 : nm ∈ names (toHostLog l) := matched.in_names
    have hnm2 : nm ∈ names (toHostLog (l ++ es)) := matched'.in_names
    have hrec1 := reads.1 nm hnm1
    have hrec2_raw := reads'.1 nm hnm2
    have hlogEq : subLog nm (toHostLog (l ++ es)) =
        subLog nm (toHostLog l) ++ subLog nm (toHostLog es) := by
      rw [toHostLog_append, TcpProtoSpec.HostCalls.Uniq.subLog_append]
    have hrec2 : RecReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (subLog nm (toHostLog l) ++ subLog nm (toHostLog es)) (cs' nm) := by
      rw [← hlogEq]; exact hrec2_raw
    have hnoRxExt : ∀ e ∈ proj (entries ((subLog nm (toHostLog es)).map Tagged.ev)),
        match e with | .received _ => False | _ => True := by
      have hreads2 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog l ++ toHostLog es) cs' := by
        rw [← toHostLog_append]; exact reads'
      exact TcpProtoSpec.HostCalls.Uniq.own_ext_no_received hreads2 hown nm
    obtain ⟨init, hsplit⟩ := List.getLast?_eq_some_iff.mp last
    have hget : (cs nm)[init.length]? = some inc := by
      rw [hsplit]; simp
    have halign := TcpProtoSpec.HostCalls.Uniq.recReads_proto_align_at hrec1 hrec2
      (rows.reopen_no_syn_data nm hnm1) (rows.listen_start_clean nm hnm1)
    rcases halign init.length inc hget with hemp | ⟨c₂, rest₂, hdrop, hsr, -, hlive⟩
    · exact hne hemp
    obtain ⟨p₂, ext_p, hpr, hc2proto, hc2pevs, hlastInfo⟩ := hlive matched.not_ended
    have hp2Eq : p₂ = inc.proto := by
      rcases hpr with heq | ⟨y₁, _, tail, h1, _, _, _, _, hact, _, _, _, hsyn⟩
      · exact heq.symm
      · exfalso
        rw [h1] at hnoPeer
        unfold peerSyn at hnoPeer
        have hc : (y₁.seg.isSyn && y₁.d.action == .process) = true := by simp [hact, hsyn]
        simp [rxs, Event.rx?, hc] at hnoPeer
    subst p₂
    have hnoProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto := by
      have hincOk := hrec1.2.2.2.2.2.2.2.2 inc (by rw [hsplit]; simp)
      obtain ⟨net0, -, -, htr0⟩ := hincOk
      exact TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none
        htr0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hnoPeer
    have hincStart : inc.start ≠ .reopened := by
      have hrec1Split : RecReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (subLog nm (toHostLog l)) (init ++ [inc]) := hsplit ▸ hrec1
      rcases TcpLayerTopHandshakeSynSentCrossingArrive.start_fresh_or_listen_of_noProc
          hrec1Split hnoProc with h1 | h1 <;> rw [h1] <;> decide
    have hc2Start : c₂.start ≠ .reopened := by
      intro hre
      exact hincStart (hsr.reopened_iff.mpr hre)
    have hflat : ((cs nm).map HostCalls.Uniq.pevs).flatten ++
        proj (entries ((subLog nm (toHostLog es)).map Tagged.ev)) =
        ((cs' nm).map HostCalls.Uniq.pevs).flatten := by
      rw [← proj_entries_flatten_pevs, ← proj_entries_flatten_pevs,
        ← hrec1.2.2.2.2.2.1, ← hrec2.2.2.2.2.2.1,
        List.map_append, TcpProtoSpec.HostCalls.Uniq.entries_append,
        TcpProtoSpec.HostCalls.Uniq.proj_append]
    have htakePevs : ((cs' nm).take init.length).map HostCalls.Uniq.pevs =
        init.map HostCalls.Uniq.pevs := by
      have hlenDrop : init.length < (cs' nm).length := by
        by_contra hge
        have hnil : (cs' nm).drop init.length = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
        rw [hnil] at hdrop; cases hdrop
      apply List.ext_getElem
      · simp [Nat.min_eq_left (Nat.le_of_lt hlenDrop)]
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_take]
        have hkInit : k < init.length := by simpa using h2
        have hgetK : (cs nm)[k]? = some init[k] := by
          rw [hsplit, List.getElem?_append_left hkInit, List.getElem?_eq_getElem hkInit]
        have hinitEnded : ended init[k].proto = true := by
          have hL1 := hrec1.2.1
          rw [hsplit, List.map_append, List.map_singleton] at hL1
          exact linked_init_ended hL1 k init[k].toConn
            (by rw [List.getElem?_map, List.getElem?_eq_getElem hkInit]; rfl)
        have hneK : init[k].proto ≠ [] := by
          intro h0; rw [h0, ended_nil_false] at hinitEnded; cases hinitEnded
        rcases halign k init[k] hgetK with h0 | ⟨c2k, rest2k, hdropK, -, hclK, -⟩
        · exact False.elim (hneK h0)
        · have hget2K : (cs' nm)[k]? = some c2k := by
            have := congrArg List.head? hdropK
            simpa [List.head?_drop] using this
          have hc2kEq : (cs' nm)[k] = c2k := by
            rw [List.getElem?_eq_getElem (Nat.lt_trans hkInit hlenDrop)] at hget2K
            exact Option.some.inj hget2K
          rw [hc2kEq]
          exact (hclK hinitEnded).2
    have htailEq : proj (entries ((subLog nm (toHostLog es)).map Tagged.ev)) =
        ext_p ++ (rest₂.map HostCalls.Uniq.pevs).flatten := by
      have hcs'split : cs' nm = (cs' nm).take init.length ++ c₂ :: rest₂ := by
        rw [← hdrop, List.take_append_drop]
      rw [hsplit, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
        List.append_assoc] at hflat
      conv at hflat => rhs; rw [hcs'split]
      rw [List.map_append, List.flatten_append, htakePevs, List.map_cons, List.flatten_cons,
        hc2pevs, List.append_assoc] at hflat
      exact List.append_cancel_left (List.append_cancel_left hflat)
    have hExtNoRx : ∀ e ∈ ext_p, match e with | .received _ => False | _ => True :=
      fun e he => hnoRxExt e ((hlastInfo last).1 e he)
    have hRestNoRx : ∀ d ∈ rest₂, ∀ e ∈ HostCalls.Uniq.pevs d,
        match e with | .received _ => False | _ => True := by
      intro d hd e he
      refine hnoRxExt e ?_
      rw [htailEq]
      exact List.mem_append_right _ (List.mem_flatten.mpr ⟨HostCalls.Uniq.pevs d,
        List.mem_map.mpr ⟨d, hd, rfl⟩, he⟩)
    have hc2Peer : peerSyn c₂.proto = none := by
      rw [hc2proto]
      exact peerSyn_append_no_rx hnoPeer hExtNoRx
    have hc2NotReopen : ∀ x, c₂.proto.getLast? = some (.received x) → x.d.action ≠ .reopen := by
      intro x hgl hact
      rw [hc2proto] at hgl
      cases hext : ext_p with
      | nil =>
        rw [hext, List.append_nil] at hgl
        have hend : ended inc.proto = true := by
          obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hgl
          rw [hpre, TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hact]
          simp
        rw [matched.not_ended] at hend
        cases hend
      | cons _ _ =>
        rw [hext] at hgl
        have hgl2 : (inc.proto ++ ext_p).getLast? = ext_p.getLast? := by
          rw [hext]; exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
        rw [← hext] at hgl
        rw [hgl2] at hgl
        exact hExtNoRx (.received x) (List.mem_of_getLast? hgl)
    obtain ⟨bef, hLkSuf⟩ : ∃ bef, Linked bef ((c₂ :: rest₂).map Inc.toConn) := by
      have hL2 := hrec2.2.1
      have hcs'split : cs' nm = (cs' nm).take init.length ++ c₂ :: rest₂ := by
        rw [← hdrop, List.take_append_drop]
      rw [hcs'split, List.map_append] at hL2
      exact linked_suffix hL2
    have hCleanSuf : ∀ c ∈ c₂ :: rest₂, nextStart c.toConn = .listen →
        proj (entries (startPrefix c.agreed c.log)) = [] := by
      intro c hc hns
      have hcs'split : cs' nm = (cs' nm).take init.length ++ c₂ :: rest₂ := by
        rw [← hdrop, List.take_append_drop]
      exact rows'.listen_start_clean nm hnm2 c (by rw [hcs'split]; exact List.mem_append_right _ hc) hns
    have hAllPeer := tail_no_rx_of_suffix hLkSuf hCleanSuf hc2Start hc2Peer hc2NotReopen hRestNoRx
    have hinc'Mem : inc' ∈ c₂ :: rest₂ := by
      have hcs'split : cs' nm = (cs' nm).take init.length ++ c₂ :: rest₂ := by
        rw [← hdrop, List.take_append_drop]
      rw [hcs'split, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at last'
      exact List.mem_of_getLast? last'
    have hnoPeer' := hAllPeer inc' hinc'Mem
    rw [hnoPeer'] at hsomePeer'
    cases hsomePeer'

/-- **Bridge B (`ArriveObl → TakenArriveObl` for crossing `<SYN>`):** if a
`.Done` arrival deterministically transitions a sent `SYN-SENT` row at `slot`
into `.SynReceived` while keeping `generation`, then any `ArriveObl` proof for
it must be a `TakenArriveObl`. -/
theorem takenArriveObl_of_arriveObl_of_synSent_crossing {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {slot : Usize} {row afterRow : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (afterSelected : SlotSome mem after slot afterRow)
    (afterState : afterRow.state = .SynReceived)
    (sameGen : afterRow.generation = row.generation)
    (hobl : ArriveObl mem laws config key s l h now b) :
    TakenArriveObl mem laws config key s l h now b :=
  takenArriveObl_of_arriveObl_of_synSent_peerSyn rel selected state sent harr afterSelected
    (.inl afterState) sameGen hobl

/-- **Bridge C (`ArriveObl → TakenArriveObl` for `<SYN,ACK>` to `ESTABLISHED` / `CLOSE-WAIT`):**
if a `.Done` arrival deterministically transitions a sent `SYN-SENT` row at
`slot` into `.Established` or `.CloseWait` while keeping `generation`, then any
`ArriveObl` proof for it must be a `TakenArriveObl`. -/
theorem takenArriveObl_of_arriveObl_of_synSent_est {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {slot : Usize} {row afterRow : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (afterSelected : SlotSome mem after slot afterRow)
    (afterState : afterRow.state = .Established ∨ afterRow.state = .CloseWait)
    (sameGen : afterRow.generation = row.generation)
    (hobl : ArriveObl mem laws config key s l h now b) :
    TakenArriveObl mem laws config key s l h now b :=
  takenArriveObl_of_arriveObl_of_synSent_peerSyn rel selected state sent harr afterSelected
    (.inr afterState) sameGen hobl

/-- Zero-duplication `TakenArriveObl` wrapper for
`TcpLayerTopHandshakeSynSentCrossingArrive.arrive_synSent_crossing`. -/
theorem arrive_synSent_crossing_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (guard : SynSentCrossingGuard mem row decoded)
    (rowOk : CrossingRowOk) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    refine arrive_synSent_crossing H target state sent quiet ?_ rowOk
    intro proto' dg' src' dst' net' bytes' decoded' hb haddr' hnet' hdg' hdec'
    have hdgEq : dg' = dg := by cases hb; rfl
    subst dg'
    rw [addresses] at haddr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr')
    rw [network] at hnet'; obtain rfl := Option.some.inj (ok_inj hnet')
    rw [datagram] at hdg'; obtain rfl := ok_inj hdg'
    rw [decode] at hdec'
    have hdecEq : decoded = decoded' := by have eq := ok_inj hdec'; cases eq; rfl
    subst decoded'
    exact guard
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, startClock, startCount, startRows⟩ := equiv
  change start.clock = eff at startClock
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selected
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, (startRows slot).trans rowRun⟩
  have startFind : Tcp.find_for mem { start with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot) :=
    TcpLayerTopDataTake.find_for_congr mem s { start with clock := eff } net _ _
      startCount startRows _ find
  obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  have hwf := (rows.slot_wf slot row ⟨count, countRun, indexBound, rowRun⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 tuple
  obtain ⟨_, _, unaNext, nextMax, maxLimit, _⟩ := hwf
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have hshift : row.agreed.receive_shift.val ≤ 14 := by
    have hwfShift := (rows.slot_wf slot row ⟨count, countRun, indexBound, rowRun⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max now.val ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row ⟨count, countRun, indexBound, rowRun⟩ (by simp [state])).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row ⟨count, countRun, indexBound, rowRun⟩) clockLe
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segRead, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  obtain ⟨_, _, _, _, _, _, _, _, _, _, stampsEq, _, _, _, _, _, _⟩ :=
    decode_received_ok_spec_facts decode segRead
  obtain ⟨noAck, noRst, synSet, v, room0, pos⟩ := guard
  have roomAt : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [send_mss_for_frame, stampsEq, isSome_map]
    exact room0
  obtain ⟨afterRow, rowsFinal, hArrRow, htg, hcnt, hatRow, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.take_general_synSent_crossing
      mem laws start net bytes sy ce eff decode segRead (by rw [flags]; exact admitted)
      startFind startSelected state sent (by rw [startClock, Nat.max_self]) rowLe wake
      (by rw [twFar]; simp) unaLimit (by rw [flags]; exact noAck)
      (by rw [flags]; exact noRst) (by rw [flags]; exact synSet) roomAt pos hshift
  obtain ⟨afterRow', hArrRow', hst', hgen', _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v
      (by rw [flags]; exact noAck) (by rw [flags]; exact noRst) (by rw [flags]; exact synSet)
      roomAt pos hshift
  rw [hArrRow] at hArrRow'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hArrRow')
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { start with
      clock := eff
      rows := rowsFinal
      reports_owed := afterRow.reports.pending || (row.reports.pending || start.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || start.advice_owed }
  have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, afterHost) := by
    refine takes_arrive_of_take_with_ce mem s afterHost now proto dg (r := .Row slot)
      addresses network datagram syns ceRead ?_ unicast
    cases ce <;> simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using (takeEq.trans htg)
  have afterSlot : SlotSome mem afterHost slot afterRow :=
    ⟨count, hcnt.trans (startCount.trans countRun), indexBound, hatRow⟩
  exact takenArriveObl_of_arriveObl_of_synSent_crossing rel
    ⟨count, countRun, indexBound, rowRun⟩ state sent harr afterSlot hst' hgen' hobl

/-- Deterministic native host step for any `<SYN,ACK>` with acceptable ACK, no
RST, and nonzero effective send MSS (`v ≠ 0#u64`), covering BOTH bare `<SYN,ACK>`
(`Textual sg = false`) and textual `<SYN,ACK>` (`Textual sg = true`): leaves slot
`slot` in `.Established` or `.CloseWait` at the same `generation`. -/
private theorem synAck_native_after_est {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn} {v : U64}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true)
    (noRst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true)
    (goodAll : ∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
      ((ack <= row.send.iss) || (ack > row.send.max)) = false)
    (room0 : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok v)
    (pos : v ≠ 0#u64)
    (facts : SynSentFactsOk) :
    ∃ (afterHost : Tcp M Bf Rn Rw Ow) (afterRow : conn.Conn Bf Rn),
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, afterHost) ∧
      SlotSome mem afterHost slot afterRow ∧
      (afterRow.state = .Established ∨ afterRow.state = .CloseWait) ∧
      afterRow.generation = row.generation := by
  have rel := H.toRel
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, startClock, startCount, startRows⟩ := equiv
  change start.clock = eff at startClock
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selected
  have selected' : SlotSome mem s slot row := ⟨count, countRun, indexBound, rowRun⟩
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, (startRows slot).trans rowRun⟩
  have startFind : Tcp.find_for mem { start with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot) :=
    TcpLayerTopDataTake.find_for_congr mem s { start with clock := eff } net _ _
      startCount startRows _ find
  obtain ⟨cs, reads, rows, notBefore, _, records⟩ := H.witness_records
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected' tuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  have far : row.incarnation.recv_cold.early_fin = seq.FAR :=
    (facts rel reads rows records selected' state sent list matched).1.early_far
  have hwfRing := (rows.slot_wf slot row selected').1
  have hwf := (rows.slot_wf slot row selected').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 tuple
  obtain ⟨_, _, unaNext, nextMax, maxLimit, _, _, _, _, hshift, _, _, _, _, _, _,
    rttValid, rttBounded, _⟩ := hwf
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  obtain ⟨rfin0, _, maxBound, _, early0⟩ := (rows.pre_sync_clean slot row selected').2.2 state
  have una := (rows.syn_una_iss_sync slot row selected' tuple).1 (Or.inl state)
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max now.val ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected' (by simp [state])).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row selected') clockLe
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segRead, _, ackBits, flags, _, _, atEq, textEq, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  obtain ⟨_, receivedSwap, _, _, dataEq, _, _, _, _, textLen, stampsEq, _, _, _, _, _, _⟩ :=
    decode_received_ok_spec_facts decode segRead
  have textBound : sg.text.val < 4294967296 := by
    have := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 receivedSwap dataEq textLen
    omega
  have hfit : sg.at.val + sg.text.val ≤ bytes.length := by
    rw [atEq, textEq]; omega
  have roomAt : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [send_mss_for_frame, stampsEq, isSome_map]
    exact room0
  have roomAll : ∀ w, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok w → w ≠ 0#u64 := by
    intro w hw
    rw [roomAt] at hw
    obtain rfl := ok_inj hw
    exact pos
  obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
  have good : ((ack <= row.send.iss) || (ack > row.send.max)) = false :=
    goodAll ack (by rw [← ackBits]; exact lifted)
  have accepts : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    have hgood := good
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
    change (¬ ack.val ≤ row.send.iss.val) ∧ ¬ row.send.max.val < ack.val at hgood
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val
    rw [una]
    omega
  obtain ⟨afterRow, rowsFinal, hArrRow, htg, hcnt, hatRow, -⟩ :
      ∃ (after : conn.Conn Bf Rn) (rows_final : Rw),
        arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded.options.mss
          decoded.options.window_scale decoded.options.sack_permitted sg bytes
          row.agreed.receive_shift = ok (.None, after) ∧
        Tcp.take_general mem start net bytes sy ce eff =
          ok (.Row slot, { start with
            clock := eff
            rows := rows_final
            reports_owed := after.reports.pending || (row.reports.pending || start.reports_owed)
            advice_owed := row.retrans.negative_advice_owed || start.advice_owed }) ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count start.rows ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final slot = ok (some after) ∧
        ∀ j, j ≠ slot → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row start.rows j := by
    by_cases htex : Textual sg = true
    · exact TcpLayerTopHandshakeSynSentEstText.take_general_synSent_synAck_text
        mem laws (bufLaw laws) (runsLaw laws) start net bytes sy ce eff decode segRead
        (by rw [flags]; exact admitted) startFind startSelected state sent
        (by rw [startClock, Nat.max_self]) rowLe wake (by rw [twFar]; simp) unaLimit
        (by rw [flags]; exact ackSet) lifted good accepts (by rw [flags]; exact noRst)
        (by rw [flags]; exact synSet) roomAt pos hshift rttValid rttBounded rfin0 early0
        far hwfRing textBound hfit htex
    · exact TcpLayerTopHandshakeSynSentEstRow.take_general_synSent_synAck_bare
        mem laws (bufLaw laws) start net bytes sy ce eff decode segRead
        (by rw [flags]; exact admitted) startFind startSelected state sent
        (by rw [startClock, Nat.max_self]) rowLe wake (by rw [twFar]; simp) unaLimit
        (by rw [flags]; exact ackSet) lifted good accepts (by rw [flags]; exact noRst)
        (by rw [flags]; exact synSet) roomAt pos hshift rttValid rttBounded hwfRing.2.1
        (Bool.eq_false_iff.mpr htex)
  obtain ⟨-, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, _, _, hagree,
    hmasked, hack1, hacked, hoffered, -, -, -, -, -, hAfter⟩ :=
    TcpLayerTopHandshakeSynSentEstText.synAck_after_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) { row with now := eff } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
      ack (by rw [flags]; exact ackSet) lifted good accepts (by rw [flags]; exact noRst)
      (by rw [flags]; exact synSet) roomAll hshift rfin0 early0 far hwfRing textBound hfit hArrRow
  obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, o_gen, _, _, _⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.synAck_offered_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg row.agreed.receive_shift ack hshift lifted
      hheard hagree hmasked hack1 rfl hacked hoffered
  have hst' : afterRow.state = .Established ∨ afterRow.state = .CloseWait := by
    rcases hAfter.state with h1 | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hgen' : afterRow.generation = row.generation := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hAfter.shape
    exact o_gen
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { start with
      clock := eff
      rows := rowsFinal
      reports_owed := afterRow.reports.pending || (row.reports.pending || start.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || start.advice_owed }
  have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, afterHost) := by
    refine takes_arrive_of_take_with_ce mem s afterHost now proto dg (r := .Row slot)
      addresses network datagram syns ceRead ?_ unicast
    cases ce <;> simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using (takeEq.trans htg)
  have afterSlot : SlotSome mem afterHost slot afterRow :=
    ⟨count, hcnt.trans (startCount.trans countRun), indexBound, hatRow⟩
  exact ⟨afterHost, afterRow, harr, afterSlot, hst', hgen'⟩

/-- Zero-duplication `TakenArriveObl` wrapper for
`TcpLayerTopHandshakeSynSentEstArrive.arrive_synSent_synAck_bare`. -/
theorem arrive_synSent_synAck_bare_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (guard : SynSentSynAckBareGuard mem row decoded bytes)
    (facts : SynSentFactsOk)
    (react : SynAckReactOk) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    refine arrive_synSent_synAck_bare H target state sent quiet ?_ facts react
    intro proto' dg' src' dst' net' bytes' decoded' hb haddr' hnet' hdg' hdec'
    have hdgEq : dg' = dg := by cases hb; rfl
    subst dg'
    rw [addresses] at haddr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr')
    rw [network] at hnet'; obtain rfl := Option.some.inj (ok_inj hnet')
    rw [datagram] at hdg'; obtain rfl := ok_inj hdg'
    rw [decode] at hdec'
    have hdecEq : decoded = decoded' := by have eq := ok_inj hdec'; cases eq; rfl
    subst decoded'
    exact guard
  obtain ⟨ackSet, noRst, synSet, goodAll, ⟨v, room0, pos⟩, _⟩ := guard
  obtain ⟨afterHost, afterRow, harr, afterSlot, hst', hgen'⟩ :=
    synAck_native_after_est H addresses network datagram decode unicast syns admitted find
      selected state sent quiet ackSet noRst synSet goodAll room0 pos facts
  exact takenArriveObl_of_arriveObl_of_synSent_est rel selected state sent harr afterSlot
    hst' hgen' hobl

/-- Zero-duplication `TakenArriveObl` wrapper for `SynAckTextArriveOk`
(textual `<SYN,ACK>` with URG, text, or FIN). -/
theorem arrive_synSent_synAck_text_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (guard : SynSentSynAckTextGuard mem row decoded bytes)
    (facts : SynSentFactsOk)
    (text : SynAckTextArriveOk) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    refine text H target state sent quiet ?_
    intro proto' dg' src' dst' net' bytes' decoded' hb haddr' hnet' hdg' hdec'
    have hdgEq : dg' = dg := by cases hb; rfl
    subst dg'
    rw [addresses] at haddr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr')
    rw [network] at hnet'; obtain rfl := Option.some.inj (ok_inj hnet')
    rw [datagram] at hdg'; obtain rfl := ok_inj hdg'
    rw [decode] at hdec'
    have hdecEq : decoded = decoded' := by have eq := ok_inj hdec'; cases eq; rfl
    subst decoded'
    exact guard
  obtain ⟨ackSet, noRst, synSet, goodAll, ⟨v, room0, pos⟩, _⟩ := guard
  obtain ⟨afterHost, afterRow, harr, afterSlot, hst', hgen'⟩ :=
    synAck_native_after_est H addresses network datagram decode unicast syns admitted find
      selected state sent quiet ackSet noRst synSet goodAll room0 pos facts
  exact takenArriveObl_of_arriveObl_of_synSent_est rel selected state sent harr afterSlot
    hst' hgen' hobl

/-- Combined `TakenArriveObl` for any nonzero-MSS `<SYN,ACK>` (`SynSent → Established / CloseWait`),
splitting on `Textual sg` between `arrive_synSent_synAck_bare_taken` and
`arrive_synSent_synAck_text_taken`. -/
theorem arrive_synSent_synAck_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn} {v : U64}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment)
    (ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true)
    (room0 : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok v)
    (pos : v ≠ 0#u64) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨synSet, noRst, acceptable⟩ := proc
  by_cases bare : ∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg → Textual sg = false
  · exact arrive_synSent_synAck_bare_taken H addresses network datagram decode unicast syns
      admitted find selected state sent quiet
      ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, room0, pos⟩, bare⟩ facts react
  · have textual : ∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg → Textual sg = true := by
      intro sg segRead
      cases plain : Textual sg
      · exfalso
        apply bare
        intro sg' segRead'
        obtain rfl := ok_inj (segRead.symm.trans segRead')
        exact plain
      · rfl
    exact arrive_synSent_synAck_text_taken H addresses network datagram decode unicast syns
      admitted find selected state sent quiet
      ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, room0, pos⟩, textual⟩ facts text

/-! ## Section 4: Taken `SynSentProcessGuard` dispatcher, `takenEmpty`, and `connected_synSent_of_process` -/

/-- Abstract bundle of taken-arrival inputs for the 4 non-full `SynSentProcessGuard` arms. -/
structure SynSentComposeInputs {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  /-- Path MSS floor for a `SYN-SENT` row (leaves room past the 12-byte Timestamps option). -/
  pathRoom : PathRoomOk mem laws config key
  /-- Per-slot `ProcRowOk` for a crossing `<SYN>` (`SynSent → SynReceived`). -/
  crossingRowOk : CrossingRowOk
  /-- Zero-MSS `<SYN,ACK>` with room in the reset ring (`s.owed_len < cap`):
  resets the row and queues `<SEQ=SEG.ACK><CTL=RST>`. -/
  zeroMssSynAck : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem s slot row → row.state = .SynSent →
    row.send.iss.val < row.send.max.val →
    ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR) →
    SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment →
    ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true →
    arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64 →
    s.owed_len.val < ((owedLaw laws).view s.owed).length →
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))
  /-- Nonzero-MSS `<SYN,ACK>` (`SynSent → Established` / `CloseWait`). -/
  synAckEst : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn) (v : U64),
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem s slot row → row.state = .SynSent →
    row.send.iss.val < row.send.max.val →
    ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR) →
    SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment →
    ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true →
    arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok v →
    v ≠ 0#u64 →
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))
  /-- A sent `SYN-SENT` row of a host of the carried relation has no Timestamps in use. -/
  stampsOff : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
    row.agreed.stamps = .Off

/-- Constructs `SynSentComposeInputs` from the 5 canonical named inputs of
`TcpLayerTopHandshakeSynSentProcess.arrive_synSent_process`. -/
theorem synSentComposeInputs_of_process {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (pathRoom : PathRoomOk mem laws config key) (crossingOk : CrossingRowOk)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk) :
    SynSentComposeInputs mem laws config key where
  pathRoom := pathRoom
  crossingRowOk := crossingOk
  zeroMssSynAck := fun _ _ _ _ _ _ _ _ _ _ H addresses network datagram decode unicast syns
      admitted find selected state sent quiet proc ackSet zero room =>
    arrive_synSent_zeroMss_synAck_taken H.toRel addresses network datagram decode unicast syns
      admitted find selected state sent quiet (pathRoom H selected state)
      ⟨ackSet, proc.2.1, proc.1, proc.2.2 ackSet, zero, room⟩
  synAckEst := fun _ _ _ _ _ _ _ _ _ _ _ rel addresses network datagram decode unicast syns
      admitted find selected state sent quiet proc ackSet room0 pos =>
    arrive_synSent_synAck_taken rel facts react text addresses network datagram decode unicast
      syns admitted find selected state sent quiet proc ackSet room0 pos
  stampsOff := fun H selected state sent =>
    TcpLayerTopHandshakeSynSentProcess.stampsOff_of_plus facts H selected state sent

/-- **4-arm taken `SynSentProcessGuard` dispatcher (non-full reset ring):**
when `s.owed_len.val < cap` (in particular when `s.owed_len.val = 0`), every
quiet sent `SYN-SENT` arrival satisfying `SynSentProcessGuard` is taken
(`TakenArriveObl`). -/
theorem arrive_synSent_process_taken_of_arms {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (inputs : SynSentComposeInputs mem laws config key)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  obtain ⟨v, hv⟩ := send_mss_for_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps)
  by_cases hzero : v = 0#u64
  · subst hzero
    by_cases hack : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · exact inputs.zeroMssSynAck proto dg src dst net bytes decoded sy slot row H
        addresses network datagram decode unicast syns admitted find selected state sent quiet
        proc hack hv hroom
    · exact arrive_synSent_zeroMss_bare_taken rel addresses network datagram decode unicast syns
        admitted find selected state sent quiet (inputs.pathRoom H selected state)
        ⟨Bool.eq_false_iff.mpr hack, proc.2.1, proc.1, hv, hroom⟩
        (inputs.stampsOff H selected state sent)
  · by_cases hack : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · exact inputs.synAckEst proto dg src dst net bytes decoded sy slot row v H
        addresses network datagram decode unicast syns admitted find selected state sent quiet
        proc hack hv hzero
    · exact arrive_synSent_crossing_taken H addresses network datagram decode unicast syns
        admitted find selected state sent quiet
        ⟨Bool.eq_false_iff.mpr hack, proc.2.1, proc.1, v, hv, hzero⟩ inputs.crossingRowOk

/-- Concrete 4-arm taken `SynSentProcessGuard` dispatcher directly from the 5
canonical named inputs of `TcpLayerTopHandshakeSynSentProcess.arrive_synSent_process`. -/
theorem arrive_synSent_process_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (pathRoom : PathRoomOk mem laws config key) (crossingOk : CrossingRowOk)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arrive_synSent_process_taken_of_arms H hroom
    (synSentComposeInputs_of_process pathRoom crossingOk facts react text)
    addresses network datagram decode unicast syns admitted find selected state sent quiet proc

/-- **`takenEmpty` (`SynSentDueInputs.processTakenEmptyQueue`) on a ticked host
carrying `TcpTopInvPlus`:** after a due-timer tick that leaves `after.owed_len.val = 0`, the reset ring has
room (`0 < cap`), so `arrive_synSent_process_taken` discharges the post-tick
taken continuation directly from `pathRoom`, `crossingOk`, `facts`, `react`, and
`text`. -/
theorem takenEmpty_of_process {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {now : U64} {h : List LayerEv}
    (pathRoom : PathRoomOk mem laws config key) (crossingOk : CrossingRowOk)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk)
    {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn)
    (empty : after.owed_len.val = 0)
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key after l' h)
    (clock : after.clock = effNow s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem after slot current)
    (state : current.state = .SynSent)
    (_currentNow : current.now = effNow s now)
    (sent : current.send.iss.val < current.send.max.val)
    (quiet : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR))
    (process : SynSentProcessGuard current decoded.fields.flags decoded.fields.acknowledgment) :
    TakenArriveObl mem laws config key after l' h (effNow s now) (.Upward (.Transport proto dg)) := by
  have clockEq : (tcpHostForm config.receive_bytes key).clock l' (effNow s now) =
      (effNow s now).val := by
    change max (effNow s now).val ((tcpHostForm config.receive_bytes key).latest l') = _
    rw [← H.toRel.clock_inv.clock_eq, clock, Nat.max_self]
  have room : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
    rw [empty]; exact H.toRel.clock_inv.owed_cap_pos
  exact arrive_synSent_process_taken H room pathRoom crossingOk facts react text
    addresses network datagram decode unicast syns admitted find selected state sent
    (by rw [clockEq]; exact quiet) process

/-- **Top `SYN-SENT` composer (`connected_synSent_of_process`):** connects
`TcpLayerTopHandshakeSynSentFolded.connected_synSent_of_remainder` directly to
`TcpLayerTopHandshakeSynSentProcess.synSentRemainder_of` with
`prepare`/`prepareAfter` discharged from `prepareTotal`; the two post-tick
continuations are named (`SynSentAfterTickOk`). Matches `TcpLayerTopAssemblyDischarges.connected_synSent_live`'s
conclusion (unfolded `ConnectedHandshakeArrival ... .SynSent`) verbatim. -/
theorem connected_synSent_of_process {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynSent →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs slot row (effNow s now))
    (afterTick : TcpLayerTopHandshakeSynSentProcess.SynSentAfterTickOk mem laws config key s h now)
    (pathRoom : PathRoomOk mem laws config key) (crossingOk : CrossingRowOk)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk)
    (stampsOff : TcpLayerTopHandshakeSynSentFolded.SynSentStampsOff mem laws config key) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now H.toRel pos (prepareTotal now H.toRel)
  have prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopRel mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now) :=
    fun {after _} hRel hpos =>
      TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
        (effNow s now) hRel hpos (prepareTotal (effNow s now) hRel)
  exact connected_synSent_of_remainder H.toRel prepare
    (TcpLayerTopHandshakeSynSentProcess.synSentRemainder_of H prepare unsent tickInputs
      prepareAfter afterTick pathRoom crossingOk facts react text stampsOff)
    stampsOff

#print axioms arriveObl_of_takenArriveObl
#print axioms take_general_syn_sent_unsent
#print axioms synSent_unsent_ack_controlOnly
#print axioms synSent_unsent_quiet_ack_arriveObl
#print axioms takenArriveObl_of_arriveObl_of_queued_reset
#print axioms arrive_synSent_zeroMss_bare_taken
#print axioms arrive_synSent_zeroMss_synAck_taken
#print axioms takenArriveObl_of_arriveObl_of_synSent_peerSyn
#print axioms takenArriveObl_of_arriveObl_of_synSent_crossing
#print axioms takenArriveObl_of_arriveObl_of_synSent_est
#print axioms arrive_synSent_crossing_taken
#print axioms arrive_synSent_synAck_bare_taken
#print axioms arrive_synSent_synAck_text_taken
#print axioms arrive_synSent_synAck_taken
#print axioms synSentComposeInputs_of_process
#print axioms arrive_synSent_process_taken_of_arms
#print axioms arrive_synSent_process_taken
#print axioms takenEmpty_of_process
#print axioms connected_synSent_of_process

end TcpLayerTopHandshakeSynSentCompose
