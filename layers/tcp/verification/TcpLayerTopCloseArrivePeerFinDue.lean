import TcpLayerTopCloseArriveOpenDueClose
import TcpLayerTopCloseArrivePeerFin

/-! # Phase 3 (close): a peer `<FIN>` arrival on an open data row with a timer due

RFC 9293 3.10.7.4, eighth step: a segment carrying `<FIN>` for a row in
ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 or CLOSE-WAIT. This module covers the
arrival whose row has its wake timer due at the arrival clock (the `peerFinDue`
input of `TcpLayerTopAssemblyDischarges.closeInputs_live`).

`Tcp.take_general` ticks the selected row first (`Tcp.tick_row_for_take`),
then handles the segment on the ticked row. The tick and its records come from
`TcpLayerTopTimersTickRtoOk.arrival_due_tick_records` (with the Phase 4
`TickRecordInputs` and `TickDeferredReceipt`). Then:

* the tick closed the row: the second lookup and the closed-port or listener
  arms, `TcpLayerTopCloseArriveOpenDueClose.arrive_open_tick_closed`;
* the tick kept the row in its state: the peer-`<FIN>` arrival on the ticked
  row (`PeerFinKeptArm`).

`peerFinDue_of_arms` concludes exactly the type of `peerFinDue`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArrivalRoute TcpLayerTopCloseArrivalInputs
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopTimersTickRtoOk (TickRecordInputs TickDeferredReceipt)
open TcpLayerTopCloseArriveClosingDueClose (ClosingDeferredDue)
open TcpLayerTopHandshakeTakeRow (TakeOut)

set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinDue

/-- A segment carrying `<FIN>` for an open data row bypasses header prediction
(`take_with_ce` enters `take_general` after releasing the row borrow), as a
`CLOSING` or `LAST-ACK` row does (`closing_public_take_general`). -/
theorem peerFin_public_take_general {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row true)
    (openRow : IsOpenDataState row.state)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b) :
    ∃ net bytes sy ce rows,
      let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
      TcpTopRel mem laws config key start l h ∧
      (∃ proto dg src dst decoded,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some i) ∧ SlotSome mem start i row ∧ ce_of net dg = ok ce) ∧
      TargetsRow mem start b i row true ∧
      ∀ r after, Tcp.take_general mem start net bytes sy ce now = ok (r, after) →
        (tcpTakes mem).arrive s now b = ok (.Done, after) := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := TcpLayerTopCloseArriveCommon.dgCeBit dg
  have readCe : ce_of net dg = ok ce :=
    TcpLayerTopCloseArriveCommon.ce_of_eq_dgCeBit addresses network
  have closing : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ true = true) :=
    .inr ⟨openRow, rfl⟩
  obtain ⟨rows, same, raw⟩ :=
    take_with_ce_phase3_to_general_received mem laws s net bytes sy ce now decode find slot fin closing
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have started : TcpTopRel mem laws config key start l h :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv (s0 := start) (s := s)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2⟩ rel
  have found : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    find_for_congr_ok mem same net _ _ find
  have startSlot : SlotSome mem start i row := by
    obtain ⟨count, counted, inside, readRow⟩ := slot
    exact ⟨count, same.1.trans counted, inside, (same.2 i).trans readRow⟩
  refine ⟨net, bytes, sy, ce, rows, started,
    ⟨proto, dg, src, dst, decoded, input, addresses, network, datagram, decode, syns,
      keep, found, startSlot, readCe⟩,
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
      decode, syns, keep, found, startSlot, fin⟩, ?_⟩
  intro r after run
  have rerun : Tcp.take_general mem { s with clock := effNow s now, rows := rows } net bytes sy ce
      (effNow s now) = Tcp.take_general mem start net bytes sy ce now := by
    unfold Tcp.take_general Tcp.step_clock
    by_cases later : now > s.clock
    · have notLater : ¬ now > now := Nat.lt_irrefl _
      simp only [effNow, later, ↓reduceIte, notLater, start, bind_ok, uncurry_apply_pair]
    · simp only [effNow, later, ↓reduceIte, lt_irrefl, start, bind_ok, uncurry_apply_pair]
  rw [input]
  exact takes_arrive_of_take_with_ce mem s after now proto dg addresses network datagram syns readCe
    (raw.trans (rerun.trans run)) (unicast _ _ _ _ _ input addresses network)

/-- After a tick that kept the selected open data row (`closed = false`, the
slot holding `row1` in an open data state), `Tcp.take_general` continues on
`row1`: the `TakeOut` of the four open data states, with no reset owed. -/
theorem take_general_open_after_kept_tick {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {s2 : Tcp M Bf Rn Rw Ow} {row1 : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } i now1 = ok (false, s2))
    (hslot : SlotSome mem s2 i row1)
    (hst : IsOpenDataState row1.state) :
    ∃ (back2 : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (present : Bool) (ecr : U32),
      TakeOut mem laws s net bytes sy ce now now1 decoded sg i s2 row1 back2 ends false present ecr ∧
      (∀ final : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back2 (some final)) =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some final)) i = ok (some final) ∧
        (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some final)) j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j)) := by
  obtain ⟨_, _, _, hrow2⟩ := hslot
  obtain ⟨o2, back2, erow2, emut2⟩ := laws.rows.1 s2.rows i
  rw [hrow2] at erow2
  obtain rfl := TcpLayerArrive.ok_inj erow2
  have hreset := TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem s2 i row1 sg
    hrow2 (Or.inr hst)
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hout : TakeOut mem laws s net bytes sy ce now now1 decoded sg i s2 row1 back2 ends false
      present ecr := by
    cases hstEq : row1.state with
    | Established =>
      exact TcpLayerTopCloseArriveFinTake.take_general_established_spec mem laws s net bytes sy ce
        now now1 decoded sg i s2 row1 back2 ends false present ecr hclk hdec hseg hign hmarks
        hfind htick emut2 hstEq hends (fun _ => hreset)
    | FinWait1 =>
      exact TcpLayerTopCloseArriveFinTake.take_general_finWait1_spec mem laws s net bytes sy ce
        now now1 decoded sg i s2 row1 back2 ends false present ecr hclk hdec hseg hign hmarks
        hfind htick emut2 hstEq hends (fun _ => hreset)
    | FinWait2 =>
      exact TcpLayerTopCloseArriveFinTake.take_general_finWait2_spec mem laws s net bytes sy ce
        now now1 decoded sg i s2 row1 back2 ends false present ecr hclk hdec hseg hign hmarks
        hfind htick emut2 hstEq hends (fun _ => hreset)
    | CloseWait =>
      exact TcpLayerTopCloseArrivePeerFin.take_general_closeWait_spec mem laws s net bytes sy ce
        now now1 decoded sg i s2 row1 back2 ends false present ecr hclk hdec hseg hign hmarks
        hfind htick emut2 hstEq hends (fun _ => hreset)
    | _ => rw [hstEq] at hst; exact False.elim hst
  refine ⟨back2, ends, present, ecr, hout, fun final => ?_⟩
  obtain ⟨ecount2, eread2⟩ := laws.rows.2.1 s2.rows i row1 back2 emut2 final
  refine ⟨ecount2, by rw [eread2]; simp, fun j hj => ?_⟩
  rw [eread2]; simp only [hj, ↓reduceIte]

/-- After a kept tick, the arrival that leaves the row neither `Closed` nor
`Listen` with no reply writes the row back at slot `i`. -/
theorem take_general_open_after_kept_tick_row {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {s2 : Tcp M Bf Rn Rw Ow} {row1 final : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } i now1 = ok (false, s2))
    (hslot : SlotSome mem s2 i row1)
    (hst : IsOpenDataState row1.state)
    (harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row1 s2.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce now1 =
        ok (arrive.Reply.None, final))
    (hfinal : final.state ≠ .Closed ∧ final.state ≠ .Listen) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s2 with
          rows := rows_final
          reports_owed := final.reports.pending || s2.reports_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j) := by
  obtain ⟨back2, ends, present, ecr, hout, hrows⟩ :=
    take_general_open_after_kept_tick mem laws s net bytes sy ce now now1 hdec hseg hign hfind
      hclk htick hslot hst
  obtain ⟨tos, htos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    final 0#u64 0#u64 arrive.RST
  have hmarksF : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst final tos final.hop_limit :=
    ⟨fun hc => (by rcases hc with hc | hc; exact absurd hc hfinal.1; exact absurd hc hfinal.2),
      fun _ => ⟨htos, rfl⟩⟩
  have htake := (hout.2 (by rintro ⟨_, h⟩; cases h) .None final tos final.hop_limit harr hmarksF).1 rfl
  obtain ⟨hcnt, hat, hother⟩ := hrows final
  exact ⟨back2 (some final), htake, hcnt, hat, hother⟩

/-- After a kept tick, an arrival that closes the row (`<RST>`) with no reply
writes the closed row back at slot `i`. -/
theorem take_general_open_after_kept_tick_closed {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {s2 : Tcp M Bf Rn Rw Ow} {row1 final : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } i now1 = ok (false, s2))
    (hslot : SlotSome mem s2 i row1)
    (hst : IsOpenDataState row1.state)
    (harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row1 s2.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce now1 =
        ok (arrive.Reply.None, final))
    (hfinal : final.state = .Closed) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s2 with
          rows := rows_final
          reports_owed := final.reports.pending || s2.reports_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j) := by
  obtain ⟨back2, ends, present, ecr, hout, hrows⟩ :=
    take_general_open_after_kept_tick mem laws s net bytes sy ce now now1 hdec hseg hign hfind
      hclk htick hslot hst
  have hmarksF : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst final 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun hn => False.elim (hn.1 hfinal)⟩
  have htake := (hout.2 (by rintro ⟨_, h⟩; cases h) .None final 0#u8 none harr hmarksF).1 rfl
  obtain ⟨hcnt, hat, hother⟩ := hrows final
  exact ⟨back2 (some final), htake, hcnt, hat, hother⟩

section Arms

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize)

/-- The `controlOnly` of a full-reset-ring arrival after the due tick closed an
open data row through the R2 abort of a deferred first send (`SND.UNA =
SND.MAX`, `ClosingDeferredDue`). `controlOnly` reads `earliestRtoPosition`,
which holds the deferred first send's origin;
`TcpLayerTopCloseArriveDeferredControl.peerFinDeferredControl_of_plus` proves it. -/
def PeerFinDeferredControl : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) {i : Usize} {row : conn.Conn Bf Rn},
    TcpTopRel mem laws config key s l h →
    SelectedCloseArrival mem laws config key s l b i row true →
    IsOpenDataState row.state →
    ClosingDeferredDue row (effNow s now) →
    R2Hit row (effNow s now) →
    s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))

/-- The arrival after a due tick that kept the open data row in its state: the
public take on `start` stepped the clock and ticked slot `i` (`closed = false`)
to `after`, whose slot `i` holds `current` in the row's state, with the tick's
events, records and timing. What remains is the peer-`<FIN>` segment on
`current` (`arrive_row_with` ticks `current` again at the same clock, then runs
the RFC 9293 3.10.7.4 checks). -/
def PeerFinKeptArm : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) {i : Usize} {row : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {rows : Rw} {after : Tcp M Bf Rn Rw Ow} {current : conn.Conn Bf Rn}
    {events : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)},
    TcpTopRel mem laws config key s l h →
    SelectedCloseArrival mem laws config key s l b i row true →
    IsOpenDataState row.state →
    TcpLayerTopCloseArriveCommon.DestinationUnicast b →
    TcpTopRel mem laws config key { s with rows := rows } l h →
    (∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem { s with rows := rows } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem { s with rows := rows } i row ∧ ce_of net dg = ok ce) →
    TargetsRow mem { s with rows := rows } b i row true →
    (∀ r final, Tcp.take_general mem { s with rows := rows } net bytes sy ce now =
        ok (r, final) →
      (tcpTakes mem).arrive s now b = ok (.Done, final)) →
    Tcp.step_clock mem { s with rows := rows } now =
      ok (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now,
        stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) →
    Tcp.tick_row_for_take mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) i
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) = ok (false, after) →
    TickFrame mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) after i →
    SlotSome mem after i current →
    current.state = row.state →
    TcpTopRel mem laws config key after (l ++ events) h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs →
    RowsInv mem laws config key after cs (l ++ events) →
    NotBeforeInv mem laws after cs (l ++ events) →
    DueInv mem laws after cs (l ++ events) →
    (tcpHostForm config.receive_bytes key).At
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val events →
    OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val →
    ArriveObl mem laws config key s l h now b

end Arms

section Due

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}

/-- **`peerFinDue`**: a Phase 3 arrival carrying the peer's `<FIN>` on a selected
open data row whose wake timer is due at the arrival. The take ticks the row
first (`arrival_due_tick_records`, from the Phase 4 inputs
`timerTickRecordInputs` and `timerTickDeferredReceipt`); a closing tick goes to
`arrive_open_tick_closed`, a state-keeping tick to the arrival on the ticked
row (`PeerFinKeptArm`). The conclusion is exactly the type of `peerFinDue` in
`TcpLayerTopAssemblyDischarges.closeInputs_live`. -/
theorem peerFinDue_of_arms
    (total : PrepareTotal mem laws config key)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TickRecordInputs laws config key cs i row (effNow s now))
    (timerTickDeferredReceipt : TickDeferredReceipt laws config key)
    (deferredControl : PeerFinDeferredControl mem laws config key)
    (kept : PeerFinKeptArm mem laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row,
        SelectedCloseArrival mem laws config key s l b i row true →
        IsOpenDataState row.state →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel phase i row selected openRow due
  have offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  refine arrive_close_transport now b rel phase fun unicast => ?_
  obtain ⟨net, bytes, sy, ce, rows, startRel, observed, startTarget, publicRun⟩ :=
    peerFin_public_take_general now b rel selected.target openRow unicast
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, startSlot, _⟩ := observed
  obtain ⟨cs, reads, startRows, notBefore, dueBefore⟩ := startRel.witness
  have dueStart : TcpLayerTopTimersTickEarly.TickDue row (effNow start now) :=
    Or.inl ⟨due.1, due.2⟩
  obtain ⟨closed, after, current, events, cs', step, tick, frame, currentSlot, isClosed, stateOf,
    keptRel, keptReads, keptRows, keptNotBefore, keptDue, _, _, atTime, onTime⟩ :=
    TcpLayerTopTimersTickRtoOk.arrival_due_tick_records now startRel reads startRows notBefore
      dueBefore startSlot dueStart (timerTickRecordInputs now startRel reads startSlot)
      timerTickDeferredReceipt
  cases closed with
  | true =>
    exact TcpLayerTopCloseArriveOpenDueClose.arrive_open_tick_closed rel
      (TcpLayerTopCloseArrivalInputs.prepare_owed total now rel) offerRead openRow
      unicast startRel observed startTarget publicRun step tick frame currentSlot (isClosed.mp rfl)
      keptRel atTime onTime
      (fun defDue reached full => deferredControl now b rel selected openRow defDue reached full)
  | false =>
    have notClosed : current.state ≠ .Closed := fun hc => Bool.false_ne_true (isClosed.mpr hc)
    have sameState : current.state = row.state := by
      rcases stateOf with h0 | h0 | ⟨h0, _⟩
      · exact h0
      · exact absurd h0 notClosed
      · exact absurd h0 (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.1
    exact kept now b rel selected openRow unicast startRel observed startTarget publicRun step tick
      frame currentSlot sameState keptRel keptReads keptRows keptNotBefore keptDue atTime onTime

#print axioms peerFin_public_take_general
#print axioms take_general_open_after_kept_tick
#print axioms take_general_open_after_kept_tick_row
#print axioms take_general_open_after_kept_tick_closed
#print axioms peerFinDue_of_arms

end Due

end TcpLayerTopCloseArrivePeerFinDue
