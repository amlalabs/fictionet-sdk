import TcpLayerTopCloseArriveClosingDueClose
import TcpLayerTopCloseArrivePeerFinDue
import TcpLayerTopDataArriveDueClose
import TcpLayerTopTimersTickResidual
import TcpLayerTopRowsInvPlus

/-! # Phase 3/2 (close & open-data): `controlOnly` for due deferred-RTO R2 arrivals

When a non-`<RST>` segment targets a four-tuple row (`CLOSING`, `LAST-ACK`, or
an open data row `ESTABLISHED` / `FIN-WAIT-1` / `FIN-WAIT-2` / `CLOSE-WAIT`)
whose due tick aborts the connection via R2 on a waiting lower-layer-deferred
first send (`ClosingDeferredDue ∧ R2Hit`, where `SND.UNA = SND.MAX` leaves
`earliestOutstanding = none`), the updated `HostCalls.form.controlOnly`
(`RfcFormTcpCalls.lean:776`) accepts `(earliestRtoPosition inc.agreed (entries inc.log)).isSome = true`.

This module discharges the three deferred-control inputs of
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`:
1. `closingDueDeferredControl` (`row.state = .Closing`),
2. `TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl` (open data row, `hasFin = true`),
3. `TcpLayerTopDataArriveDueClose.DataDeferredControl` (open data row, `hasFin = false`).

Each `*_of_plus` reads only two leaves the plus-form top theorem
(`TcpLayerTopAssemblyPhase4Join.tcp_meets_rfc_plus_joined`) already takes:
`plusRecords` (`RowsInvPlus`, whose `RowRecovery.retrans_origin_sync` and
`handoff_sync` give the RTO position) and `originResidual`
(`TcpLayerTopTimersTickResidual.DeferredOriginResidual`, whose
`unheld_deferred` says an armed retransmission timer with nothing outstanding
and no ECN hold belongs to a waiting deferred first send).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen TcpLayerTopAssembly
open TcpLayerTopCloseArriveUntaken TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseArriveClosingDueClose TcpLayerTopRowsInvPlus
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue)
open TcpLayerTopTimersTickResidual (DeferredOriginResidual)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveDeferredControl

private theorem hasFourTuple_of_isOpenDataState {st : conn.State} (h : IsOpenDataState st) :
    HasFourTuple st := by
  cases st <;> simp [IsOpenDataState, HasFourTuple] at h ⊢

/-- Core `controlOnly` builder for any four-tuple row with a witnessed `HostReads`
and `(earliestRtoPosition ...).isSome = true`. -/
private theorem fourTuple_deferred_controlOnly_core {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (target : TargetsRow mem s b i row hasFin)
    (four : HasFourTuple row.state)
    (rtoPos : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  intro proto dg net bytes decoded seg hb hdata hdec hseg hnoRst
  obtain ⟨proto0, dg0, src0, dst0, net0, bytes0, decoded0, _, hb0, haddr0, hnet0, hdata0,
    hdec0, _, _, hfind0, hslot0, _⟩ := target
  have hsameB := hb0.symm.trans hb
  cases hsameB
  rw [hdata0] at hdata
  obtain rfl := (Result.ok_injective hdata).symm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, inc, last, matched, _⟩ :=
    (rows.slot_wf i row hslot0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
  have records : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    have nonempty : cs (slotRecordId i row) ≠ [] := by
      intro empty
      rw [empty] at last
      cases last
    rw [List.getLast?_eq_some_getLast nonempty] at last
    exact ⟨_, ((List.dropLast_append_getLast nonempty).symm.trans
      (congrArg (fun c => _ ++ [c]) (Option.some.inj last)))⟩
  obtain ⟨pre, split⟩ := records
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net0 decoded0.fields.source_port decoded0.fields.destination_port
      i row hfind0 hslot0 four
  have reversed : NetMatches net0 row.ends.network := by
    cases netEq : net0 <;> cases rowNet : row.ends.network <;>
      rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ := dg_addresses_ok dg
  rw [haddr0] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses)
  rw [hnet0] at readFamily
  obtain rfl := Option.some.inj (Result.ok_injective readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  let pair := matched.pair_eq four
  obtain ⟨spec0, received0, header0, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net0 bytes (.Ok decoded0) hdec0
  have wire0 : Received (TcpSegmentRfc.netOf net0) (tcpOcts bytes.val) (.accept spec0) := by
    cases net0 <;> exact received0
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨readSeg, read, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
  rw [hseg] at read
  obtain rfl := Result.ok_injective read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, hnoRst] at nativeRst
  have rstFalse : spec.header.flags.rst = false := by
    rw [header, ← flags]
    exact (Result.ok_injective nativeRst).symm
  have wireSwap0 := TcpLayerTopCloseArriveCommon.received_netSwap wire0
  have sameHdr : spec0.header = spec.header :=
    wire0.2.2.2.2.2.1.trans wire.2.2.2.2.2.1.symm
  have rstFalse0 : spec0.header.flags.rst = false := by
    rw [sameHdr]
    exact rstFalse
  obtain ⟨input, belowEq, dataRead, _⟩ :=
    TcpLayerTopCloseArriveUntaken.below_transport_eq h proto dg haddr0 hnet0 hdata0
  have headerEq : parseHeader input.bytes = spec0.header := by
    rw [dataRead]
    exact wireSwap0.2.2.2.2.2.1.symm
  let nm := slotRecordId i row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  have hrto : (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true :=
    rtoPos inc last matched
  rw [belowEq]
  exact ⟨cs, reads, Or.inr (Or.inr ⟨by rw [headerEq]; exact rstFalse0,
    nm, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    pair ▸ local_, pair ▸ remote,
    by rw [headerEq, ← pair, header0]; unfold endsToPair; rw [localPort],
    by rw [headerEq, ← pair, header0]; unfold endsToPair; rw [remotePort],
    Or.inr (Or.inr (Or.inl hrto))⟩)⟩

/-- The RTO position of a due deferred-first-send row: with data outstanding
`RowRecovery.retrans_origin_sync` gives `earliestRtoPosition = SND.UNA`; with
`SND.UNA = SND.MAX` the held arm carries `first_handoff = .Deferred`, the unheld
arm gets it from `DeferredOriginResidual.unheld_deferred`, and
`RowRecovery.handoff_sync` then gives the deferred origin at SND.UNA. -/
theorem rtoPos_of_deferredDue {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg} {eff : U64}
    (four : HasFourTuple row.state)
    (unaLeMax : row.send.una.val ≤ row.send.max.val)
    (recovery : TcpLayerTopRowRecovery.RowRecovery row inc)
    (origin : DeferredOriginResidual row inc)
    (defDue : ClosingDeferredDue row eff) :
    (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true := by
  by_cases flight : row.send.una.val < row.send.max.val
  · rw [(recovery.retrans_origin_sync four flight).1]; rfl
  · have idle : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
    have deferred : row.retrans.first_handoff = .Deferred := by
      rcases defDue with unheld | ⟨held, _⟩
      · have armed : row.timers.retransmit ≠ seq.FAR := by
          intro far
          have below := unheld.2.2.2.1.2
          rw [far] at below
          exact Nat.lt_irrefl _ below
        exact origin.unheld_deferred four idle armed unheld.2.2.2.2.2
      · exact held.2
    obtain ⟨_, _, _, _, pos, _⟩ := (recovery.handoff_sync four idle).1 deferred
    rw [pos]; rfl

/-- Any non-`<RST>` segment targeting a four-tuple row whose due tick closes it
through the R2 abort of a deferred first send (`ClosingDeferredDue`) satisfies
`controlOnly` on the pre-arrival log. The row facts come from the plus-form
leaves of the top theorem: `plusRecords` (`RowsInvPlus`, for `RowRecovery`) and
`originResidual` (`DeferredOriginResidual`), with the binder types of
`TcpLayerTopAssemblyPhase4Join.tcp_meets_rfc_plus_joined`. -/
theorem fourTuple_deferred_controlOnly_of_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l)
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l →
      DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        DeferredOriginResidual row inc)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {eff : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (four : HasFourTuple row.state)
    (defDue : ClosingDeferredDue row eff) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, _, notBefore, due⟩ := rel.witness
  have rowsPlus := plusRecords rel reads
  have slot : SlotSome mem s i row := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, slot, _⟩ := target
    exact slot
  have unaLeMax : row.send.una.val ≤ row.send.max.val := by
    obtain ⟨_, _, unaNxt, nxtMax, _⟩ :=
      (rowsPlus.1.slot_wf i row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
    exact Nat.le_trans unaNxt nxtMax
  refine fourTuple_deferred_controlOnly_core reads rowsPlus.1 target four (fun inc last _ => ?_)
  exact rtoPos_of_deferredDue four unaLeMax (rowsPlus.recovery slot last)
    (originResidual rel rowsPlus notBefore due i row slot inc last) defDue

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Discharge 1: `closingDueDeferredControl` of `tcp_meets_rfc_discharged` -/

/-- The `closingDueDeferredControl` input, from the plus-form leaves. -/
theorem closingDueDeferredControl_of_plus
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l)
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l →
      DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        DeferredOriginResidual row inc) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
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
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) :=
  fun _ _ rel _ _ _ selected state defDue _ _ =>
    fourTuple_deferred_controlOnly_of_plus plusRecords originResidual rel selected.target
      (by rw [state]; trivial) defDue

/-! ## Discharge 2: `PeerFinDeferredControl` -/

/-- `TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl`, from the plus-form leaves. -/
theorem peerFinDeferredControl_of_plus
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l)
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l →
      DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        DeferredOriginResidual row inc) :
    TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem laws config key := by
  intro _ _ _ _ _ _ _ rel selected openRow defDue _ _
  exact fourTuple_deferred_controlOnly_of_plus plusRecords originResidual rel selected.target
    (hasFourTuple_of_isOpenDataState openRow) defDue

/-! ## Discharge 3: `DataDeferredControl` -/

/-- `TcpLayerTopDataArriveDueClose.DataDeferredControl`, from the plus-form leaves. -/
theorem dataDeferredControl_of_plus
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l)
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l →
      DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        DeferredOriginResidual row inc) :
    TcpLayerTopDataArriveDueClose.DataDeferredControl mem laws config key := by
  intro _ _ _ _ _ _ _ rel target openRow defDue _ _
  exact fourTuple_deferred_controlOnly_of_plus plusRecords originResidual rel target
    (hasFourTuple_of_isOpenDataState openRow) defDue

#print axioms rtoPos_of_deferredDue
#print axioms fourTuple_deferred_controlOnly_of_plus
#print axioms closingDueDeferredControl_of_plus
#print axioms peerFinDeferredControl_of_plus
#print axioms dataDeferredControl_of_plus

end TcpLayerTopCloseArriveDeferredControl
