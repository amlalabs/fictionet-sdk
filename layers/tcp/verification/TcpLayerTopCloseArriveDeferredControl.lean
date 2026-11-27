import TcpLayerTopCloseArriveClosingDueClose
import TcpLayerTopRowsInvPlus

/-! # Phase 3/2 (close & open-data): `controlOnly` for due deferred-RTO R2 arrivals

When a non-`<RST>` segment targets a four-tuple row (`CLOSING`, `LAST-ACK`, or
an open data row `ESTABLISHED` / `FIN-WAIT-1` / `FIN-WAIT-2` / `CLOSE-WAIT`)
whose due tick aborts the connection via R2 on a waiting lower-layer-deferred
first send (`ClosingDeferredDue ∧ R2Hit`, where `SND.UNA = SND.MAX` leaves
`earliestOutstanding = none`), the updated `HostCalls.form.controlOnly`
(`RfcFormTcpCalls.lean:776`) accepts `(earliestRtoPosition inc.agreed (entries inc.log)).isSome = true`.

This module provides the uniform, zero-shortcut discharge across all three
downstream deferred-control premises:
1. `closingDueDeferredControl` (`TcpLayerTopAssemblyDischarges.lean:606-620`,
   `row.state = .Closing`),
2. `PeerFinDeferredControl` (`TcpLayerTopCloseArrivePeerFinDue.lean:266-282`,
   `IsOpenDataState row.state`, `hasFin = true`),
3. `DataDeferredControl` (`TcpLayerTopDataArriveDueClose.lean:247-263`,
   `IsOpenDataState row.state`, `hasFin = false`).

Each is proved in two forms:
- `*_of_invPlus`: directly from `TcpTopInvPlus` (`RowRecovery.handoff_sync` /
  `RowRecovery.retrans_origin_sync`), needing only `DeferredHandoffOnRetrans`
  on the unheld `TickDeferredDue` arm (and zero extra premises on the
  `TickHeldDeferred` arm, which already carries `first_handoff = .Deferred`);
- `*_of_timerCloseCond`: directly from bare `TcpTopRel` plus the tick's
  `TimerCloseCond ... .r2Timeout` witness.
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

set_option autoImplicit false

namespace TcpLayerTopCloseArriveDeferredControl

/-- Missing unheld-deferred row invariant connecting an armed, unheld
retransmission timer with `SND.UNA = SND.MAX` to `retrans.first_handoff = .Deferred`.
The `TickHeldDeferred` arm of `ClosingDeferredDue` already carries
`row.retrans.first_handoff = .Deferred` directly and does not use this. -/
def DeferredHandoffOnRetrans {B E : Type} (row : conn.Conn B E) : Prop :=
  row.send.una = row.send.max →
  row.timers.retransmit ≠ seq.FAR →
  row.ecn.timer_hold = false →
  row.retrans.first_handoff = .Deferred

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

/-- Any non-`<RST>` segment targeting a four-tuple row whose current incarnation
has an RTO position (`(earliestRtoPosition ...).isSome = true`, covering both
wire-outstanding segments and lower-layer-deferred first sends) satisfies
`controlOnly` on the pre-arrival log, regardless of which `net` argument is used
to re-decode the same wire bytes. -/
theorem fourTuple_deferred_controlOnly_of_rtoPos {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (four : HasFourTuple row.state)
    (rtoPos : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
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
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  exact fourTuple_deferred_controlOnly_core reads rows target four (rtoPos cs reads rows)

/-- Any non-`<RST>` segment targeting a four-tuple row whose current incarnation
satisfies `TimerCloseCond ... .r2Timeout` satisfies `controlOnly` on the
pre-arrival log. -/
theorem fourTuple_deferred_controlOnly_of_timerCloseCond {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {t : Nat}
    (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (four : HasFourTuple row.state)
    (r2Cond : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersCloseRfc.TimerCloseCond tcpEndpointConfig inc.agreed
          (entries inc.log) t .r2Timeout) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  refine fourTuple_deferred_controlOnly_of_rtoPos rel target four (fun cs reads _ inc last _ => ?_)
  obtain ⟨_, ⟨y, _, _, origin, _, _, _⟩, _⟩ := r2Cond cs reads inc last
  rw [origin]; rfl

/-- Any non-`<RST>` segment targeting a four-tuple row under `TcpTopInvPlus`
that satisfies `ClosingDeferredDue row eff` satisfies `controlOnly` on the
pre-arrival log (using `RowRecovery.handoff_sync` / `retrans_origin_sync`, with
`DeferredHandoffOnRetrans` used only on the unheld `TickDeferredDue` arm). -/
theorem fourTuple_deferred_controlOnly_of_invPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {eff : U64}
    (relPlus : TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (four : HasFourTuple row.state)
    (defDue : ClosingDeferredDue row eff)
    (unheldHandoff : TickDeferredDue row eff → DeferredHandoffOnRetrans row) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs0, reads0, rowsPlus0, _, _⟩ := relPlus.witness
  have hslot0 : SlotSome mem s i row := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, slot, _⟩ := target
    exact slot
  have huna_le_max : row.send.una.val ≤ row.send.max.val := by
    obtain ⟨_, _, huna_nxt, hnxt_max, _⟩ :=
      (rowsPlus0.1.slot_wf i row hslot0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
    exact Nat.le_trans huna_nxt hnxt_max
  refine fourTuple_deferred_controlOnly_core reads0 rowsPlus0.1 target four (fun inc hlast _ => ?_)
  have hrec := rowsPlus0.recovery hslot0 hlast
  by_cases hlt : row.send.una.val < row.send.max.val
  · have hpos := (hrec.retrans_origin_sync four hlt).1
    rw [hpos]; rfl
  · have huna_eq : row.send.una = row.send.max :=
      UScalar.eq_of_val_eq (by omega)
    have hdef : row.retrans.first_handoff = .Deferred := by
      rcases defDue with unheld | ⟨held, _⟩
      · have hret_ne : row.timers.retransmit ≠ seq.FAR := by
          intro heq
          have hltFar := unheld.2.2.2.1.2
          rw [heq] at hltFar
          exact Nat.lt_irrefl _ hltFar
        exact unheldHandoff unheld huna_eq hret_ne unheld.2.2.2.2.2
      · exact held.2
    obtain ⟨_, _, _, _, hpos, _⟩ := (hrec.handoff_sync four huna_eq).1 hdef
    rw [hpos]; rfl

/-! ## Discharge 1: `closingDueDeferredControl` (`TcpLayerTopAssemblyDischarges.lean:606-620`) -/

/-- Exact `closingDueDeferredControl` discharge from `TcpTopInvPlus` (using
`DeferredHandoffOnRetrans` only on the unheld `TickDeferredDue` arm). -/
theorem closingDueDeferredControl_of_invPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (relPlus : TcpTopInvPlus mem laws config key s l h)
    (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool)
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing)
    (defDue : ClosingDeferredDue row (effNow s now))
    (_r2 : R2Hit row (effNow s now))
    (_full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (unheldHandoff : TickDeferredDue row (effNow s now) → DeferredHandoffOnRetrans row) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) :=
  fourTuple_deferred_controlOnly_of_invPlus relPlus selected.target
    (by rw [state]; trivial) defDue unheldHandoff

/-- Exact `closingDueDeferredControl` discharge from bare `TcpTopRel` plus the
tick's `TimerCloseCond ... .r2Timeout` witness. -/
theorem closingDueDeferredControl_of_timerCloseCond {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h)
    (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool)
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing)
    (_defDue : ClosingDeferredDue row (effNow s now))
    (_r2 : R2Hit row (effNow s now))
    (_full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (r2Cond : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersCloseRfc.TimerCloseCond tcpEndpointConfig inc.agreed
          (entries inc.log) (effNow s now).val .r2Timeout) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) :=
  fourTuple_deferred_controlOnly_of_timerCloseCond rel selected.target
    (by rw [state]; trivial) r2Cond

/-! ## Discharge 2: `PeerFinDeferredControl` (`TcpLayerTopCloseArrivePeerFinDue.lean:266-282`) -/

/-- Exact `PeerFinDeferredControl` discharge from `TcpTopInvPlus` (using
`DeferredHandoffOnRetrans` only on the unheld `TickDeferredDue` arm). -/
theorem peerFinDeferredControl_of_invPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) {i : Usize} {row : conn.Conn Bf Rn}
    (relPlus : TcpTopInvPlus mem laws config key s l h)
    (selected : SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (defDue : ClosingDeferredDue row (effNow s now))
    (_r2 : R2Hit row (effNow s now))
    (_full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (unheldHandoff : TickDeferredDue row (effNow s now) → DeferredHandoffOnRetrans row) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) :=
  fourTuple_deferred_controlOnly_of_invPlus relPlus selected.target
    (hasFourTuple_of_isOpenDataState openRow) defDue unheldHandoff

/-- Exact `PeerFinDeferredControl` discharge from bare `TcpTopRel` plus the
tick's `TimerCloseCond ... .r2Timeout` witness. -/
theorem peerFinDeferredControl_of_timerCloseCond {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (selected : SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (_defDue : ClosingDeferredDue row (effNow s now))
    (_r2 : R2Hit row (effNow s now))
    (_full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (r2Cond : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersCloseRfc.TimerCloseCond tcpEndpointConfig inc.agreed
          (entries inc.log) (effNow s now).val .r2Timeout) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) :=
  fourTuple_deferred_controlOnly_of_timerCloseCond rel selected.target
    (hasFourTuple_of_isOpenDataState openRow) r2Cond

/-! ## Discharge 3: `DataDeferredControl` (`TcpLayerTopDataArriveDueClose.lean:247-263`) -/

/-- Exact `DataDeferredControl` discharge from `TcpTopInvPlus` (using
`DeferredHandoffOnRetrans` only on the unheld `TickDeferredDue` arm). -/
theorem dataDeferredControl_of_invPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) {i : Usize} {row : conn.Conn Bf Rn}
    (relPlus : TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b i row false)
    (openRow : IsOpenDataState row.state)
    (defDue : ClosingDeferredDue row (effNow s now))
    (_r2 : R2Hit row (effNow s now))
    (_full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (unheldHandoff : TickDeferredDue row (effNow s now) → DeferredHandoffOnRetrans row) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) :=
  fourTuple_deferred_controlOnly_of_invPlus relPlus target
    (hasFourTuple_of_isOpenDataState openRow) defDue unheldHandoff

/-- Exact `DataDeferredControl` discharge from bare `TcpTopRel` plus the
tick's `TimerCloseCond ... .r2Timeout` witness. -/
theorem dataDeferredControl_of_timerCloseCond {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row false)
    (openRow : IsOpenDataState row.state)
    (_defDue : ClosingDeferredDue row (effNow s now))
    (_r2 : R2Hit row (effNow s now))
    (_full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (r2Cond : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersCloseRfc.TimerCloseCond tcpEndpointConfig inc.agreed
          (entries inc.log) (effNow s now).val .r2Timeout) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) :=
  fourTuple_deferred_controlOnly_of_timerCloseCond rel target
    (hasFourTuple_of_isOpenDataState openRow) r2Cond

#print axioms fourTuple_deferred_controlOnly_of_rtoPos
#print axioms fourTuple_deferred_controlOnly_of_timerCloseCond
#print axioms fourTuple_deferred_controlOnly_of_invPlus
#print axioms closingDueDeferredControl_of_invPlus
#print axioms closingDueDeferredControl_of_timerCloseCond
#print axioms peerFinDeferredControl_of_invPlus
#print axioms peerFinDeferredControl_of_timerCloseCond
#print axioms dataDeferredControl_of_invPlus
#print axioms dataDeferredControl_of_timerCloseCond

end TcpLayerTopCloseArriveDeferredControl
