import DatagramsInterface.Effect.LeadingNone
import RfcFormTcpHeldReadings
import FictionetLayerTcp
import RfcFormTcpReading
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Row.Emit.TextRing
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.SegmentOutRfc
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.PrepareRowOrigin
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Row.Emit.SentColdCore
import TcpLayer.Lemmas.Timers.Row.Emit.SentTotalAndCore
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.Tcp.TxIpFields
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Conn.TxTos
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersEmitRow (PreparedPlanRuns)
open TcpLayerTopFrame
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurst (rowAtClock rowAtClock_same rowAtClock_result_same write_chosen_row_spec
  unsent_chosen_row_spec unsentAfterSent planOccupies)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built prepare_some_spec)
open TcpLayerTopTimersBurstSent (SentCursor sent_cursor sent_retransmit_timer)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  notInRxOrLossReaction_snoc_barrier endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section WriteSentEmitTotal

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem prepared_sent_total_of_slot {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {events : List (CallsEv Msg)} {history : List LayerEv}
    {i len : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s events history)
    (present : SlotSome mem s i row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built len)
    (span : TcpLayerSegmentFin.PlanTextSpan row s.built.plan)
    (flight : RowFlightWf (runsLaw laws) row) :
    ∃ after, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built s.clock = ok after ∧
      SentCorePreserved row after ∧
      SentFlightPost (runsLaw laws) mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst row after s.built.plan := by
  obtain ⟨records, _, rows, _, _⟩ := rel.witness
  have rowWf := rows.slot_wf i row present
  have connected := rowWf.connected ready.live
  have queuedEnd : textStart row + row.send_buffer.len.val < seq.LIMIT.val := by
    obtain ⟨_, bound⟩ := connected.send_room
    unfold sendEnd at bound
    omega
  exact sent_total_and_core _ _ _ _ (runsLaw laws) row s.built len s.clock ready
    (rows.cold_mask_sound i row present) rowWf.sack_board
    (span_of_room connected.send_room) span connected.receive_shift_le connected.edge_lt_limit
    connected.next_le_edge connected.congestion_wf.1 flight queuedEnd connected.iss_min

theorem prepared_sent_post_of_run {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {events es : List (CallsEv Msg)} {history : List LayerEv}
    {i : Usize} {row after : conn.Conn Bf Rn}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s events history)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (nextRel : TcpTopRel mem laws config key cookieKey deviceMtu s' (events ++ es) history)
    (selected : s'.prepared = .Row i) (present : SlotSome mem s' i row)
    (flight : RowFlightWf (runsLaw laws) row)
    (actual : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s' now) row) s'.built
      (effNow s' now) = ok after) :
    SentCorePreserved (rowAtClock (effNow s' now) row) after ∧
    SentFlightPost (runsLaw laws) mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst (rowAtClock (effNow s' now) row) after s'.built.plan := by
  obtain ⟨selectedRow, selectedSlot, ready, _, span, _, effective, clock, _⟩ :=
    prepare_row_origin_spec now hd i rel prep selected nextRel
  have same : selectedRow = row := by
    obtain ⟨_, _, _, selectedRead⟩ := selectedSlot
    obtain ⟨_, _, _, rowRead⟩ := present
    exact Option.some.inj (ok_inj (selectedRead.symm.trans rowRead))
  subst selectedRow
  have unchanged : rowAtClock (effNow s' now) row = row := by
    rw [effective]
    exact rowAtClock_same clock
  rw [unchanged, effective] at actual
  rw [unchanged]
  obtain ⟨result, native, core, post⟩ := prepared_sent_total_of_slot nextRel present ready span flight
  obtain rfl := ok_inj (actual.symm.trans native)
  exact ⟨core, post⟩

/-- Unconditional concrete execution of `Tcp.write_chosen mem s' now out` when
`prepare s now = ok (some hd, s')` selects `s'.prepared = .Row at_`. -/
theorem emit_row_exec_spec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize) (out : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (hout : out.length = hd.len.val) :
    ∃ (s'' : Tcp M Bf Rn Rw Ow) (out' : Slice U8) (row row' : conn.Conn Bf Rn),
      Tcp.write_chosen mem s' now out = ok (s'', out') ∧
      out'.length = hd.len.val ∧
      SlotSome mem s' at_ row ∧
      SlotSome mem s'' at_ row' ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j) ∧
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out') ∧
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row' ∧
      SentCorePreserved row row' ∧
      s''.clock = s'.clock ∧
      s''.key = s'.key ∧
      s''.owed = s'.owed ∧
      s''.owed_start = s'.owed_start ∧
      s''.owed_len = s'.owed_len ∧
      s''.deferred_mask = s'.deferred_mask ∧
      s''.deferred_at = s'.deferred_at ∧
      s''.reports_owed = s'.reports_owed ∧
      s''.advice_owed = s'.advice_owed ∧
      s''.prepared = .Nothing ∧
      s''.cookies = s'.cookies ∧
      s''.device_mtu = s'.device_mtu ∧
      (∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows = ok n →
        s''.turn = 0#usize ∨ s''.turn.val < n.val) := by
  obtain ⟨row, hslot, ready, _, hspan, _, heff_eq, hrow_now, _⟩ :=
    prepare_row_origin_spec now hd at_ rel prep selected rel'
  obtain ⟨_, reads, rows, notBefore, _⟩ := rel'.witness
  have flightRows : RowsFlightWf laws s' := rows.flight_wf
  obtain ⟨out', hwr, hout'_len⟩ := write_total_of_ready
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) row s'.built hd.len out ready (ring_of_text reads rows notBefore hslot hspan) hspan hout
  obtain ⟨row', hsent, hcore, _⟩ :=
    prepared_sent_total_of_slot rel' hslot ready hspan (flightRows at_ row hslot)
  -- Execute `Tcp.write_chosen mem s' now out`.
  have ⟨cnt, hcnt, hat_lt, hrow_at⟩ := hslot
  obtain ⟨o0, back0, hrow0, hmut0⟩ := laws.rows.1 s'.rows at_
  rw [hrow_at] at hrow0; obtain rfl := (ok_inj hrow0).symm
  obtain ⟨hcnt_back, hread_back⟩ := laws.rows.2.1 s'.rows at_ row back0 hmut0 row'
  have hat_add : at_.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hc := cnt.hBounds
    rw [UScalar.max_def]
    have h1 : (1#usize).val = 1 := rfl
    rw [h1]
    omega
  obtain ⟨next_turn, hnext_turn, hnext_val⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) hat_add)
  have hstep_s' : stepped s' now = s' := by
    unfold stepped
    split
    · rename_i hgt
      have hgt_v : s'.clock.val < (TcpLayerStepClock.clockAt now).val := hgt
      have := TcpLayerStepClock.clockAt_val now
      have hev := congrArg UScalar.val heff_eq
      rw [effNow_val] at hev; omega
    · rfl
  let turn' : Usize := if next_turn < cnt then next_turn else 0#usize
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s' with rows := back0 (some row'), reply_last := false, turn := turn', prepared := .Nothing }
  have hemit : Tcp.write_chosen mem s' now out = ok (s'', out') := by
    simp only [TcpEffect.Tcp.write_chosen_eq]
    rw [step_clock_eq, bind_ok]
    simp only [uncurry_apply_pair, hstep_s', selected, heff_eq]
    rw [hmut0, bind_ok]; simp only [uncurry_apply_pair]
    rw [hwr, bind_ok]; simp only [uncurry_apply_pair, ↓reduceIte]
    simp only [rowAtClock_result_same hrow_now, bind_ok, hsent, uncurry_apply_pair]
    rw [hnext_turn, bind_ok, hcnt_back.trans hcnt, bind_ok]
    dsimp only [s'', turn']
    split <;> rfl
  refine ⟨s'', out', row, row', hemit, hout'_len, hslot,
    ⟨cnt, hcnt_back.trans hcnt, hat_lt, by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row')) at_ = _; rw [hread_back at_]; simp⟩,
    hcnt_back,
    fun j hj => by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row')) j = _; rw [hread_back j]; simp [hj],
    hwr, hsent, hcore, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro n hn
  change _ at hn
  have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows = ok cnt := hcnt_back.trans hcnt
  rw [hcnt'] at hn; obtain rfl := ok_inj hn
  dsimp only [s'', turn']
  split
  · exact .inr ‹_›
  · exact .inl rfl

end WriteSentEmitTotal

section WireDecodeAndDown

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- Canonical `SendMore` for a connection row `row`. -/
def rowSendMore {B E : Type} (row : conn.Conn B E) (pair : Lookup.Pair Address) : SendMore :=
  { diffserv := row.settings.tos.val / 4
    ttl := match row.settings.hop_limit with
      | none => tcpEndpointConfig.ttl
      | some v => v.val
    localAddress := pair.localSocket.address
    sourceRoute := none }

variable {M Bf Rn Rw Ow : Type}

/-- Wire decoding and `tcpReading.down` correspondence for a chosen row's segment written by
`output.Conn.write`, from the row facts `prepare` fixed (`row_wire_spec`'s premises). -/
theorem row_wire_spec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize) (row : conn.Conn Bf Rn) (pair : Lookup.Pair Address) (out out' : Slice U8)
    (hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (tos : U8)
    (hsend : send_of_with row.incarnation.ends.network hd.len tos row.settings.hop_limit =
      ok hd.requested)
    (htos_div : tos.val / 4 = row.settings.tos.val / 4)
    (hpair : endsToPair row.ends = pair)
    (hout' : out'.length = hd.len.val)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out')) :
    ∃ (seg : TcpProtoSpec.Segment),
      TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val) ∧
      TcpProtoSpec.decode (rowNet row.ends.network) (tcpOcts out'.val) = .ok seg ∧
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val ∧
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) ∧
      seg.data.length = s'.built.plan.text.val ∧
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 ∧
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 ∧
      tcpReading.down (.unit hd.requested out'.val)
        (.conn pair.localSocket.address pair.remoteSocket.address
          (.segment (tcpOcts out'.val)
            ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
            true (rowSendMore row pair))) := by
  have hwf0 := hRows'.slot_wf at_ row hslot
  have hwf_sb := hwf0.send_ring
  have hft_wf := hwf0.connected
  obtain ⟨_, _, _, _, _, hspan_max, _⟩ := hft_wf ready.live
  have htxt_le : s'.built.plan.text.val ≤ 1073741826 := by
    obtain ⟨_, htot_le, hmax_le, _, _⟩ := build_header_and_len
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan s'.built ready.cold_tx_sound ready.tx_ok ready.built_ok
    by_cases h0 : s'.built.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize s'.built.plan.text).val = s'.built.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan hp).1
        have h2 := (hspan hp).2.1
        have h3 := row.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hmax_u : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  obtain ⟨_, s0, _, _, hencs, h1, h2, h3, hsyn, hfin, hdl, _⟩ :=
    TcpLayerSegmentOut.write_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built out out'
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      ready.tx_ok.1 ready.tx_ok.2 ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ hwr
  rw [Nat.mod_eq_of_lt (by omega : s'.built.plan.text.val < 2 ^ System.Platform.numBits)] at hdl
  set seg := TcpProtoSpec.WireRoundTrip.sent (rowNet row.ends.network) s0
  have hencs' : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val) := hencs
  -- Unpack `send_of_with` (`hsend`) to match `tcpReading.down`.
  simp only [TcpEffect.send_of_with_eq] at hsend
  obtain ⟨⟨src_ip, dst_ip⟩, haddr, hsend⟩ := bind_ok_inv hsend
  obtain ⟨plen, hplen, hsend⟩ := bind_ok_inv hsend
  have hreq_eq := (ok_inj hsend).symm
  have hplen_val : plen.val = hd.len.val := by
    obtain ⟨_, hml_le, _⟩ := build_header_and_len
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan s'.built ready.cold_tx_sound ready.tx_ok ready.built_ok
    have hlen65 : hd.len.val ≤ 65535 := by rw [ready.len_eq]; omega
    unfold fictionet_interface_datagrams.length at hplen
    simp only [lift, bind_ok] at hplen
    have hlt_m : ¬ (hd.len > (UScalar.cast .Usize core.num.U32.MAX)) := by
      intro hgt
      have hgt_v : (UScalar.cast .Usize core.num.U32.MAX).val < hd.len.val := hgt
      rw [UScalar.cast_val_eq] at hgt_v
      have hm32 : core.num.U32.MAX.val = 4294967295 := by simp [core.num.U32.MAX, U32.rMax]
      have hpow_u : 4294967295 < 2 ^ UScalarTy.Usize.numBits := by
        change 4294967295 < 2 ^ System.Platform.numBits; omega
      rw [hm32, Nat.mod_eq_of_lt hpow_u] at hgt_v
      omega
    simp only [hlt_m, ↓reduceIte] at hplen
    obtain rfl := ok_inj hplen
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hsrc_dst : tcpToAddr src_ip = pair.localSocket.address ∧
      tcpToAddr dst_ip = pair.remoteSocket.address := by
    rw [← hpair]
    cases hn : row.incarnation.ends.network with
    | V4 s4 d4 =>
      rw [hn, TcpLayerHost.addresses_of_v4] at haddr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr)
      simp [endsToPair, hn, tcpToAddr, AddressOctets.u32_from_to]
    | V6 s6 d6 =>
      rw [hn, TcpLayerHost.addresses_of_v6] at haddr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr)
      simp [endsToPair, hn, tcpToAddr, AddressOctets.u128_from_to]
  refine ⟨seg, hencs', hencs'.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]; exact h1
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    intro ha; rw [h3] at ha; exact h2 ha
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent]; exact hdl
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    simpa only [TcpProtoSpec.Flags.ofNat] using hsyn
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    simpa only [TcpProtoSpec.Flags.ofNat] using hfin
  · dsimp only [tcpReading]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl⟩
    · rw [hreq_eq]; exact hsrc_dst.1
    · rw [hreq_eq]; exact hsrc_dst.2
    · rw [hreq_eq]; rewrite [PROTOCOL_eq]; rfl
    · rw [hreq_eq]; exact DatagramsEffect.none_len
    · rw [hreq_eq]; rfl
    · rw [hreq_eq]; exact htos_div
    · intro v hv; rw [hreq_eq] at hv; dsimp only at hv; simp only [rowSendMore, hv]
    · rw [hreq_eq]; exact hplen_val.trans hout'.symm


/-- Unconditional wire decoding and `tcpReading.down` correspondence for a prepared row
segment written by `output.Conn.write`. -/
theorem emit_row_wire_spec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize) (row : conn.Conn Bf Rn) (pair : Lookup.Pair Address) (out out' : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (hslot : SlotSome mem s' at_ row)
    (hpair : endsToPair row.ends = pair)
    (hout' : out'.length = hd.len.val)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out')) :
    ∃ (seg : TcpProtoSpec.Segment),
      TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val) ∧
      TcpProtoSpec.decode (rowNet row.ends.network) (tcpOcts out'.val) = .ok seg ∧
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val ∧
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) ∧
      seg.data.length = s'.built.plan.text.val ∧
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 ∧
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 ∧
      tcpReading.down (.unit hd.requested out'.val)
        (.conn pair.localSocket.address pair.remoteSocket.address
          (.segment (tcpOcts out'.val)
            ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
            true (rowSendMore row pair))) := by
  obtain ⟨row0, hslot0, ready, _, hspan, _, _, _, tos, _, hsend, htos_div, _⟩ :=
    prepare_row_origin_spec now hd at_ rel prep selected rel'
  have ⟨_, _, _, hr0⟩ := hslot0
  have ⟨_, _, _, hr⟩ := hslot
  have hrow_eq : row0 = row := Option.some.inj (ok_inj (hr0.symm.trans hr))
  subst row0
  obtain ⟨_, _, hRows', _, _⟩ := rel'.witness
  exact row_wire_spec hd at_ row pair out out' hRows' hslot ready hspan tos hsend htos_div hpair
    hout' hwr
end WireDecodeAndDown

#print axioms emit_row_exec_spec
#print axioms emit_row_wire_spec
end TcpLayerTopTimersRowEmit
