import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoHost

open TcpLayerArrive (ok_inj)

/-! # The same-ACK slice from the host's take call (`TcpLayerTopDataGeneralGoHost`)

`take_general_go_row`: `Tcp.take_general` on octets that decode
(`decode_received`, `seg_of`), are not an ignored SYN, and select the
ESTABLISHED row `c` in slot `at_` (`find_for`), where the row is at the call's
clock and no timer of it is due, and where `arrive_open_with` reaches
`arrive_open_general_with` with some SACK blocks and CE mark: the host steps the clock, `tick_row_for_take` leaves the row as it is,
`arrive_row_with` hands it to `arrive_open_with`, which runs
`arrive_open_general_with`; its row `c'` is
written back to slot `at_` and the host owes reports when `c'` does.

`arrive_open_same_ack_pure`, `route_general`, `route_same_ack_pure`: the two
branches of `arrive_open_with` that reach `arrive_open_general_with` on the
slice: SACK blocks or CE (with them), and, without either, a same-ACK
segment without text, which the header-predicted pure ACK (SND.UNA <
SEG.ACK) does not take (with none).

`go_slice_match_fields`: the fields of the processed row's match on that
slice that follow from the run and the old row; the host step itself, with
the reaction the run records, is in `TcpLayerTopDataGeneralGoSameAckReact`
and `TcpLayerTopDataGeneralGoSameAckFields`.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataGeneralGoHostTake`: the host's take call: the tick, the write of the open row, the go row and the route
- `TcpLayerTopDataGeneralGoHostAckView`: ackView, the slice's ACK view with the retransmission state, and AckIdleFrame
- `TcpLayerTopDataGeneralGoHostKeptJoin`: the send state and congestion after joining kept text
- `TcpLayerTopDataGeneralGoHostPersist`: the persist wake, the retransmission deadline armed and the hold source on the slice
- `TcpLayerTopDataGeneralGoHostAckRead`: the send state and history an advancing ACK leaves, and its Karn and Timestamps samples
- `TcpLayerTopDataGeneralGoHostRtt`: the Timestamps clock, the RTT measurement and the RTT observation on the slice
- `TcpLayerTopDataGeneralGoHostRto`: the RTO range and floor, rto_sync, Karn, the unacked RTO and the send fields of an advancing ACK
- `TcpLayerTopDataGeneralGoHostColdMask`: ColdMaskSound on the slice
- `TcpLayerTopDataGeneralGoHostSlot`: the slot's sequence bounds, owed replies and slot_wf on the slice
- `TcpLayerTopDataGeneralGoHostSameAckFields`: the send, agreed and RTO fields and the last send on a same-ACK slice
- `TcpLayerTopDataGeneralGoHostMatch`: the RowMatchesInc fields of the slice
- `TcpLayerTopDataGeneralGoHostUrgent`: take_general on the slice with urgent data
- `TcpLayerTopDataGeneralGoHostSilentDrop`: the silent drop of a RST segment: the row and the step
-/

/-! # TcpLayerTopDataGeneralGoHost: the host's take call: the tick, the write of the open row, the go row and the route -/

variable {M Bf Rn Rw Ow : Type}

/-- `tick_row_for_take` on an ESTABLISHED row at the call's clock with no
timer due: the row is written back as it was, and the host owes reports and
negative advice when the row does. -/
theorem tick_row_for_take_quiet
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (hest : row.state = .Established) (hnow : row.now = now1)
    (hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false)
    (hfar : ((now1 = seq.FAR) && row.incarnation.tw_at_far) = false) :
    ∃ rows2, Tcp.tick_row_for_take mem s at_ now1 =
        ok (false, { s with
          rows := rows2
          reports_owed := s.reports_owed || row.reports.pending
          advice_owed := s.advice_owed || row.retrans.negative_advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows2 =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  obtain ⟨o, back, hrow_r, hmut_r⟩ := laws.rows.1 s.rows at_
  rw [hrow] at hrow_r; obtain rfl := ok_inj hrow_r
  obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows at_ row back hmut_r row
  refine ⟨back (some row), ?_, hcnt, fun j => by
    rw [hread j]; by_cases hj : j = at_ <;> simp [hj, hrow]⟩
  have hng : ¬ (now1 > row.now) := by rw [hnow]; exact Nat.lt_irrefl _
  have nativeState : row.incarnation.state = .Established := hest
  have hrw : ({ row with incarnation.state := conn.State.Established, now := row.now } : conn.Conn Bf Rn) = row := by
    rw [← nativeState]
  unfold Tcp.tick_row_for_take
  rw [hmut_r, bind_ok]
  simp only [nativeState, bind_ok, uncurry_apply_pair, hng, ↓reduceIte,
    TcpLayerTopDataTick.seq_reached_spec, hquiet, hfar, Bool.false_eq_true]
  rw [hrw]
  simp only [nativeState, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hp : row.reports.pending <;> cases ha : row.retrans.negative_advice_owed <;>
    simp only [Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte, bind_ok]

#print axioms tick_row_for_take_quiet

/-- The quiet established take writes back the actual row produced by its native receive. -/
theorem take_general_write_open_row
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (netR : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c' : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max (callTime now) s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
    (hrw : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c s.key decoded sg bytes netR
      decoded.fields.source_port decoded.fields.destination_port ce c.now = ok (.None, c')) :
    ∃ rows', Tcp.take_general mem s netR bytes sy ce now =
        ok (.Row at_, { s with
          clock := c.now
          rows := rows'
          reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
          advice_owed := s.advice_owed || c.retrans.negative_advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows' =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' at_ = ok (some c') ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  have hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c) := by
    obtain ⟨-, -, -, h⟩ := hslot; exact h
  -- the host clock is stepped to the row's
  have hsc : Tcp.step_clock mem s now = ok (c.now, { s with clock := c.now }) := by
    have he : TcpLayerStepClock.effNow s now = c.now :=
      UScalar.eq_of_val_eq (by rw [TcpLayerStepClock.effNow_val, hnow])
    rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, he]
  have hfind1 : Tcp.find_for mem { s with clock := c.now } netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem s { s with clock := c.now } netR _ _ rfl (fun _ => rfl)
      (some at_) hfind
  obtain ⟨rows2, htick, hcnt2, hread2⟩ :=
    tick_row_for_take_quiet mem laws { s with clock := c.now } at_ c c.now hrow hest rfl hquiet hfar
  have hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 at_ = ok (some c) := by
    rw [hread2]; exact hrow
  have hslot2 : SlotSome mem { s with
      clock := c.now
      rows := rows2
      reports_owed := s.reports_owed || c.reports.pending
      advice_owed := s.advice_owed || c.retrans.negative_advice_owed } at_ c := by
    obtain ⟨n, hn, hlt, -⟩ := hslot
    exact ⟨n, by show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows2 = ok n; rw [hcnt2]; exact hn,
      hlt, hrow2⟩
  have hwo := TcpLayerTopDataTick.row_would_owe_reset_open_data_spec mem _ at_ c sg hslot2
    (by rw [hest]; trivial)
  obtain ⟨o3, back2, hrow_r, hmut_r⟩ := laws.rows.1 rows2 at_
  rw [hrow2] at hrow_r; obtain rfl := ok_inj hrow_r
  obtain ⟨hcnt3, hread3⟩ := laws.rows.2.1 rows2 at_ c back2 hmut_r c'
  have nativeState : c.incarnation.state = .Established := hest
  have hcst : ({ c with incarnation.state := conn.State.Established } : conn.Conn Bf Rn) = c := by
    rw [← nativeState]
  have notSynSent : c.incarnation.state ≠ .SynSent := by
    rw [nativeState]
    exact conn.State.noConfusion
  have listenerGate : Tcp.listen_syn_would_owe_reset mem { s with
        clock := c.now
        rows := rows2
        reports_owed := s.reports_owed || c.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed } at_ sg decoded.options.mss =
      ok false := by
    rw [TcpLayerTier1.opening_syn_would_owe_reset_spec mem _ at_ c sg _ hrow2 notSynSent]
    simp only [nativeState, Bool.and_false]
  obtain ⟨tos, htos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c' 0#u64 0#u64 arrive.RST
  refine ⟨back2 (some c'), ?_, hcnt3.trans hcnt2, by rw [hread3]; simp, fun j hj => by
    rw [hread3 j]; simp only [hj, ↓reduceIte]; exact hread2 j⟩
  have hbind_cont {α β : Type} {m : Result α} {f : α → Result β} {P : α → Prop} {b : β}
      (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → f a = ok b) : Std.bind m f = ok b := by
    obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa
  unfold Tcp.take_general
  rw [hsc, bind_ok]
  simp only [uncurry_apply_pair, hdec, hsg, hign, bind_ok, Bool.false_eq_true, ↓reduceIte]
  refine hbind_cont (P := fun x : Option (U32 × U32) × Bool × U32 => x.1 = sg.stamps) ?_ ?_
  · cases hst : sg.stamps with
    | none => exact ⟨_, rfl, rfl⟩
    | some p =>
      rcases p with ⟨v, e⟩
      exact ⟨_, rfl, rfl⟩
  rintro ⟨ost, ts_pres, ts_ecr⟩ host; dsimp only at host; subst host
  have hseg_eta : ({ sg with stamps := sg.stamps } : arrive.Seg) = sg := rfl
  simp only [uncurry_apply_pair, hfind1, bind_ok, htick, Bool.false_eq_true, ↓reduceIte,
    (owedLaw laws).as_ref, hseg_eta]
  split
  all_goals
    simp only [hwo, listenerGate, Bool.false_eq_true, ↓reduceIte, hmut_r, bind_ok,
      uncurry_apply_pair, nativeState, hcst, hrw]
    cases hcs : c'.incarnation.state <;> cases hp : c'.reports.pending <;>
      simp [htos, TcpLayerTopCloseSpec.reset_tsval_spec, hcs, hp, bind_ok, uncurry_apply_pair]

#print axioms take_general_write_open_row

/-- `Tcp.take_general` on octets that decode to `sg`, are not an ignored SYN
and select the ESTABLISHED row `c` in slot `at_`, the row at the call's
clock with no timer due, where `arrive_open_with` takes its general branch
(`hroute`: `arrive_open_general_with` with SACK blocks `sack`, `sack_len`
and CE mark `ce'`; `route_general` or `route_same_ack_pure`) and
`arrive_open_general_with` answers no reply with the row `c'`: the host's
clock is the row's, `c'` is written back to slot `at_`, every other slot is
kept, and the host owes reports when `c` or `c'` does and negative advice
when `c` does. -/
theorem take_general_go_row
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (netR : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c' : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max (callTime now) s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    -- the branch `arrive_open_with` takes (`route_general`, `route_same_ack_pure`)
    (hroute : ∀ ends, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ends ce c.now =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c')) :
    ∃ rows', Tcp.take_general mem s netR bytes sy ce now =
        ok (.Row at_, { s with
          clock := c.now
          rows := rows'
          reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
          advice_owed := s.advice_owed || c.retrans.negative_advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows' =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' at_ = ok (some c') ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  obtain ⟨ends, hends, -, -⟩ := TcpLayerTopDataTake.ends_of_spec netR decoded.fields.source_port
    decoded.fields.destination_port
  have hrt : TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c c.now = ok c := by
    unfold TcpLayerTopDataGeneralRowWith.rowTick
    have hng : ¬ (c.now > c.now) := Nat.lt_irrefl _
    simp only [hquiet, Bool.false_eq_true, ↓reduceIte, hng]
  have hrw : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c s.key decoded sg bytes netR
      decoded.fields.source_port decoded.fields.destination_port ce c.now =
        ok (arrive.Reply.None, c') := by
    rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec _ _ _ _ c c s.key decoded sg bytes
      netR _ _ ce c.now ends hrt (Or.inr (Or.inl hest)) hends,
      hroute ends, hrun]
  exact take_general_write_open_row mem laws s netR bytes sy ce now hdec hsg hign hfind hslot
    hest hnow hquiet hfar hrw

#print axioms take_general_go_row

end TcpLayerTopDataGeneralGoHost
