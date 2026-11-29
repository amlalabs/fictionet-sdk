import TcpLayerCalls
import TcpLayerTopDataGeneralGo
import TcpLayerTopDataGeneralGoAckBuf
import TcpLayerTopDataSend
import TcpLayerTopDataGeneralRowWith
import TcpLayerTopDataGeneralDefs
import TcpLayerTopDataGeneralGoTextBounds
import TcpLayerTopDataProcBurstObs
import TcpLayerTopCloseArriveTextSpec
import TcpLayerTopDataArriveRfcCore
import TcpLayerTopHandshakeSynSentDropSpec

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoHost

open TcpLayerArrive (ok_inj)

/-- `tick_row_for_take` on an ESTABLISHED row at the call's clock with no
timer due: the row is written back as it was, and the host owes reports and
negative advice when the row does. -/
theorem tick_row_for_take_quiet {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (hest : row.state = .Established) (hnow : row.now = now1)
    (hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false)
    (hfar : ((now1 = seq.FAR) && row.incarnation.tw_at_far) = false) :
    ∃ rows2, Tcp.tick_row_for_take mem s at_ now1 =
        ok (false, { s with
          rows := rows2
          reports_owed := s.reports_owed || row.reports.pending
          advice_owed := s.advice_owed || row.retrans.negative_advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows2 =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows2 j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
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
theorem take_general_write_open_row {M Bf Rn Rw Ow : Type}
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
    (hnow : c.now.val = max now.val s.clock.val)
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
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows' =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' at_ = ok (some c') ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
  have hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some c) := by
    obtain ⟨-, -, -, h⟩ := hslot; exact h
  -- the host clock is stepped to the row's
  have hsc : Tcp.step_clock mem s now = ok (c.now, { s with clock := c.now }) := by
    rw [TcpLayerTopDataTake.tcp_step_clock_spec]
    by_cases h : now > s.clock
    · have hv : s.clock.val < now.val := h
      have he : now = c.now := UScalar.eq_of_val_eq (by rw [hnow]; omega)
      simp only [h, ↓reduceIte]; rw [he]
    · have hv : ¬ s.clock.val < now.val := h
      have he : s.clock = c.now := UScalar.eq_of_val_eq (by rw [hnow]; omega)
      simp only [h, ↓reduceIte]; rw [← he]
  have hfind1 : Tcp.find_for mem { s with clock := c.now } netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem s { s with clock := c.now } netR _ _ rfl (fun _ => rfl)
      (some at_) hfind
  obtain ⟨rows2, htick, hcnt2, hread2⟩ :=
    tick_row_for_take_quiet mem laws { s with clock := c.now } at_ c c.now hrow hest rfl hquiet hfar
  have hrow2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows2 at_ = ok (some c) := by
    rw [hread2]; exact hrow
  have hslot2 : SlotSome mem { s with
      clock := c.now
      rows := rows2
      reports_owed := s.reports_owed || c.reports.pending
      advice_owed := s.advice_owed || c.retrans.negative_advice_owed } at_ c := by
    obtain ⟨n, hn, hlt, -⟩ := hslot
    exact ⟨n, by show mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows2 = ok n; rw [hcnt2]; exact hn,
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
theorem take_general_go_row {M Bf Rn Rw Ow : Type}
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
    (hnow : c.now.val = max now.val s.clock.val)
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
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows' =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' at_ = ok (some c') ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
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

/-- `arrive_open` on an ESTABLISHED row and a segment without text that
acknowledges exactly SND.UNA: the header-predicted pure ACK needs SND.UNA <
SEG.ACK (arrive.rs, `arrive_open`), so the segment takes
`arrive_open_general` whether or not the header was predicted. -/
theorem arrive_open_same_ack_pure {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8) (hest : c.state = .Established)
    (htext : sg.text.val = 0) (hge : 4294967296 ≤ c.send.una.val)
    (hlim : c.send.una.val < 2 ^ 62) (hak : sg.ack.val = c.send.una.val % 4294967296) :
    arrive.Conn.arrive_open bR bM eR eM c sg bytes =
      arrive.Conn.arrive_open_general bR bM eR eM c sg bytes := by
  obtain ⟨w, hw, -⟩ := TcpLayerArrive.wire_val c.recv.next
  obtain ⟨bp, hbp, -⟩ := TcpLayerTopHandshakeSynRecvSpecs.paws_rejects_fields_spec bR bM eR eM c
    sg.flags sg.stamps
  obtain ⟨a, ha, hav⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.send.una
    sg.ack hlim)
  have haeq : a.val = c.send.una.val := by
    rw [hav]
    exact (TcpLayerAcceptable.at_next _ _ hge (by have := sg.ack.hBounds; scalar_tac)).mpr hak
  have hnlt : ¬ (c.send.una < a) := by
    intro hh; have : c.send.una.val < a.val := hh; omega
  have hnt : ¬ (sg.text > 0#usize) := by
    intro hh; have : (0#usize).val < sg.text.val := hh; simp at this; omega
  have nativeState : c.incarnation.state = .Established := hest
  have he : ({ c with incarnation := { c.incarnation with
      state := conn.State.Established
      idle := c.incarnation.idle
      agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps }
      send := { c.incarnation.send with fin := c.incarnation.send.fin } } } : conn.Conn B E) = c := by
    rw [← nativeState]
  have bind_eq {α β : Type} {m : Result α} {k : α → Result β} {r : Result β} (P : α → Prop)
      (hm : ∃ a, m = ok a ∧ P a) (hk : ∀ a, P a → k a = r) : Std.bind m k = r := by
    obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hk a hpa
  unfold arrive.Conn.arrive_open
  rw [nativeState]
  simp only [bind_ok, uncurry_apply_pair, lift, hw]
  refine bind_eq (fun p : conn.Fin × Bool => p.1 = c.send.fin) ?_ ?_
  · cases c.send.fin <;> exact ⟨_, rfl, rfl⟩
  rintro ⟨f, b1⟩ hf
  dsimp only at hf; subst hf
  refine bind_eq (fun p : conn.Idle × Bool => p.1 = c.incarnation.idle) ?_ ?_
  · cases idle : c.incarnation.idle <;> exact ⟨_, rfl, rfl⟩
  rintro ⟨i8, b2⟩ hi
  dsimp only at hi; subst hi
  refine bind_eq (fun p : conn.Stamps × Bool => p.1 = c.agreed.stamps) ?_ ?_
  · cases c.agreed.stamps <;> exact ⟨_, rfl, rfl⟩
  rintro ⟨s1, b4⟩ hs
  dsimp only at hs; subst hs
  simp only [uncurry_apply_pair, he, hbp, bind_ok]
  split
  · rw [ha, bind_ok]
    simp only [hnlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · rfl

#print axioms arrive_open_same_ack_pure

/-- `arrive_open_with`'s general branch (arrive.rs, `arrive_open_with`): on a
row not in TIME-WAIT, SACK blocks with <ACK> on a SACK row, or CE on an ECN
row, run `arrive_open_general_with` with the decoded SACK blocks and the CE
mark. -/
theorem route_general {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (bytes : Slice U8) (ce : Bool) (now : U64) (hstw : c.state ≠ .TimeWait)
    (inactive : c.state ≠ .SynReceived ∨ c.incarnation.send_cold.crossing ≠ .Awaited)
    (hsel : (((match c.agreed.sack with | .On => true | .Off => false) &&
            decide (decoded.options.sack_len > 0#u8) &&
            ((sg.flags &&& arrive.ACK) != 0#u8)) ||
          (ce && (match c.agreed.ecn with | .On => true | .Off => false))) = true) :
    ∀ ends, arrive.Conn.arrive_open_with bR bM eR eM c decoded sg bytes ends ce now =
      arrive.Conn.arrive_open_general_with bR bM eR eM c sg bytes decoded.options.sack
        decoded.options.sack_len ce := fun ends => by
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec bR bM eR eM c decoded sg bytes ends
    ce now hstw inactive]
  exact ite_eq_left_of_eq_true _ _ (eq_true hsel)

#print axioms route_general

/-- `arrive_open_with` on an ESTABLISHED row, neither SACK blocks with <ACK>
on a SACK row nor CE on an ECN row, a segment without text acknowledging
exactly SND.UNA: `arrive_open` falls through to `arrive_open_general`
(`arrive_open_same_ack_pure`), which is `arrive_open_general_with` with no
SACK blocks and no CE mark (arrive.rs, `arrive_open_general`). -/
theorem route_same_ack_pure {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (bytes : Slice U8) (ce : Bool) (now : U64) (hest : c.state = .Established)
    (hsel : (((match c.agreed.sack with | .On => true | .Off => false) &&
            decide (decoded.options.sack_len > 0#u8) &&
            ((sg.flags &&& arrive.ACK) != 0#u8)) ||
          (ce && (match c.agreed.ecn with | .On => true | .Off => false))) = false)
    (htext : sg.text.val = 0) (hge : 4294967296 ≤ c.send.una.val)
    (hlim : c.send.una.val < 2 ^ 62) (hak : sg.ack.val = c.send.una.val % 4294967296) :
    ∀ ends, arrive.Conn.arrive_open_with bR bM eR eM c decoded sg bytes ends ce now =
      arrive.Conn.arrive_open_general_with bR bM eR eM c sg bytes
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false := fun ends => by
  have hstw : c.state ≠ .TimeWait := by rw [hest]; intro h; cases h
  have hif {α : Type} {p : Prop} [Decidable p] (a b : α) (h : ¬ p) : (if p then a else b) = b := by
    simp [h]
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec bR bM eR eM c decoded sg bytes ends
    ce now hstw (.inl (by
      change c.state ≠ .SynReceived
      rw [hest]
      exact conn.State.noConfusion))]
  refine (hif _ _ ?_).trans ?_
  · exact fun hh => Bool.false_ne_true (hsel.symm.trans hh)
  · rw [arrive_open_same_ack_pure bR bM eR eM c sg bytes hest htext hge hlim hak]
    rfl

#print axioms route_same_ack_pure

section C2Keep

open TcpLayerTopDataGeneralGo
open TcpLayerArrive (bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass zeroWindowAllow)
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)

/-- The fields of a row that the `Go` tail after the ACK check never writes. -/
def ackView {B E : Type} (x : conn.Conn B E) :=
  ((x.sacked, x.send_buffer), x.send, x.ack_delay_ms, (x.challenge, x.settings.challenge_limit), x.congestion, x.cc, x.ends, x.tx_base_sum,
    x.tx_max_len, x.rtt_config, x.timers.persist, x.timers.time_wait, x.incarnation.tw_at_far, x.state, x.ecn.timer_hold)

/-- The established pre-FIN receive tail keeps the ACK view, RTT state,
clock, retransmission deadline, Karn marker and timestamp agreement. -/
theorem go_slice_ack_view_with_retransmit {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    ackView c' = ackView c2 ∧ c'.rtt = c2.rtt ∧ c'.now = c2.now ∧
      c'.timers.retransmit = c2.timers.retransmit ∧ c2.state = c.state ∧
      c'.karn = c2.karn ∧ c'.agreed.stamps = c2.agreed.stamps := by
  let view := fun x : conn.Conn B E =>
    (ackView x, x.rtt, x.now, x.timers.retransmit, x.state, x.karn, x.agreed.stamps)
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hkf1 hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, h5now, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  obtain ⟨-, -, hncl⟩ := htail hA
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  have h2recv : c2.recv = c.recv := (hin hrange).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, h3retransmit, _, h3timeWait, h3persist⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have v3 : view c3 = view c2 := by
    dsimp only [view, ackView]
    rw [h3retransmit, h3timeWait, h3persist, hc3eq]
  -- `note_timestamp`.
  have v4 : view c4 = view c3 := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> rfl
  -- The ECN steps.
  have v5 : view c5 = view c4 := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      dsimp only [view, ackView]
      unfold tailEcn
      split <;> rfl
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
      dsimp only [view, ackView]
      unfold tailEcn
      split <;> rfl
  -- The text stage.
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  obtain ⟨heq, -, -, -, -, -, -, retransmit, timeWait, persist, -⟩ :=
    TcpLayerTopDataGeneralGo.go_text_stage lwB lwE hm hest h5recv (by rw [h5st]; exact hest) stageRing stageRuns stageFin
      (TcpLayerTopDataGeneralGo.go_stage_mask lwB lwE env hgo hc3 (hc4a hA)
        (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b)
      hwf hruns hroom hle hedge hrfin hsyn0 hfin0 hbytes hgeometry hc6
  have h6st : c6.state = c.state := by rw [heq]; exact h5st
  have v6 : view c6 = view c5 := by
    have base : ackView c6 = ackView c5 := by
      unfold ackView
      rw [heq]
      dsimp only
      rw [persist, timeWait]
    have rtt : c6.rtt = c5.rtt := by rw [heq]
    have now : c6.now = c5.now := by rw [heq]
    have state : c6.state = c5.state := by rw [heq]
    have karn : c6.karn = c5.karn := by rw [heq]
    have stamps : c6.agreed.stamps = c5.agreed.stamps := by rw [heq]
    dsimp only [view]
    rw [base, rtt, now, retransmit, state, karn, stamps]
  obtain ⟨u, -, rfl⟩ := hncl (by rw [h6st]; first | (intro hh; cases hh) | (rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh))
  have v7 : view { c6 with owes := c6.owes || tailOwes c6 u } = view c6 := rfl
  have retained : view { c6 with owes := c6.owes || tailOwes c6 u } = view c2 := by
    rw [v7, v6, v5, v4, v3]
  obtain ⟨base, rest⟩ := Prod.mk.inj retained
  obtain ⟨rtt, rest⟩ := Prod.mk.inj rest
  obtain ⟨now, rest⟩ := Prod.mk.inj rest
  obtain ⟨retransmit, rest⟩ := Prod.mk.inj rest
  obtain ⟨state, rest⟩ := Prod.mk.inj rest
  obtain ⟨karn, stamps⟩ := Prod.mk.inj rest
  exact ⟨base, rtt, now, retransmit, state.symm.trans h6st, karn, stamps⟩


#print axioms go_slice_ack_view_with_retransmit

/-- The receive tail of an accepted ESTABLISHED segment whose in-order text
reaches the backing run of a retained FIN (`TcpLayerArrive.KeptFin`, RFC 9293
section 3.10.7.4, eighth check: the FIN is taken once the text before it has
arrived): the row ends in CLOSE-WAIT and keeps the send side and the
congestion state the ACK check left (`heard`, the Timestamps and ECN steps,
the text stage through
`TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin`, the final
`owes`). -/
theorem go_kept_join_send_cong {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {position textPosition : U64}
    (env : OpenEnv lwB lwE c a p rs)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (kept : TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (reaches : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
      held.1 ≤ c.recv.next.val + min
        (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
          (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    c'.send = c2.send ∧ c'.congestion = c2.congestion ∧ c'.state = .CloseWait := by
  let view := fun x : conn.Conn B E => (x.send, x.congestion)
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env (Or.inl hest) hgo (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, -⟩ := hkeep
  obtain ⟨-, -, hncl⟩ := htail hA
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  have h2recv : c2.recv = c.recv := (hin hrange).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have v3 : view c3 = view c2 := by
    dsimp only [view]
    rw [hc3eq]
  -- `note_timestamp`.
  have v4 : view c4 = view c3 := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> rfl
  -- The ECN steps.
  have v5 : view c5 = view c4 := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      rfl
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      exact (congrArg view (hc5b hoff)).trans rfl
  -- The text stage.
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  obtain ⟨closed, -, -, -, -, -, -, -, -, -, sent, congested, -⟩ :=
    TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin lwB lwE h5recv (h5st.trans hest) stageRing
      stageRuns stageFin
      (TcpLayerTopDataGeneralGo.go_stage_mask lwB lwE env hgo hc3 (hc4a hA)
        (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b)
      hwf hruns hedge hrfin kept lifted textLifted inOrder newText hfin0 hbytes reaches hc6
  have v6 : view c6 = view c5 := by
    dsimp only [view]
    rw [sent, congested]
  obtain ⟨u, -, rfl⟩ := hncl (by rw [closed]; intro hh; cases hh)
  have v7 : view { c6 with owes := c6.owes || tailOwes c6 u } = view c6 := rfl
  have retained : view { c6 with owes := c6.owes || tailOwes c6 u } = view c2 := by
    rw [v7, v6, v5, v4, v3]
  obtain ⟨send', cong'⟩ := Prod.mk.inj retained
  exact ⟨send', cong', closed⟩

#print axioms go_kept_join_send_cong

/-- Idle settings, clocks and the wake candidate from the accepted ACK. -/
structure AckIdleFrame {B E : Type} (c row : conn.Conn B E) : Prop where
  idle : row.idle = c.idle
  keep_alive_ms : row.keep_alive_ms = c.keep_alive_ms
  user_timeout_ms : row.user_timeout_ms = c.user_timeout_ms
  last_heard : row.last_heard = c.last_heard
  keep_alive_from : row.keep_alive_from = c.keep_alive_from
  keep_alive_owed : row.keep_alive_owed = c.keep_alive_owed
  wake : (row.timers.wake.val = min row.timers.retransmit.val
    (min row.timers.ack.val (min row.timers.time_wait.val
      (min row.timers.persist.val row.timers.idle.val)))) ∨ row.timers = c.timers

/-- Persist and TIME-WAIT deadlines read from the actual accepted ACK and its receive frame. -/
theorem go_ack_persist_wake {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (state : c'.state = c.state)
    (view : ackView c' = ackView c2) (rowNow : c'.now = c2.now)
    (stamps : c'.agreed.stamps = c2.agreed.stamps)
    (clock : U64) (prior : PersistWake clock c) :
    (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
    PersistWake clock c' ∧
    c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
    c'.state = c.state ∧ c'.now = c.now ∧ c'.rtt_config = c.rtt_config ∧
    AckIdleFrame c c2 ∧ c2.send_cold.urgent = c.send_cold.urgent ∧
    c2.has_rx_ack_window = true ∧ c2.last_rx_ack_window = sg.window := by
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨_, send, _, _, _, _, _, _, _, config, persistTail, timeWaitTail, farTail, _, _⟩ := view
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, lift, outside, inside, _, persist, _, timeWait, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra wrong
    have impossible := (outside (by omega)).1
    cases impossible
  obtain ⟨-, -, -, -, configAck, -, -, -, -, -, una, -, next, -, -, now, -, agreed, -, -, -, idle,
    -, -, -, -, -, -, -, -, -, keepAlive, timeout, heard, keepClock, -, -, -, -, -, -, -, -, -, -, -, -, -, urgent, -,
    -, -, -, -, -, hasAckWindow, lastAckWindow, afterFin⟩ := inside range
  have notClosing : c.state ≠ .Closing := by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h
  have notLast : c.state ≠ .LastAck := by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h
  obtain ⟨timeWaitAck, farAck, wake⟩ := timeWait notClosing notLast
  have keepOwed : c2.keep_alive_owed = c.keep_alive_owed := by
    obtain ⟨noFin, fin⟩ := afterFin
    by_cases finAcked : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) = true
    · exact ((fin finAcked).2.2.2 (hkf1.not_finWait1 lift finAcked) notClosing notLast).2.2.2.2.2.2
    · exact (noFin (Bool.eq_false_iff.mpr finAcked)).2.2.2.2.2.2
  refine ⟨by rw [persistTail]; exact persist, ?_, timeWaitTail.trans timeWaitAck,
    farTail.trans farAck, state, rowNow.trans now, config.trans configAck,
    ⟨idle, keepAlive, timeout, heard, keepClock, keepOwed, wake⟩, urgent, hasAckWindow, lastAckWindow⟩
  intro finite
  have kept : c2.timers.persist = c.timers.persist :=
    persist.resolve_right (fun far => finite (persistTail.trans far))
  have oldFinite : c.timers.persist ≠ seq.FAR := fun far => finite (persistTail.trans (kept.trans far))
  rcases prior oldFinite with seated | retry
  · left
    rw [send]
    apply UScalar.eq_of_val_eq
    rw [next, una]
    by_cases advances : c.send.una.val < ack.val
    · have follows : c.send.next < ack := by change c.send.next.val < ack.val; rw [seated]; exact advances
      simp only [advances, follows, ↓reduceIte]
    · simp only [advances, ↓reduceIte]
      exact congrArg (·.val) seated
  · right
    refine ⟨stamps.trans ((congrArg (·.stamps) agreed).trans retry.1), ?_⟩
    rw [persistTail, kept]
    exact retry.2


#print axioms go_ack_persist_wake

/-- The actual ACK and receive tail keep or clear persist. A retained
persist wake keeps its existing cursor or timestamp retry justification. -/
theorem go_slice_persist_wake {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (clock : U64) (prior : PersistWake clock c) :
    (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
    PersistWake clock c' ∧
    c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
    c'.state = c.state ∧ c'.now = c.now ∧ c'.rtt_config = c.rtt_config := by
  obtain ⟨view, _, rowNow, _, afterState, _, stamps⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  have state : c'.state = c.state := (congrArg (fun fields =>
    fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1) view).trans afterState
  obtain ⟨persist, cursor, timeWait, farFlag, established, now, config, _⟩ :=
    go_ack_persist_wake lwB lwE env hgo hest hkf1 state view rowNow stamps clock prior
  exact ⟨persist, cursor, timeWait, farFlag, established, now, config⟩

#print axioms go_slice_persist_wake

/-- An advancing ACK that leaves sent sequence space outstanding retains a
finite retransmission timer or the exact clock-saturation alternative through
the actual established receive tail. -/
theorem go_slice_advancing_retransmit_armed {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (outstanding : ack.val < c.send.max.val) :
    TcpLayerTopCloseArriveAckSpec.AckRtoArmed c c' := by
  obtain ⟨view, rtt, now, retransmit, established, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin hverd hbytes
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have unaLimit := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨actual, step, result, selected, actualLift, _, _, armed, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una unaLimit) env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong
      env.rtt_valid env.rtt_bounded flight
  rw [lifted] at actualLift
  have sameAck := TcpLayerArrive.ok_inj actualLift
  subst actual
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst step result
  have actual := armed advancing outstanding
    (by rw [established, hest]; intro h; cases h) (by rw [established, hest]; intro h; cases h)
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, sameHold⟩ := view
  unfold TcpLayerTopCloseArriveAckSpec.AckRtoArmed
  rw [rtt, now, retransmit, sameHold]
  exact actual

#print axioms go_slice_advancing_retransmit_armed

/-- `go_slice_advancing_retransmit_armed` for any receive tail geometry (a kept
FIN with text before its run included). -/
theorem go_slice_advancing_retransmit_armed_geometry {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (outstanding : ack.val < c.send.max.val) :
    TcpLayerTopCloseArriveAckSpec.AckRtoArmed c c' := by
  obtain ⟨view, rtt, now, retransmit, established, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hgeometry hfin hverd hbytes
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have unaLimit := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨actual, step, result, selected, actualLift, _, _, armed, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una unaLimit) env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong
      env.rtt_valid env.rtt_bounded flight
  rw [lifted] at actualLift
  have sameAck := TcpLayerArrive.ok_inj actualLift
  subst actual
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst step result
  have actual := armed advancing outstanding
    (by rw [established, hest]; intro h; cases h) (by rw [established, hest]; intro h; cases h)
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, sameHold⟩ := view
  unfold TcpLayerTopCloseArriveAckSpec.AckRtoArmed
  rw [rtt, now, retransmit, sameHold]
  exact actual

#print axioms go_slice_advancing_retransmit_armed_geometry

/-- Any `.Go` ACK through `arrive_open_general_with` records where a saturated
held retransmission deadline was allocated. -/
theorem go_slice_hold_source {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    TcpLayerTopCloseArriveAckSpec.AckHoldSource c c' := by
  obtain ⟨view, rtt, now, retransmit, established, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have unaLimit := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨ack, step, result, selected, lifted, outRange, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una unaLimit) env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong
      env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst step result
  have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra h
    cases (outRange (by omega)).1
  obtain ⟨step', result', selected', hold⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_hold_source
      iR iM eR eM lwB lwE c sg sack sack_len ack lifted hir env.state env.cold env.send_buf env.sacked
      env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una unaLimit) env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong
      env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected'
  obtain ⟨sameStep', sameRow'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected')
  subst step' result'
  have actual := hold
    (by rw [established]; rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
    (by rw [established]; rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, sameHold⟩ := view
  unfold TcpLayerTopCloseArriveAckSpec.AckHoldSource
  rw [rtt, now, retransmit, sameHold]
  exact actual

#print axioms go_slice_hold_source

theorem go_slice_ack_view {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    ackView c' = ackView c2 := by
  exact (go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
    hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hgeometry hfin hverd hbytes).1

#print axioms go_slice_ack_view

open TcpLayerTopDataGeneralGoAckBuf in
theorem advancing_ack_send_readback {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c after row : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (established : c.state = .Established)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (advancing : c.send.una.val < ack.val)
    (frame : ackView row = ackView after) :
    ack.val ≤ c.send.max.val ∧ after.now = c.now ∧
    row.send.iss = c.send.iss ∧ row.send.una.val = ack.val ∧
    row.send.max = c.send.max ∧ row.send.fin = c.send.fin ∧
    row.send_buffer.len.val = c.send_buffer.len.val - (min ack.val (finAt c) - textStart c) ∧
    (∀ k, k < row.send_buffer.len.val →
      ringByteAt lwB row.send_buffer k =
        ringByteAt lwB c.send_buffer ((min ack.val (finAt c) - textStart c) + k)) ∧
    after.agreed = c.agreed ∧ after.state = .Established ∧
    (c.send.iss.val < c.send.una.val →
      TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn c after ack ∧
        TcpLayerTopCloseArriveAckSpec.AckRttObservation iR iM eR eM
          c seg.stamps ack after.rtt env.rtt_valid) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have unaLimit := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨actual, step, result, selected, actualLift, outside, inside, _, _, _, _, window, _, _, karn, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c seg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una unaLimit) env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong
      env.rtt_valid env.rtt_bounded flight
  rw [lifted] at actualLift
  have sameAck := TcpLayerArrive.ok_inj actualLift
  subst actual
  rw [run] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst step result
  have inRange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra wrong
    have dropped : arrive.Step.Go = .Drop := (outside (by omega)).1
    cases dropped
  obtain ⟨-, -, -, -, -, -, -, -, -, iss, una, maxSeq, _, _, _, afterNow, _, afterAgreed, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterFin⟩ :=
    inside inRange
  have phase : after.send.fin = c.send.fin ∧ after.state = .Established := by
    obtain ⟨ordinary, acknowledged⟩ := afterFin
    have notFinWait : c.state ≠ .FinWait1 := by rw [established]; intro h; cases h
    have notClosing : c.state ≠ .Closing := by rw [established]; intro h; cases h
    have notLast : c.state ≠ .LastAck := by rw [established]; intro h; cases h
    by_cases finAcked : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) = true
    · have result := (acknowledged finAcked).2.2.2 notFinWait notClosing notLast
      exact ⟨result.2.2.2.2.2.1, result.2.1.trans established⟩
    · have result := ordinary (Bool.eq_false_iff.mpr finAcked)
      exact ⟨result.2.2.2.2.2.1, result.2.1.trans established⟩
  have send : row.send = after.send := congrArg (fun fields => fields.2.1) frame
  have buffer : after.send_buffer.len.val =
      c.send_buffer.len.val - (min ack.val (finAt c) - textStart c) ∧
      ∀ k, k < after.send_buffer.len.val →
        ringByteAt lwB after.send_buffer k =
          ringByteAt lwB c.send_buffer ((min ack.val (finAt c) - textStart c) + k) := by
    have actualBuffer := (window inRange).2.2.1 advancing
    cases h : c.send.fin <;> simpa only [finAt, textStart, h] using actualBuffer
  have sendBuffer : row.send_buffer = after.send_buffer := congrArg (fun fields => fields.1.2) frame
  rw [send, sendBuffer]
  exact ⟨inRange.2, afterNow, iss, by rw [una]; simp only [advancing, ↓reduceIte],
    maxSeq, phase.1, buffer.1, buffer.2, afterAgreed, phase.2, fun syn => karn established syn advancing rfl⟩

open TcpLayerTopDataProcBurst in
/-- A native RTT update and the endpoint history that accounts for its duration. -/
def NativeReceiveRttSample {B E : Type} (c after : conn.Conn B E) (inc : Inc Msg) (x : Rx)
    (sample : fictionet_core.rtt.TcpSample) (valid : (RttProofs.config c.rtt_config).Valid) : Prop :=
  RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
    ⟨RttProofs.config c.rtt_config, valid⟩ (RttProofs.tcp c.rtt) (RttProofs.sample sample) ∧
  (RttProofs.sample sample).Eligible ∧ after.karn.active = false ∧
  ReceiveRttWitness inc.agreed (entries inc.log) x
    (sample.acknowledged_at.val - sample.sent_at.val)

open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog in
private theorem advancing_ack_history_readback {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival} {x : Rx} (m : RecvMore)
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (established : c.state = .Established) (synAcked : c.send.iss.val < c.send.una.val)
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (decode : SegRel seg arv.segment) (noSyn : arv.segment.header.flags.syn = false)
    (isAck : arv.segment.header.flags.ack = true)
    (arrival : x.arrival = arv) (process : x.d.action = .process)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack) (advancing : c.send.una.val < ack.val) :
    ack.val ≤ c.send.max.val ∧
    (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val ∧
    acksNew inc.agreed inc.proto x = true ∧
    TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn c after ack ∧
    AckRttObservation iR iM eR eM c seg.stamps ack after.rtt env.rtt_valid := by
  obtain ⟨inRange, _, iss, una, maxSeq, _, _, _, _, state, observations⟩ :=
    advancing_ack_send_readback (row := after) lwB lwE env established run lifted advancing rfl
  have afterFour : HasFourTuple after.state := by rw [state]; trivial
  have sent := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (m := m) lwB lwE env
    matched (Or.inl established) synAcked shift decode noSyn isAck arrival process run rfl afterFour
    (by rw [iss, maxSeq]; have := env.una_le_max; omega)
  have postUna : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have value := sent.2.1
    rw [una, proto_procInc,
      show (procInc inc [Entry.received x m]).agreed = inc.agreed from rfl] at value
    simpa only [proj, List.filterMap_nil, List.append_nil] using value
  have flight := env.flight_le
  have ackNew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, postUna, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt advancing) (by omega),
      Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> omega
  exact ⟨inRange, postUna, ackNew, observations synAcked⟩

open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog TcpLayerTopDataProcBurst in
/-- A native Karn sample uses the elapsed time of its original send in the
actual endpoint history. -/
theorem advancing_ack_karn_sample_history {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival} {x : Rx} (m : RecvMore)
    {seg : arrive.Seg} {ack : U64} {tv : U32} {sample : fictionet_core.rtt.TcpSample}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (established : c.state = .Established) (synAcked : c.send.iss.val < c.send.una.val)
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (decode : SegRel seg arv.segment) (noSyn : arv.segment.header.flags.syn = false)
    (isAck : arv.segment.header.flags.ack = true)
    (arrival : x.arrival = arv) (process : x.d.action = .process) (clock : x.t = c.now.val)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack) (advancing : c.send.una.val < ack.val)
    (stamps : c.agreed.stamps = .Off)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (selected : ackRttSample c seg.stamps ack tv = some sample) :
    NativeReceiveRttSample c after inc x sample env.rtt_valid := by
  obtain ⟨inRange, postUna, _, marker, observation⟩ :=
    advancing_ack_history_readback lwB lwE m env matched established synAcked shift
      decode noSyn isAck arrival process run lifted advancing
  have update := observation tv tsval
  rw [selected] at update
  have four : HasFourTuple c.state := by rw [established]; trivial
  by_cases picked : c.karn.active = true ∧ c.karn.seq.val ≤ ack.val ∧
      c.karn.sent_at.val ≤ c.now.val
  · simp only [ackRttSample, stamps, picked, true_and, ↓reduceIte, Option.some.injEq] at selected
    subst sample
    have flight : c.send.max.val - c.send.una.val < 2147483648 :=
      Nat.lt_of_le_of_lt env.flight_le (by decide)
    have cleared : after.karn.active = false := by
      apply Bool.eq_false_iff.mpr
      intro stillActive
      have beyond := (marker.2.2 stillActive).2.1
      exact (Nat.not_lt_of_ge picked.2.1) beyond
    obtain ⟨acks, i, sent, more, index, entry, stream, covered, elapsed, once⟩ :=
      karn_sample_history matched four picked.1 env.iss_le_una flight
        picked.2.1 inRange postUna clock
    exact ⟨update, ⟨picked.2.2, Or.inl rfl⟩, cleared,
      acks, Or.inl ⟨i, sent, more, index, entry, stream, covered, elapsed, once⟩⟩
  · simp [ackRttSample, stamps, picked] at selected

#print axioms advancing_ack_karn_sample_history

open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataProcBurst in
/-- An advancing timestamp sample is the decision's own sample (RFC 7323
section 4.1: the timestamp clock less the echoed TSecr), with its age below
2^31. -/
theorem advancing_ack_timestamp_sample_history {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival} {x : Rx} (m : RecvMore)
    {seg : arrive.Seg} {ack : U64} {tv : U32} {sample : fictionet_core.rtt.TcpSample}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (established : c.state = .Established) (synAcked : c.send.iss.val < c.send.una.val)
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (decode : SegRel seg arv.segment) (noSyn : arv.segment.header.flags.syn = false)
    (isAck : arv.segment.header.flags.ack = true)
    (arrival : x.arrival = arv) (process : x.d.action = .process)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack) (advancing : c.send.una.val < ack.val)
    {value echo : U32}
    (enabled : c.agreed.stamps = .On) (stamps : seg.stamps = some (value, echo))
    (negotiated : tsOkNow inc.agreed inc.proto = true)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (ticks : x.d.rttSampleTicks = some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val))
    (selected : ackRttSample c seg.stamps ack tv = some sample) :
    NativeReceiveRttSample c after inc x sample env.rtt_valid := by
  obtain ⟨_, _, ackNew, marker, observation⟩ :=
    advancing_ack_history_readback lwB lwE m env matched established synAcked shift
      decode noSyn isAck arrival process run lifted advancing
  have update := observation tv tsval
  rw [selected] at update
  have cleared : after.karn.active = false := by
    apply Bool.eq_false_iff.mpr
    intro active
    have off := (marker.2.2 active).2.2
    rw [enabled] at off
    cases off
  by_cases accepted : (core.num.U32.wrapping_sub tv echo).val < 2147483648
  · simp only [ackRttSample, enabled, stamps, accepted, ↓reduceIte, Option.some.injEq] at selected
    subst sample
    have hval : (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val).toNat =
        (core.num.U32.wrapping_sub tv echo).val := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le accepted (by decide))]
    refine ⟨update, ⟨Nat.zero_le _, Or.inl rfl⟩, cleared, ackNew, Or.inr
      ⟨negotiated, _, ticks, by rw [hval]; exact accepted, ?_⟩⟩
    change (core.num.U32.wrapping_sub tv echo).val - 0 = _
    rw [Nat.sub_zero, hval]
  · have rejected : ackRttSample c seg.stamps ack tv = none := by
      simp only [ackRttSample, enabled, stamps, accepted, ↓reduceIte]
    rw [rejected] at selected
    cases selected

#print axioms advancing_ack_timestamp_sample_history

/-- The native row clock agrees with the timestamp clock configured for its pair. -/
theorem tx_tsval_config_clock {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (src dst : UInt16)
    {c : conn.Conn B E} {tv : U32}
    (offset : c.send_cold.ts_offset.val = tcpTsOffset key net src dst % 4294967296)
    (read : conn.Conn.tx_tsval iR iM eR eM c = ok tv) :
    UInt32.ofNat tv.val = (tcpLocalConfigOf rb key).tsValue net src dst c.now.val := by
  obtain ⟨native, nativeRun, nativeClock⟩ :=
    TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  rw [read] at nativeRun
  obtain rfl := Result.ok_injective nativeRun
  rw [nativeClock, offset]
  apply UInt32.toNat_inj.mp
  simp only [LocalConfig.tsValue, tcpLocalConfigOf, Nat.zero_add, id_eq, UInt32.toNat_add,
    UInt32.toNat_ofNat', Nat.mod_mod]
  omega

open TcpLayerTopCloseArriveAckSpec in
/-- Record the native modular timestamp measurement in the processed receive
decision using the actual decoded option and connection clock. -/
theorem rttm_ok_open_native_timestamp {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {c : conn.Conn B E} {a : Agreed} {p : List Event}
    {sg : arrive.Seg} {arv : Arrival} {bytes : Bytes} {ce : Bool} {queued : List UInt32}
    {tv value echo : U32}
    (decode : SegRel sg arv.segment) (stamps : sg.stamps = some (value, echo))
    (enabled : c.agreed.stamps = .On) (negotiated : tsOkNow a p = true)
    (noSyn : arv.segment.header.flags.syn = false) (noRst : arv.segment.header.flags.rst = false)
    (isAck : arv.segment.header.flags.ack = true)
    (offset : c.send_cold.ts_offset.val =
      tcpTsOffset key net arv.segment.header.dstPort arv.segment.header.srcPort % 4294967296)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (advancing : acksNew a p (openRx c c.now.val bytes arv .process ce queued
      (some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val))) = true) :
    RttmOk net (tcpLocalConfigOf rb key) a p
      (openRx c c.now.val bytes arv .process ce queued
        (some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val))) := by
  let ticks := UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val
  let rx := openRx c c.now.val bytes arv .process ce queued (some ticks)
  have optionHead : arv.segment.tsValues.head? =
      some (UInt32.ofNat value.val, UInt32.ofNat echo.val) := by
    simpa only [stamps, Option.map_some] using decode.stamps.symm
  have inStamps := List.mem_of_head? optionHead
  have chosen : rx.d.tsVal = some (UInt32.ofNat value.val) := by
    change rxTsVal c arv.segment = _
    unfold rxTsVal rxTsOn
    simp only [enabled, Bool.true_eq, ↓reduceIte, List.head?_map, optionHead, Option.map_some]
  have clock := tx_tsval_config_clock rb key net
    arv.segment.header.dstPort arv.segment.header.srcPort offset tsval
  have measured : ticks =
      UInt32.ofNat tv.val - UInt32.ofNat echo.val := by
    apply UInt32.toNat_inj.mp
    have period : UScalar.size UScalarTy.U32 = 4294967296 := by
      rw [UScalar.size_def, UScalarTy.U32_numBits_eq]
      rfl
    have tvBound : tv.val < 4294967296 := tv.hBounds
    have echoBound : echo.val < 4294967296 := echo.hBounds
    have ticksBound : (core.num.U32.wrapping_sub tv echo).val < 4294967296 :=
      (core.num.U32.wrapping_sub tv echo).hBounds
    dsimp only [ticks]
    rw [UInt32.toNat_ofNat_of_lt' ticksBound, UInt32.toNat_sub,
      UInt32.toNat_ofNat_of_lt' tvBound, UInt32.toNat_ofNat_of_lt' echoBound,
      core.num.U32.wrapping_sub_val_eq, period]
    omega
  refine TcpLayerTopDataProcRecvOk.rttmOk_open net (tcpLocalConfigOf rb key) a p rx noSyn ?_
  intro result observed
  change some ticks = some result at observed
  obtain rfl := Option.some.inj observed
  exact ⟨rfl, isAck, noRst, negotiated, advancing, _, inStamps, chosen, measured.trans (by rw [clock]; rfl)⟩

#print axioms rttm_ok_open_native_timestamp

open TcpLayerTopDataGeneralGoLog TcpLayerTopDataProcBurst TcpLayerTopDataProcBurstObs
  TcpLayerTopDataProcNoPend TcpLayerTopFrame in
/-- Record the selected native sample after the receive and transfer the Karn
and timeout fields to the resulting endpoint history. -/
theorem record_received_rtt_sample {B E : Type} {Secret : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {l l' : List (CallsEv Msg)} {nm : Nat} {c after row : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {sample : fictionet_core.rtt.TcpSample}
    (matched : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (establishedBefore : established inc.agreed inc.proto = true)
    (establishedAfter : established inc.agreed (inc.proto ++ [.received x]) = true)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.received x m]) inc.start.isReopened)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (process : x.d.action = .process)
    (order : ∀ e ∈ entries inc.log, e.time ≤ x.t)
    (valid : (RttProofs.config c.rtt_config).Valid)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (native : NativeReceiveRttSample c after inc x sample valid)
    (sameRtt : row.rtt = after.rtt) (sameKarn : row.karn = after.karn) :
    let es := [Entry.received x m, Entry.rtt x.t (sample.acknowledged_at.val - sample.sent_at.val)]
    let inc' := procInc inc es
    EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc.start.isReopened ∧
    Fld.karn_sync.holds lwB lwE l' nm row inc' ∧
    Fld.rto_sync.holds lwB lwE l' nm row inc' ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  obtain ⟨update, eligible, cleared, witness⟩ := native
  have rowUpdate : RttProofs.tcp row.rtt = RttSpec.FiniteTcp.observe
      ⟨RttProofs.config c.rtt_config, valid⟩ (RttProofs.tcp c.rtt) (RttProofs.sample sample) := by
    rw [sameRtt]
    exact update
  have rowCleared : row.karn.active = false := by rw [sameKarn]; exact cleared
  let r := sample.acknowledged_at.val - sample.sent_at.val
  let received := entries inc.log ++ [Entry.received x m]
  have establishedReceived : established inc.agreed (proj received) = true := by
    rw [show proj received = inc.proto ++ [.received x] from
      TcpLayerTopDataRfcRx.proj_snoc_received (entries inc.log) x m]
    exact establishedAfter
  have keep : rtoAfter tcpEndpointConfig.rto inc.agreed received =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) :=
    rtoAfter_snoc_unchanged_est _ _ _ _ establishedBefore trivial
  have horizon : (rtoAfter tcpEndpointConfig.rto inc.agreed (received ++ [.rtt x.t r])).rto
      ≤ (RttSpec.clockLimit : Rat) := by
    rw [rtoAfter_snoc_rtt_est _ _ _ _ _ establishedReceived]
    dsimp only
    change min (60000 : Rat) _ ≤ _
    exact le_trans (min_le_left _ _) (by decide)
  obtain ⟨estimate, short, conservative⟩ := rtoAfter_snoc_rtt_observe _
    inc.agreed received x.t r ⟨RttProofs.config c.rtt_config, valid⟩
    (RttProofs.tcp c.rtt) (RttProofs.tcp row.rtt) (RttProofs.sample sample)
    establishedReceived rfl rfl (by dsimp; rw [config]; rfl)
    (by dsimp; rw [config]; rfl) (by dsimp; rw [config]; rfl)
    (by rw [keep]; exact contained) (by rw [keep]; exact (matched.rto_sync four).2)
    eligible rfl rowUpdate horizon
  let logged := procInc inc [Entry.received x m, Entry.rtt x.t r]
  have logEq : entries logged.log = received ++ [.rtt x.t r] := by
    dsimp only [logged, received]
    rw [procInc_entries, List.append_assoc, List.singleton_append]
  have agreement : logged.agreed = inc.agreed := rfl
  change EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig logged.agreed
      (entries logged.log) inc.start.isReopened ∧
    Fld.karn_sync.holds lwB lwE l' nm row logged ∧
    Fld.rto_sync.holds lwB lwE l' nm row logged ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto logged.agreed (entries logged.log)).estimate
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [logEq, agreement]
    exact proc_rx_rtt_trace_ok trace pending process order witness
  · exact karn_cleared_by_rtt_reaction lwB lwE rowCleared
      (fun e h => by simp at h; subst e; exact Or.inl ⟨x.t, r, rfl⟩) (j := 0) rfl
  · dsimp only [Fld.holds]
    intro _
    rw [logEq, agreement]
    exact ⟨conservative, short⟩
  · rw [logEq, agreement]
    exact estimate

#print axioms record_received_rtt_sample

open TcpLayerTopCloseArriveAckSpec in
/-- The advancing ACK's actual sample through a receive tail that keeps its estimator. -/
theorem go_ack_rtt_observation {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 row : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    {sg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hest : c.state = .Established)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (synAcked : c.send.iss.val < c.send.una.val)
    (frame : ackView row = ackView c2) (sameRtt : row.rtt = c2.rtt) :
    AckRttObservation iR iM eR eM c sg.stamps ack row.rtt env.rtt_valid := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observations⟩ :=
    advancing_ack_send_readback lwB lwE env hest hgo lifted advancing frame
  rw [sameRtt]
  exact (observations synAcked).2

#print axioms go_ack_rtt_observation

open TcpLayerTopCloseArriveAckSpec in
/-- Read the selected RTT observation at the actual receive writeback. -/
theorem go_slice_advancing_rtt_observation {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val)
    (synAcked : c.send.iss.val < c.send.una.val) :
    AckRttObservation iR iM eR eM c sg.stamps ack c'.rtt env.rtt_valid := by
  obtain ⟨frame, sameRtt, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin hverd hbytes
  exact go_ack_rtt_observation lwB lwE env hest hgo lifted advancing synAcked frame sameRtt

#print axioms go_slice_advancing_rtt_observation

private theorem observed_rto_range (before after : fictionet_core.rtt.Tcp)
    (cfg : fictionet_core.rtt.TcpConfig) (valid : (RttProofs.config cfg).Valid)
    (sample : RttSpec.Tcp.Sample)
    (config : cfg =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (floor : 1000 ≤ before.rto.val) (cap : before.rto.val ≤ 60000)
    (run : RttProofs.tcp after = RttSpec.FiniteTcp.observe
      ⟨RttProofs.config cfg, valid⟩ (RttProofs.tcp before) sample) :
    1000 ≤ after.rto.val ∧ after.rto.val ≤ 60000 := by
  have timeout := congrArg (fun state : RttSpec.FiniteTcp.State => state.rto) run
  by_cases eligible : sample.Eligible
  · simp only [RttSpec.FiniteTcp.observe, eligible, ↓reduceIte, RttSpec.FiniteTcp.measure,
      RttSpec.Precision.timeout, config, RttProofs.config] at timeout
    change after.rto.val = min (2^64) (min 60000 (max 1000 _)) at timeout
    omega
  · simp only [RttSpec.FiniteTcp.observe, eligible, ↓reduceIte] at timeout
    change after.rto.val = before.rto.val at timeout
    omega

open TcpLayerTopCloseArriveAckSpec in
/-- The selected native ACK sample stays within the configured retransmit range. -/
theorem rto_range_of_ack_observation {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c row : conn.Conn B E} {sg : arrive.Seg} {ack : U64}
    {valid : (RttProofs.config c.rtt_config).Valid}
    (observation : AckRttObservation iR iM eR eM c sg.stamps ack row.rtt valid)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (floor : 1000 ≤ c.rtt.rto.val) (cap : c.rtt.rto.val ≤ 60000) :
    1000 ≤ row.rtt.rto.val ∧ row.rtt.rto.val ≤ 60000 := by
  obtain ⟨tv, native, _⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  have sample := observation tv native
  cases chosen : ackRttSample c sg.stamps ack tv with
  | none =>
    simp only [chosen] at sample
    rw [sample]
    exact ⟨floor, cap⟩
  | some observed =>
    simp only [chosen] at sample
    exact observed_rto_range c.rtt row.rtt c.rtt_config valid (RttProofs.sample observed)
      config floor cap sample

open TcpLayerTopCloseArriveAckSpec in
/-- The selected native ACK observation retains the actual configured RTO
floor and cap through the receive tail, including advancing ACKs. -/
theorem go_slice_rto_range {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (synAcked : c.send.iss.val < c.send.una.val)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (floor : 1000 ≤ c.rtt.rto.val) (cap : c.rtt.rto.val ≤ 60000) :
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 := by
  obtain ⟨_, sameRtt, _⟩ := go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
    hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  rw [sameRtt]
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, lift, outside, inside, _, _, _, _, _, _, _, observations, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra wrong
    have impossible := (outside (by omega)).1
    cases impossible
  by_cases advancing : c.send.una.val < ack.val
  · have established : c.state = .Established := by
      by_contra h
      exact hkf1.not_advancing lift h advancing
    have observation := (observations established synAcked advancing rfl).2
    exact rto_range_of_ack_observation (sg := sg) observation config floor cap
  · rw [(TcpLayerTopDataGeneralGoTakesText.takesText_ack_same lwB lwE env hest hgo hkf1 lift range
      advancing).1.1]
    exact ⟨floor, cap⟩

#print axioms go_slice_rto_range

/-- A full ECE ACK that keeps the ECN hold supplies the actual receive
row's timeout floor using its post-sample timeout, without retaining an old
estimator equality. -/
theorem go_slice_full_ece_rto_floor {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (synAcked : c.send.iss.val < c.send.una.val)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (floor : 1000 ≤ c.rtt.rto.val) (cap : c.rtt.rto.val ≤ 60000)
    (lifted : seq.lift_seq c.send.una sg.ack = ok c.send.max)
    (outstanding : c.send.una.val < c.send.max.val)
    (ece : ((match c.agreed.ecn with | .Off => false | .On => true) &&
      ((sg.flags &&& arrive.ECE) != 0#u8)) = true)
    (held : c'.ecn.timer_hold = true) :
    ∃ t, t ≤ c'.now.val ∧
      min (t + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val := by
  obtain ⟨view, sameRtt, sameNow, sameTimer, _, _, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, sameHold⟩ := view
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have native := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_full_ece_deadline
    iR iM eR eM lwB lwE c sg sack sack_len c.send.max
    (by have := env.una_le_max; omega) env.cold env.send_buf env.sacked env.iss_lo
    (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
    env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
    (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
    env.cong env.rtt_valid env.rtt_bounded flight c2 hest synAcked outstanding rfl lifted hgo ece
    (sameHold.symm.trans held)
  have rtoSame : TcpLayerTopCloseSpec.connRtoU64 c' = TcpLayerTopCloseSpec.connRtoU64 c2 := by
    unfold TcpLayerTopCloseSpec.connRtoU64
    rw [sameRtt]
  have bound : (core.num.U64.saturating_add c'.now (TcpLayerTopCloseSpec.connRtoU64 c')).val ≤ c'.timers.retransmit.val := by
    rw [sameNow, rtoSame, sameTimer]
    exact native
  have range := go_slice_rto_range lwB lwE env hm hwf hruns hroom hle hedge
    hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin hverd hbytes synAcked config floor cap
  have far : 60000 ≤ seq.FAR.val := by
    unfold seq.FAR
    decide
  have clamp : min c'.rtt.rto.val seq.FAR.val = c'.rtt.rto.val := Nat.min_eq_left (by omega)
  rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far, TcpLayerTopDataGeneralGo.connRtoU64_val_far, clamp] at bound
  refine ⟨c'.now.val, le_rfl, ?_⟩
  simpa only [Nat.max_eq_right range.1] using bound

#print axioms go_slice_full_ece_rto_floor

open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoLog
  TcpLayerTopDataGeneralGoAckObs TcpLayerTopFrame in
/-- When the native ACK selects no sample, the receive and its reaction keep
both the timeout relation and the estimator containment. -/
theorem advancing_ack_rto_sync_without_sample {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c row : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {stamps : Option (U32 × U32)} {ack : U64} {tv : U32}
    {valid : (RttProofs.config c.rtt_config).Valid}
    (matched : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (beforeEstablished : established inc.agreed inc.proto = true)
    (afterEstablished : established inc.agreed (inc.proto ++ [.received x]) = true)
    (reaction : ∀ e ∈ es, ReactEntry e) (noSamples : ∀ e ∈ es, e.isRtt = false)
    (observation : AckRttObservation iR iM eR eM c stamps ack row.rtt valid)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (selected : ackRttSample c stamps ack tv = none)
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate) :
    let logged := procInc inc (.received x m :: es)
    Fld.holds lwB lwE l' nm' row logged .rto_sync ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto logged.agreed (entries logged.log)).estimate := by
  have native := observation tv tsval
  rw [selected] at native
  exact rto_sync_receive_react_no_sample matched four beforeEstablished afterEstablished
    reaction noSamples native contained

#print axioms advancing_ack_rto_sync_without_sample

open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs TcpLayerTopFrame in
/-- The selected advancing ACK and the receive writeback preserve the
matched Karn history when the marker stays active or was already inactive. -/
theorem go_slice_advancing_karn_received {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val)
    (synAcked : c.send.iss.val < c.send.una.val)
    {x : Rx} {m : RecvMore} {l' : List (CallsEv Msg)} {es : List (Entry Msg)}
    (inactive : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = false)
    (reaction : ∀ e ∈ es, ReactEntry e) :
    Fld.karn_sync.holds lwB lwE l' nm c' (procInc inc (.received x m :: es)) := by
  obtain ⟨frame, _, _, _, _, marker, stamps⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin hverd hbytes
  obtain ⟨_, _, _, una, maxSeq, _, _, _, agreed, _, karn⟩ :=
    advancing_ack_send_readback lwB lwE env hest hgo lifted advancing frame
  have four : HasFourTuple c.state := by rw [hest]; trivial
  exact advancing_ack_karn_received lwB lwE hm four (karn synAcked).1 marker una
    (Nat.le_of_lt advancing) maxSeq (by rw [stamps, agreed]) inactive reaction

#print axioms go_slice_advancing_karn_received

open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs in
/-- The actual processed receive history determines whether an advancing ACK
leaves a retransmission obligation, including the full acknowledgment case. -/
theorem go_slice_advancing_unacked_rto_armed {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val)
    (synAcked : c.send.iss.val < c.send.una.val)
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (reaction : ∀ e ∈ es, ReactEntry e)
    (arrival : x.arrival = arv) (process : x.d.action = .process) :
    ∀ y, earliestOutstanding (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto = some y →
      c'.now = c.now ∧ c'.send.una.val < c'.send.max.val ∧
        TcpLayerTopCloseArriveAckSpec.AckRtoArmed c c' := by
  obtain ⟨frame, _, finalNow, _, established, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin hverd hbytes
  obtain ⟨inRange, afterNow, iss, una, maxSeq, _, _, _, _⟩ :=
    advancing_ack_send_readback lwB lwE env hest hgo lifted advancing frame
  have send : c'.send = c2.send := congrArg (fun fields => fields.2.1) frame
  have four : HasFourTuple c2.state := by rw [established, hest]; trivial
  have iss2 : c2.send.iss = c.send.iss := by rw [← send]; exact iss
  have max2 : c2.send.max = c.send.max := by rw [← send]; exact maxSeq
  have una2 : c2.send.una.val = ack.val := by rw [← send]; exact una
  have observed := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (m := m) lwB lwE
    env hm (Or.inl hest) synAcked shift hseg hsyn hack arrival process hgo rfl four
    (by rw [iss2, max2]; omega)
  have history :
      sndState (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto =
      sndState (procInc inc [Entry.received x m]).agreed
        (procInc inc [Entry.received x m]).proto := by
    change sndState inc.agreed _ = sndState inc.agreed _
    rw [proto_procInc, proto_procInc, sndState_cwnd _ _ _ (cwndOnly_proj reaction)]
    simp only [proj, List.filterMap_nil, List.append_nil]
  intro y outstanding
  have unequal : UInt32.ofNat ack.val ≠ UInt32.ofNat c.send.max.val := by
    intro equal
    simp only [earliestOutstanding, history] at outstanding
    rw [observed.2.1, observed.2.2.1, una2, max2, equal] at outstanding
    simp at outstanding
  have remaining : ack.val < c.send.max.val := by
    by_contra absent
    have equal : ack.val = c.send.max.val := by omega
    exact unequal (congrArg UInt32.ofNat equal)
  have clock : c'.now = c.now := finalNow.trans afterNow
  have armed := go_slice_advancing_retransmit_armed lwB lwE env hm hwf hruns hroom hle hedge
    hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes lifted advancing remaining
  refine ⟨clock, ?_, armed⟩
  rw [una, maxSeq]
  exact remaining

#print axioms go_slice_advancing_unacked_rto_armed

open TcpLayerTopDataGeneralGoAckBuf TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog TcpLayerTopFrame in
/-- An advancing ACK and the subsequent send-side frame supply the final row's
written count and send-buffer bytes for the receive reaction. -/
theorem advancing_ack_send_fields {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c after row : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState} {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (established : c.state = .Established)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (advancing : c.send.una.val < ack.val)
    (frame : ackView row = ackView after)
    (reaction : ∀ e ∈ es, ReactEntry e)
    (sendBound : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (finPosition : ∀ at' : U64, c.send.fin = .Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0)) :
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.holds lwB lwE l' nm' row inc' .written_eq ∧
      Fld.holds lwB lwE l' nm' row inc' .send_buf_bytes := by
  obtain ⟨inFlight, _, iss, una, maxSeq, fin, length, bytes, _⟩ :=
    advancing_ack_send_readback lwB lwE env established run lifted advancing frame
  have length' : row.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val - min (min ack.val (finAt c) - textStart c) c.send_buffer.len.val
      else c.send_buffer.len.val := by
    rw [length]
    simp only [advancing, ↓reduceIte]
    omega
  have bytes' (k : Nat) (hk : k < row.send_buffer.len.val) :
      ringByteAt lwB row.send_buffer k =
        ringByteAt lwB c.send_buffer (k + if c.send.una.val < ack.val then
          min (min ack.val (finAt c) - textStart c) c.send_buffer.len.val else 0) := by
    rw [bytes k hk]
    simp only [advancing, ↓reduceIte]
    congr 1
    omega
  have four : HasFourTuple c.state := by rw [established]; trivial
  have syn : c.send.iss.val < c.send.max.val := by have := env.iss_le_una; omega
  have maxFar : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by unfold seq.LIMIT seq.FAR; decide)
  have una' : row.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val := by
    simp only [advancing, ↓reduceIte]
    exact una
  dsimp only [Fld.holds]
  exact ⟨written_eq_go matched four reaction syn env.iss_le_una env.una_le_max maxFar
      sendBound finPosition inFlight iss maxSeq una' length',
    send_buf_bytes_go matched four reaction syn env.iss_le_una env.una_le_max maxFar
      sendBound finPosition inFlight iss fin una' length' bytes'⟩

#print axioms advancing_ack_send_fields

open TcpLayerTopDataGeneralGoLog TcpLayerTopFrame in
/-- The actual ACK, the matched endpoint history and the send-side frame
establish the outstanding send history of the processed row. -/
theorem advancing_ack_sent_before {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c after row : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState} {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {arv : Arrival} {x : Rx} {m : RecvMore}
    (trace : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (established : c.state = .Established) (synAcked : c.send.iss.val < c.send.una.val)
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (decode : SegRel seg arv.segment)
    (noSyn : arv.segment.header.flags.syn = false)
    (isAck : arv.segment.header.flags.ack = true)
    (arrival : x.arrival = arv) (process : x.d.action = .process)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (advancing : c.send.una.val < ack.val)
    (frame : ackView row = ackView after)
    (finPosition : ∀ at' : U64, c.send.fin = .Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0)) :
    Fld.holds lwB lwE l' nm' row (procInc inc [Entry.received x m]) .sent_before := by
  have four : HasFourTuple c.state := by rw [established]; trivial
  obtain ⟨inFlight, _, iss, una, maxSeq, _, length, _⟩ :=
    advancing_ack_send_readback lwB lwE env established run lifted advancing frame
  have synSent : c.send.iss.val < c.send.max.val := by omega
  have send : row.send = after.send := congrArg (fun fields => fields.2.1) frame
  have oldIss := (matched.snd_sync four synSent).1
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log)
      trace.1 trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 with
    ⟨missing, _, _⟩ | ⟨oldSyn, U, _, stream, _⟩
  · change (sndState inc.agreed inc.proto).iss = none at missing
    rw [missing] at oldIss
    cases oldIss
  · dsimp only [Fld.holds]
    intro rowFour
    have sent := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (m := m) lwB lwE env
      matched (Or.inl established) synAcked shift decode noSyn isAck arrival process run send rowFour
      (by rw [iss, maxSeq]; exact synSent)
    have observed : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
      have next := sent.2.1
      rw [una] at next
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc,
        show (procInc inc [Entry.received x m]).agreed = inc.agreed from rfl] at next
      simpa only [proj, List.filterMap_nil, List.append_nil] using next
    exact TcpLayerTopDataGeneralGoAckBuf.sent_before_advancing_go matched four stream
      env.snd_una observed synAcked advancing inFlight env.flight_le
      (Nat.le_trans (Nat.le_of_lt env.max_lim) (by unfold seq.LIMIT seq.FAR; decide))
      finPosition iss una maxSeq length rowFour

#print axioms advancing_ack_sent_before

/-- Clearing `ece_owed` never raises `coldTx`. -/
theorem coldTx_clear_ece {B E : Type} (x : conn.Conn B E)
    (h : coldTx { x with incarnation.ecn := { x.ecn with ece_owed := false } } = true) : coldTx x = true := by
  unfold coldTx at h ⊢
  cases hx : x.ecn.ece_owed
  · simpa [hx] using h
  · simp [hx]

#print axioms coldTx_clear_ece

/-- On the slice `go_slice_keep` reads, the processed row's cold mask is
sound: `arrive_ack_with` leaves it sound, `heard`, `note_timestamp` and the
ECN steps either refresh it (`refresh_cold_mask_sound`) or change no field
it summarises but clear `ece_owed`, `arrive_text`'s own walk
(`arrive_text_established_timer_mask_frame`) keeps it sound, and the last `owes` is not
summarised. -/
theorem go_slice_cold_mask_sound {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (_hrfin : c.recv.fin = false)
    (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    ColdMaskSound c' := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hkf1 hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, _⟩ := hkeep
  obtain ⟨-, hcl, hncl⟩ := htail hA
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  have h2recv : c2.recv = c.recv := (hin hrange).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcms2 : ColdMaskSound c2 := (hin hrange).1
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have hcms3 : ColdMaskSound c3 := by rw [hc3eq]; exact hcms2
  -- `note_timestamp`.
  have hcms4 : ColdMaskSound c4 := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]; exact hcms3
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact hcms3
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split
        · exact hcms3
        · exact hcms3
  -- The ECN steps.
  have hcms5 : ColdMaskSound c5 := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · exact TcpLayerTopDataUser.refresh_cold_mask_sound iR iM eR eM _ c5 (hc5a hA hce.1 hce.2)
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
      obtain ⟨htx, hrx⟩ := hcms4
      unfold tailEcn
      split
      · exact ⟨fun h => htx (coldTx_clear_ece c4 h), fun h => hrx h⟩
      · exact ⟨htx, hrx⟩
  -- The text stage.
  obtain ⟨_, _, hcms6, _⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_established_timer_mask_frame iR iM eR eM
      lwB lwE (by rw [h5st]; exact hest) hcms5 (by rw [stageRing]; exact hwf)
      (by rw [stageRing, stageRuns, h5recv]; exact hruns)
      (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge) hbytes hc6
  by_cases h6cl : c6.state = .Closed
  · rw [hcl h6cl]; exact hcms6
  · obtain ⟨u, -, rfl⟩ := hncl h6cl
    exact hcms6

#print axioms go_slice_cold_mask_sound

end C2Keep

private theorem ack_slot_sequence_bounds {iss una next maximum ack : Nat}
    (issUna : iss ≤ una) (unaNext : una ≤ next) (nextMax : next ≤ maximum)
    (ackMax : ack ≤ maximum) (flightLimit : maximum - una ≤ 1073741826) :
    let newUna := if una < ack then ack else una
    let newNext := if una < ack then (if next < ack then ack else next) else next
    iss ≤ newUna ∧ newUna ≤ newNext ∧ newNext ≤ maximum ∧ maximum - newUna ≤ 1073741826 := by
  dsimp only
  by_cases advances : una < ack
  · simp only [advances, ↓reduceIte]
    split <;> omega
  · simp only [advances, ↓reduceIte]
    exact ⟨issUna, unaNext, nextMax, flightLimit⟩

open TcpLayerTopDataGeneralGo in
/-- The send-side clauses of `RowsInv.slot_wf` for the processed row of the
established receive: the `Go` tail after the ACK check leaves the SACK table, the
send side, the ACK delay, the challenge count, the congestion state, the
ends and the checksum and MTU state as `arrive_ack_with` left them
(`go_slice_ack_view`), and `arrive_ack_with_sync_total_persist_spec` bounds
those from the old row's: the SACK runs lie in [SND.UNA, SND.MAX] on a table
of the same length, the congestion state stays well formed, MAX.SND.WND grows
at most to the segment's scaled window, and SND.WND is that window, the old
one, or the old one less what was acknowledged. -/
private theorem ack_fin_geometry (iss una ack fin len : Nat)
    (old : (una ≤ fin → fin = max una (iss + 1) + len) ∧ (fin < una → len = 0)) :
    let nextUna := if una < ack then ack else una
    let nextLen := if una < ack then len - (min ack fin - max una (iss + 1)) else len
    (nextUna ≤ fin → fin = max nextUna (iss + 1) + nextLen) ∧
      (fin < nextUna → nextLen = 0) := by
  dsimp only
  by_cases advancing : una < ack
  · simp only [advancing, ↓reduceIte]
    by_cases beforeFin : una ≤ fin
    · have position := old.1 beforeFin
      constructor <;> intro boundary <;> omega
    · have empty := old.2 (by omega)
      constructor <;> intro boundary <;> omega
  · simpa only [advancing, ↓reduceIte] using old

/-- The slot invariants fixed by the ACK stage and preserved by the receive tail. -/
abbrev SlotSenderGeometry {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config) (c' : conn.Conn Bf Rn) : Prop :=
    config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
      TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
      c'.ack_delay_ms.val ≤ 200 ∧
      c'.challenge.count.val ≤ c'.settings.challenge_limit.val ∧
      c'.send.window.val ≤ 1073741824 ∧
      c'.send.max_window.val ≤ 1073725440 ∧
      TxChecksumAndMtuOk c' ∧
      CongestionWf c'.congestion c'.cc.cubic ∧
      RingWf (bufLaw laws) c'.send_buffer ∧
      config.send_bytes.val ≤ ((bufLaw laws).view c'.send_buffer.storage).length ∧
      seq.CYCLE.val ≤ c'.send.iss.val ∧ c'.send.iss.val ≤ c'.send.una.val ∧
      c'.send.una.val ≤ c'.send.next.val ∧ c'.send.next.val ≤ c'.send.max.val ∧
      c'.send.max.val < seq.LIMIT.val ∧ c'.send.max.val - c'.send.una.val ≤ 1073741826 ∧
      (RttProofs.config c'.rtt_config).Valid ∧ (RttProofs.tcp c'.rtt).Bounded ∧
      (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
        (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
        (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0)) ∧
      c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
        (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0)

/-- Read the send-side slot invariants from the selected ACK and its unchanged sender view. -/
theorem go_ack_slot_rest {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hv : ackView c' = ackView c2) (rowRtt : c'.rtt = c2.rtt) :
    SlotSenderGeometry laws config c' ∧ c'.send.iss = c.send.iss ∧ c'.send.fin = c.send.fin := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨issFloor, issUna, unaNext, nextMax, maxLimit, flightLimit, w_wn, w_mw, w_ss, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    w_txm, -, oldFin, -, -, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  simp only [ackView, Prod.mk.injEq] at hv
  obtain ⟨⟨e_sk, e_buffer⟩, e_send, e_ad, ⟨e_ch, e_limit⟩, e_cg, e_cc, e_ends, e_tbs, e_tml,
    rowRttConfig, _, _, _, _, _⟩ := hv
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, -, -, -, hwin2, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws)
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, cg2, bounded, rttConfig, ring, sendCapacity, sk2, skl2, iss, una, maxSeq, nextSeq, mw2, -, -, f_ends, -, f_tbs, f_tml, -, -,
    -, -, -, ad2, -, -, -, -, -, -, -, -, -, -, -, -, -, ch2, -⟩ := hin2 hrange
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, afterFin⟩ := hin2 hrange
  have finKept : c2.send.fin = c.send.fin := by
    obtain ⟨ordinary, acknowledged⟩ := afterFin
    have notClosing : c.state ≠ .Closing := by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h
    have notLast : c.state ≠ .LastAck := by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h
    by_cases finAcked : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) = true
    · exact ((acknowledged finAcked).2.2.2 (hkf1.not_finWait1 hlift finAcked) notClosing
        notLast).2.2.2.2.2.1
    · exact (ordinary (Bool.eq_false_iff.mpr finAcked)).2.2.2.2.2.1
  have finGeometry : ∀ at' : U64, c2.send.fin = conn.Fin.Sent at' →
      (c2.send.una.val ≤ at'.val → at'.val = textStart c2 + c2.send_buffer.len.val) ∧
      (at'.val < c2.send.una.val → c2.send_buffer.len.val = 0) := by
    intro at' sent
    have oldSent := finKept.symm.trans sent
    have old := oldFin at' oldSent
    simp only [textStart] at old
    by_cases advancing : c.send.una.val < ack.val
    · have removed := (hwin2 hrange).2.2.1 advancing
      simp only [oldSent] at removed
      rw [una, removed.1]
      unfold textStart
      rw [iss, una]
      simpa only [advancing, ↓reduceIte] using
        ack_fin_geometry c.send.iss.val c.send.una.val ack.val at'.val c.send_buffer.len.val old
    · have buffer := (hwin2 hrange).2.2.2 advancing
      rw [una, buffer]
      unfold textStart
      rw [iss, una]
      simpa only [advancing, ↓reduceIte] using old
  have hsegw : sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 1073725440 := by
    have hw_lt : sg.window.val < 65536 := by
      have hb := sg.window.hBounds; simp [UScalarTy.numBits] at hb; omega
    have hp : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) w_ss
    calc sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
          Nat.mul_le_mul (by omega) hp
      _ = 1073725440 := by decide
  have r_wn : c'.send.window.val ≤ 1073741824 := by
    rw [e_send]
    obtain ⟨hw1, hw2, -, -⟩ := hwin2 hrange
    by_cases hua : c.send.una.val ≤ ack.val
    · obtain ⟨pos, -, ht, hf⟩ := hw1 hua
      by_cases hs : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
      · rw [(ht (Or.inl hs)).1]; omega
      by_cases hb : (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
          (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
           TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true
      · rw [(ht (Or.inr hb)).1]; omega
      · rw [(hf hs (Bool.eq_false_iff.mpr hb)).1]
        split <;> omega
    · rw [(hw2 (by omega)).1]; exact w_wn
  have r_mw : c'.send.max_window.val ≤ 1073725440 := by
    rw [e_send, mw2]; exact Nat.max_le.mpr ⟨w_mw, hsegw⟩
  have r_sk : config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length := by
    rw [e_sk, skl2]; exact hwf.2.2.2.2.2.1
  have r_sb : TcpLayerSackInv.SackBoardInv (runsLaw laws) c' := by
    show TcpLayerSackInv.RunsInv (runsLaw laws) c'.sacked c'.send.una.val c'.send.max.val
    rw [e_sk, e_send]; exact sk2
  have r_ad : c'.ack_delay_ms.val ≤ 200 := by rw [e_ad, ad2]; exact hwf.2.2.2.2.2.2.2.2.1
  have r_ch : c'.challenge.count.val ≤ c'.settings.challenge_limit.val := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, settings, -⟩ := hin2 hrange
    rw [e_ch, e_limit, ch2, settings]
    exact hwf.2.2.2.2.2.2.2.2.2.1
  have r_tx : TxChecksumAndMtuOk c' := by
    unfold TxChecksumAndMtuOk at w_txm ⊢
    rw [e_ends, e_tbs, e_tml, f_ends, f_tbs, f_tml]; exact w_txm
  have r_cg : CongestionWf c'.congestion c'.cc.cubic := by rw [e_cg, e_cc]; exact cg2
  have coordinates : c2.send.iss.val ≤ c2.send.una.val ∧ c2.send.una.val ≤ c2.send.next.val ∧
      c2.send.next.val ≤ c2.send.max.val ∧ c2.send.max.val - c2.send.una.val ≤ 1073741826 := by
    rw [iss, una, nextSeq, maxSeq]
    have compare : c.send.next < ack ↔ c.send.next.val < ack.val := Iff.rfl
    simpa only [apply_ite, compare] using
      ack_slot_sequence_bounds issUna unaNext nextMax hrange.2 flightLimit
  have sendSpace : c2.send.max.val ≤ textStart c2 + c2.send_buffer.len.val +
      (match c2.send.fin with | .Sent at' => if c2.send.una.val ≤ at'.val then 1 else 0 | _ => 0) := by
    have original := hRows.send_max_le_buf at_ c hslot hft
    have farAck : ack.val ≤ seq.FAR.val := by
      have farLimit : seq.LIMIT.val ≤ seq.FAR.val := by unfold seq.LIMIT seq.FAR; decide
      omega
    cases sent : c.send.fin with
    | None | Queued =>
      simp only [sent] at original
      simp only [finKept, sent]
      by_cases advancing : c.send.una.val < ack.val
      · have removed := (hwin2 hrange).2.2.1 advancing
        simp only [sent, Nat.min_eq_left farAck] at removed
        unfold textStart at original ⊢
        rw [iss, una, maxSeq, removed.1]
        simp only [advancing, ↓reduceIte]
        omega
      · have buffer := (hwin2 hrange).2.2.2 advancing
        unfold textStart at original ⊢
        rw [iss, una, maxSeq, buffer]
        simpa only [advancing, ↓reduceIte] using original
    | Sent fin =>
      have before := oldFin fin sent
      have afterFin := finGeometry fin (finKept.trans sent)
      simp only [sent] at original
      simp only [finKept, sent]
      unfold textStart at original before afterFin ⊢
      rw [maxSeq, iss]
      have grows : c.send.una.val ≤ c2.send.una.val := by rw [una]; split <;> omega
      by_cases oldOutstanding : c.send.una.val ≤ fin.val
      · have position := before.1 oldOutstanding
        simp only [oldOutstanding, ↓reduceIte] at original
        by_cases outstanding : c2.send.una.val ≤ fin.val
        · have position' := afterFin.1 outstanding
          simp only [outstanding, ↓reduceIte]
          rw [iss] at position'
          omega
        · have past : fin.val < c2.send.una.val := by omega
          have empty := afterFin.2 past
          have bound : c2.send.una.val ≤ c.send.max.val := by rw [una]; split <;> omega
          simp only [outstanding, ↓reduceIte]
          omega
      · have empty := before.2 (by omega)
        simp only [oldOutstanding, ↓reduceIte] at original
        omega
  refine ⟨⟨r_sk, r_sb, r_ad, r_ch, r_wn, r_mw, r_tx, r_cg, ?_⟩,
    by rw [e_send, iss], by rw [e_send, finKept]⟩
  simp only [textStart, e_send, e_buffer, sendCapacity, rowRttConfig, rttConfig, rowRtt]
  exact ⟨ring, hwf.2.2.2.1, (by rw [iss]; exact issFloor), coordinates.1, coordinates.2.1,
    coordinates.2.2.1, (by rw [maxSeq]; exact maxLimit), coordinates.2.2.2, env.rtt_valid, bounded, (by simpa only [textStart] using finGeometry),
    (by simpa only [textStart] using sendSpace)⟩

theorem go_slice_slot_rest {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    SlotSenderGeometry laws config c' := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -, -, -, -, -, -, hroom, -, -⟩ :=
    hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨view, rtt, _⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1
      hroom hle (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  exact (go_ack_slot_rest hRows hslot env hgo hest hkf1 view rtt).1

#print axioms go_slice_slot_rest

/-- The text stage changes the reports only by the urgent report
(`ArriveTextOpenPost`): the close report stays, with or without URG. -/
theorem reports_close_of_notify {r r' : conn.Reports} {b : Bool} {P : Prop}
    (hon : b = true →
      r' = { r with urgent := true, urgent_remaining := r'.urgent_remaining, pending := true } ∧ P)
    (hoff : b = false → r' = r) : r'.close = r.close := by
  cases b with
  | false => exact congrArg conn.Reports.close (hoff rfl)
  | true => rw [(hon rfl).1]

open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt) in
open TcpLayerSackInv (boardOf) in
open TcpLayerTopDataRunsMem (boardSeqs) in
/-- The actual receive tail preserves readiness or deferral and raises
`owes` for a pending FIN or buffered text beyond the final send cursor.
The final sender coordinates come from the actual ACK result. -/
theorem go_slice_tail_owes_general {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    (RowReadyOrDeferred c → RowReadyOrDeferred c') ∧
    c'.state = c.state ∧ c'.agreed = c.agreed ∧
    c'.reset = c.reset ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
    c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
    c'.ends = c.ends ∧
    (c'.reports.close = c.reports.close ∧
      (arv.segment.header.flags.urg = false → c'.reports = c.reports)) ∧
    c'.generation = c.generation ∧
    ((bufLaw laws).view c'.recv_buffer.storage).length =
      ((bufLaw laws).view c.recv_buffer.storage).length ∧
    (c'.send.fin ≠ conn.Fin.None → c'.owes = true) ∧
    (c'.send.next.val - c'.send.una.val < c'.send_buffer.len.val → c'.owes = true) ∧
    c'.send.una.val ≤ c'.send.next.val ∧ c'.send.next.val ≤ c'.send.max.val ∧
    c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = sg.window ∧
    receiveSettings c' = receiveSettings c ∧
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c).toList) samp
    RcvSyncAt (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt (bufLaw laws) c' inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) ∧
    established inc.agreed (inc.proto ++ [.received x]) = true := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  obtain ⟨c5, c6, -, hk, ⟨hhas5, hwindow5, hsettings5⟩, hx, -, hncl⟩ :=
    goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg
    hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes hdata
    samp hsamp
  have hk' := hk
  obtain ⟨h5recv, -, -, h5st, h5agr, h5gen, h5ends, -, h5rep, -, -, h5owes, h5reset, _, h5r2,
    h5r2s, h5tso, h5buffer, _, _⟩ := hk'
  obtain ⟨-, hrcv, hbuf, hearly, hestL, -, hurgent, htext, hdef6, h6geo, -⟩ := hx
  have h6len := h6geo.receive_capacity
  have h6st : c6.state = c.state := by rw [htext]; exact h5st
  have h6owes : c6.owes = c5.owes := by rw [htext]
  have h6agr : c6.agreed = c5.agreed := by rw [htext]
  have h6reset : c6.reset = c5.reset := by rw [htext]
  have h6settings : c6.settings = c5.settings := by rw [htext]
  have h6retrans : c6.retrans = c5.retrans := by rw [htext]
  have h6tso : c6.send_cold = c5.send_cold := by rw [htext]
  have h6ends : c6.ends = c5.ends := by rw [htext]
  have h6gen : c6.generation = c5.generation := by rw [htext]
  dsimp only [TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost] at hurgent
  obtain ⟨-, -, -, -, hnotify, hnot⟩ := hurgent
  have h6close : c6.reports.close = c5.reports.close := reports_close_of_notify hnotify hnot
  have h6rep : arv.segment.header.flags.urg = false → c6.reports = c5.reports := fun hurg => by
    have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hseg.flags]; exact hurg
    exact hnot (by
      rw [TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags) hurg']
      rfl)
  obtain ⟨u, hu, hc'⟩ := hncl (by rw [h6st]; first | (intro hh; cases hh) | (rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh))
  have hdef : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hc']
    exact hdef6.trans hk.2.2.2.2.2.2.2.2.2.1
  obtain ⟨u', hu', huv⟩ := TcpLayerTopDataFast.conn_unsent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c6
  rw [hu] at hu'; obtain rfl := ok_inj hu'
  have hsend : c'.send = c6.send := by rw [hc']
  have hbuffer : c'.send_buffer = c6.send_buffer := by rw [hc']
  have howes : c'.owes = (c6.owes || tailOwes c6 u) := by rw [hc']
  have hsettings6 : receiveSettings c6 = receiveSettings c5 := by
    unfold receiveSettings
    rw [htext]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, unaNext, nextMax, -⟩ :=
    go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry
      hfin hverd hbytes
  refine ⟨fun hr => ?_, by rw [hc']; exact h6st, by rw [hc']; exact h6agr.trans h5agr,
    by rw [hc']; exact h6reset.trans h5reset,
    by rw [hc']; show c6.settings.r2_ms = _; rw [h6settings]; exact h5r2,
    by rw [hc']; show c6.retrans.r2_syn_ms = _; rw [h6retrans]; exact h5r2s,
    by rw [hc']; show c6.send_cold.ts_offset = _; rw [h6tso]; exact h5tso,
    by rw [hc']; exact h6ends.trans h5ends,
    ⟨by rw [hc']; exact h6close.trans (congrArg conn.Reports.close h5rep),
      fun hurg => by rw [hc']; exact (h6rep hurg).trans h5rep⟩,
    by rw [hc']; exact h6gen.trans h5gen,
    by rw [hc']; show ((bufLaw laws).view c6.recv_buffer.storage).length = _; rw [h6len, h5buffer],
    fun hf => ?_, fun hlt => ?_, unaNext, nextMax,
    by rw [hc', htext]; exact hhas5, by rw [hc', htext]; exact hwindow5,
    by rw [hc']; exact hsettings6.trans hsettings5, ?_⟩
  · rcases hr with ho | hd
    · left; rw [howes, h6owes, h5owes, ho]; rfl
    · right; rw [hdef]; exact hd
  · rw [howes]; unfold tailOwes
    rw [hsend] at hf
    cases hfc : c6.send.fin with
    | None => exact absurd hfc hf
    | _ => simp
  · rw [howes]; unfold tailOwes
    rw [hsend, hbuffer] at hlt
    change c6.incarnation.send.next.val - c6.incarnation.send.una.val < c6.send_buffer.len.val at hlt
    have hpos : u.val > 0 := by rw [huv]; omega
    simp [hpos]
  · rw [hc']
    exact ⟨hrcv, hbuf, hearly, hestL⟩

#print axioms go_slice_tail_owes_general

open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt) in
open TcpLayerSackInv (boardOf) in
open TcpLayerTopDataRunsMem (boardSeqs) in
/-- The same-ACK projection retains the original unchanged sender facts. The
reports keep the close report, and all of them on a segment without URG. -/
theorem go_slice_tail_owes {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    (RowReadyOrDeferred c → RowReadyOrDeferred c') ∧
    c'.state = c.state ∧ c'.agreed = c.agreed ∧
    c'.reset = c.reset ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
    c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
    c'.ends = c.ends ∧
    (c'.reports.close = c.reports.close ∧
      (arv.segment.header.flags.urg = false → c'.reports = c.reports)) ∧
    c'.generation = c.generation ∧
    ((bufLaw laws).view c'.recv_buffer.storage).length =
      ((bufLaw laws).view c.recv_buffer.storage).length ∧
    (c'.send.fin ≠ conn.Fin.None → c'.owes = true) ∧
    (c'.send.next.val - c'.send.una.val < c'.send_buffer.len.val → c'.owes = true) ∧
    c'.send.una.val ≤ c'.send.next.val ∧ c'.send.next.val ≤ c'.send.max.val ∧
    c'.now = c.now ∧ c'.send.fin = c.send.fin ∧
    c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = sg.window ∧
    c'.send.iss = c.send.iss ∧ c'.send.una = c.send.una ∧
    c'.send.max = c.send.max ∧ c'.send_buffer = c.send_buffer ∧
    c'.rtt = c.rtt ∧
    receiveSettings c' = receiveSettings c ∧
    (c'.send_cold.urgent = c.send_cold.urgent ∧
      c'.send_cold.urgent_active = c.send_cold.urgent_active) ∧
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c).toList) samp
    RcvSyncAt (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt (bufLaw laws) c' inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) ∧
    established inc.agreed (inc.proto ++ [.received x]) = true := by
  obtain ⟨ready, state, agreed, reset, r2, r2syn, tsOffset, ends, reports, generation,
    capacity, finOwes, textOwes, unaNext, nextMax, hasWindow, window, settings, received⟩ :=
    go_slice_tail_owes_general hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun
      hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes hdata samp hsamp
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    outstanding, -, -, -, -, room, -, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨-, -, una, -, now, -, -, -, -, -, iss, maxSeq, buffer, fin, rtt, -, urgent, -⟩ :=
    go_slice_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1
      hwf.2.2.2.2.2.2.2.1 room hle (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry
      hfin hverd hnoadv hbytes hwf.2.2.2.2.2.2.2.2.2.2.1
      hwf.2.2.2.2.2.2.2.2.2.2.2.1
      hwf.2.2.2.2.2.2.2.2.2.2.2.2.1 outstanding
  exact ⟨ready, state, agreed, reset, r2, r2syn, tsOffset, ends, reports, generation,
    capacity, finOwes, textOwes, unaNext, nextMax, now, fin, hasWindow, window,
    iss, una, maxSeq, buffer, rtt, settings, urgent, received⟩

#print axioms go_slice_tail_owes


open TcpLayerTopDataGeneralGo in
/-- `RowsInv.slot_wf` of the processed row of the same-ACK slice. The
receive side comes from `text_open_bounds` on the `ArriveTextOpenPost` that
`goStep_slice_recv` returns for the text stage (`c5` to `c6`), whose receive
side the `Go` tail keeps (it only raises `owes`), with the ACK, Timestamps
and ECN steps keeping the old row's receive side (`StageKeep`). The
send buffer and sequence bounds and the RTT state come from the actual
ACK result in `go_slice_slot_rest`, including the local FIN relation after
actual send-buffer removal. -/
theorem go_slice_slot_wf {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (l' : List (CallsEv Msg)) (inc' : Inc Msg) :
    c'.recv.fin = false ∧
    (∀ r ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len,
      c'.recv.next.val < r.1) ∧
    (RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' →
      RingWf (bufLaw laws) c'.recv_buffer ∧
      RingWf (bufLaw laws) c'.send_buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv_buffer.storage).length ∧
      config.send_bytes.val ≤ ((bufLaw laws).view c'.send_buffer.storage).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.early.rows).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
      TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
      TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
        (min c'.recv.edge.val
          (c'.recv.next.val +
            (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) ∧
      c'.ack_delay_ms.val ≤ 200 ∧
      c'.challenge.count.val ≤ c'.settings.challenge_limit.val ∧
      (c'.state = .Closed →
        c'.owes = (match c'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
        c'.timers.wake = seq.FAR ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      (c'.state = .Listen →
        c'.timers.wake = seq.FAR ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
        c'.generation.val > 0) ∧
      (HasFourTuple c'.state →
        seq.CYCLE.val ≤ c'.send.iss.val ∧
        c'.send.iss.val ≤ c'.send.una.val ∧
        c'.send.una.val ≤ c'.send.next.val ∧
        c'.send.next.val ≤ c'.send.max.val ∧
        c'.send.max.val < seq.LIMIT.val ∧
        c'.send.max.val - c'.send.una.val ≤ 1073741826 ∧
        c'.send.window.val ≤ 1073741824 ∧
        c'.send.max_window.val ≤ 1073725440 ∧
        c'.agreed.send_shift.val ≤ 14 ∧
        c'.agreed.receive_shift.val ≤ 14 ∧
        seq.CYCLE.val ≤ c'.recv.irs.val ∧
        c'.recv.irs.val ≤ c'.recv.next.val ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824 ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ c'.agreed.receive_shift.val ∧
        c'.recv.edge.val < seq.LIMIT.val - 1 ∧
        (RttProofs.config c'.rtt_config).Valid ∧
        (RttProofs.tcp c'.rtt).Bounded ∧
        TxChecksumAndMtuOk c' ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
          (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
          (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0)) ∧
        c'.recv.edge.val - c'.recv.next.val ≤
          ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
          c'.generation.val > 0)) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have w_rb := hwf.2.2.1
  have w_er := hwf.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, w_ss, w_rs, w_cirs, w_in, hle, w_e30,
    w_esh, hedge, -, -, -, -, -, -, o_os, -, -, -, w_fin, hroom, -, w_ex⟩ :=
    hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, -, -, w_gpos⟩ := w_ex
  obtain ⟨c5, c6, -, hk, -, hx, -, hncl⟩ := goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg
    hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes hdata
    samp hsamp
  obtain ⟨h5recv, -, -, h5st, h5agr, h5gen, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, _⟩ := hk
  obtain ⟨r_sk, r_sb, r_ad, r_ch, r_wn, r_mw, r_tx, r_cg, ring, capacity,
    issFloor, issUna, unaNext, nextMax, maxLimit, flightLimit, rttConfig, rttBound, finGeometry, -⟩ :=
    go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd
      hbytes
  obtain ⟨-, -, -, -, -, -, -, htext, -, geo, -⟩ := hx
  obtain ⟨b_nge, b_nle, b_edge, b_irs, b_wf, b_slen, b_elen, b_room, b_runs, b_above⟩ := geo
  have b_fin : c6.recv.fin = c5.recv.fin := by rw [htext]
  have b_agr : c6.agreed = c5.agreed := by rw [htext]
  have b_st : c6.state = c5.state := by rw [htext]
  simp only [stageRing] at b_slen
  simp only [stageRuns] at b_elen
  simp only [h5recv] at b_nge b_edge b_irs
  have h6st : c6.state = c.state := b_st.trans h5st
  obtain ⟨u, -, hc'⟩ := hncl (by rw [h6st]; first | (intro hh; cases hh) | (rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh))
  have finalState : c'.state = c.state := by rw [hc']; exact h6st
  have e_recv : c'.recv = c6.recv := by rw [hc']
  have e_buffer : c'.recv_buffer = c6.recv_buffer := by rw [hc']
  have e_early : c'.early = c6.early := by rw [hc']
  have e_agr : c'.agreed = c.agreed := by rw [hc']; exact b_agr.trans h5agr
  have e_gen : c'.generation = c.generation := by
    rw [hc']; show c6.generation = c.generation
    rw [← h5gen, htext]
  have hev : c6.recv.edge.val = c.recv.edge.val := by rw [b_edge]
  refine ⟨by rw [e_recv, b_fin, h5recv]; exact hrfin, ?_, fun hm' => ?_⟩
  · rw [e_recv, e_early]
    exact b_above
  refine ⟨by rw [e_buffer]; exact b_wf, ring,
    by rw [e_buffer, b_slen]; exact w_rb, capacity,
    by rw [e_early, b_elen]; exact w_er, r_sk, r_sb, by rw [e_recv, e_early, e_buffer]; exact b_runs, r_ad, r_ch,
    (fun hh => absurd (finalState.symm.trans hh) (TcpLayerTopDataGeneralGoTakesText.TakesText.ne_closed hest)),
    (fun hh => absurd (finalState.symm.trans hh) (TcpLayerTopDataGeneralGoTakesText.TakesText.ne_listen hest)),
    fun _ => ?_⟩
  refine ⟨issFloor, issUna, unaNext, nextMax, maxLimit, flightLimit, r_wn, r_mw,
    by rw [e_agr]; exact w_ss, by rw [e_agr]; exact w_rs,
    by rw [e_recv, b_irs]; exact w_cirs, by rw [e_recv, b_irs]; omega,
    by rw [e_recv]; exact b_nle, by rw [e_recv]; omega,
    by rw [e_recv, e_agr]; exact Nat.le_trans (by omega) w_esh,
    by rw [e_recv, hev]; exact hedge, rttConfig, rttBound,
    r_tx, r_cg, finGeometry, by rw [e_recv, e_buffer]; exact b_room, hm', by rw [e_gen]; exact w_gpos⟩
#print axioms go_slice_slot_wf

open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoLog (procInc) in
open TcpLayerTopFrame (Fld) in
private theorem same_ack_send_fields {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hft : HasFourTuple c.state) (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (t_iss : c'.send.iss = c.send.iss) (t_una : c'.send.una = c.send.una)
    (t_max : c'.send.max = c.send.max) (t_send_buf : c'.send_buffer = c.send_buffer)
    (t_fin_eq : c'.send.fin = c.send.fin) :
    let inc' := procInc inc [Entry.received x m]
    Fld.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' .sent_before ∧
    Fld.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' .written_eq ∧
    Fld.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' .send_buf_bytes := by
  intro inc'
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    change (procInc inc [Entry.received x m]).proto = _
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hentries : entries inc'.log = entries inc.log ++ [Entry.received x m] :=
    TcpLayerTopDataGeneralGoLog.procInc_entries inc _
  have hagreed : inc'.agreed = inc.agreed := rfl
  have hsame_una := sndState_una_snoc_rx_at_una inc.agreed inc.proto x hnoadv
  have htext_start : textStart c' = textStart c := by unfold textStart; rw [t_iss, t_una]
  obtain ⟨hsend_stream, hsent_new⟩ := TcpLayerTopDataGeneralGoAckBuf.stream_after_burst
    inc.agreed (entries inc.log) x m [] (fun _ h => by cases h)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Fld.holds]
    rw [hproto, hagreed, htext_start, t_send_buf, t_una, t_max]
    intro _ y hlo hhi
    have hsent_octets : sentOctets inc.agreed (inc.proto ++ [.received x]) =
        sentOctets inc.agreed inc.proto := by
      rw [TcpLayerTopDataProcSnd.sentOctets_snoc_receive, hsame_una,
        TcpProtoSpec.SendStream.lt32_self]
      rfl
    unfold TcpProtoSpec.sentBefore
    rw [hsent_octets]
    exact hmatch0.sent_before hft y hlo hhi
  · dsimp only [Fld.holds]
    intro _
    rw [hentries, hagreed, hsent_new, htext_start, t_send_buf, t_max]
    unfold TcpProtoSpec.written
    rw [hsend_stream]
    exact hmatch0.written_eq hft
  · dsimp only [Fld.holds]
    intro _
    rw [hentries, hsend_stream, t_fin_eq, t_una, t_iss, htext_start, t_send_buf]
    exact hmatch0.send_buf_bytes hft

open TcpLayerTopDataGeneralGoLog (procInc) in
open TcpLayerTopFrame (Fld) in
private theorem same_ack_agreed_rto_fields {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hft : HasFourTuple c.state) (hnss : c.state ≠ .SynSent)
    (hest_old : established inc.agreed inc.proto = true) (hno_syn : x.seg.header.flags.syn = false)
    (t_agr : c'.agreed = c.agreed) (t_ends : c'.ends = c.ends) (t_rtt : c'.rtt = c.rtt) :
    let inc' := procInc inc [Entry.received x m]
    Fld.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' .agreed_sync ∧
    Fld.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' .rto_sync ∧
    (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  intro inc'
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    change (procInc inc [Entry.received x m]).proto = _
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hentries : entries inc'.log = entries inc.log ++ [Entry.received x m] :=
    TcpLayerTopDataGeneralGoLog.procInc_entries inc _
  have hagreed : inc'.agreed = inc.agreed := rfl
  obtain ⟨-, hpeer_syns, hcrossing, hours, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
  have rtoEq : rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    rw [hentries, hagreed,
      TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ hest_old trivial]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Fld.holds]
    intro _ _
    rw [t_agr, t_ends, hagreed, hproto]
    obtain ⟨hmss, hrcv, hsnd, hts, hpaws, hsettled⟩ :=
      hmatch0.agreed_sync hft hnss
    refine ⟨hmss, hrcv, hsnd, hts, hpaws, fun _ hc => ?_⟩
    rw [hcrossing] at hc
    have ho := hsettled hest_old hc
    unfold crossingOptionsSettled at ho ⊢
    rw [hours, hpeer_syns]
    rcases Bool.or_eq_true_iff.mp ho with h | h
    · exact Bool.or_eq_true_iff.mpr
        (Or.inl (TcpLayerTopDataProcSnd.crossingAckSeen_mono_snoc_rx inc.proto x h))
    · exact Bool.or_eq_true_iff.mpr (Or.inr h)
  · dsimp only [Fld.holds]
    intro _
    rw [t_rtt, rtoEq]
    exact hmatch0.rto_sync hft
  · rw [t_rtt, rtoEq]
    exact fun h => h

/-- A received segment moves neither ISS nor SND.NXT of the log's send variables. -/
theorem sndState_snoc_rx_iss_nxt (a : Agreed) (p : List Event) (x : Rx) :
    (sndState a (p ++ [.received x])).iss = (sndState a p).iss ∧
      (sndState a (p ++ [.received x])).nxt = (sndState a p).nxt := by
  rw [TcpLayerTopDataUserHelpers.sndState_snoc]
  unfold sndStep
  simp only
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- `RowMatchesInc.last_send_rto` after an ACK of SND.UNA: the arrival sends nothing,
takes no sample and leaves the RTO of the established log, ISS, SND.UNA and SND.NXT. -/
theorem same_ack_last_send_rto {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hentries : entries inc'.log = entries inc.log ++ [Entry.received x m])
    (hagreed : inc'.agreed = inc.agreed)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (hest : established inc.agreed inc.proto = true)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false) :
    TcpLayerTopFrame.Fld.last_send_rto.holds lwB lwE l' nm' c' inc' := by
  dsimp only [TcpLayerTopFrame.Fld.holds]
  intro _ _ y t0 r0 hout hls
  rw [hentries, hagreed, TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt
    tcpEndpointConfig.rto inc.agreed (entries inc.log) (Entry.received x m) _ trivial
    (synRtoReinit_false_of_established _ hest)] at hls
  rw [hentries, hagreed, TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ hest
    trivial]
  rw [hproto, hagreed] at hout
  obtain ⟨hiss, hnxt⟩ := sndState_snoc_rx_iss_nxt inc.agreed inc.proto x
  have huna := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x hnoadv
  unfold outstanding at hout
  rw [hiss, hnxt, huna] at hout
  exact hm.last_send_rto hft hest y t0 r0 hout hls

#print axioms same_ack_last_send_rto

/-- `same_ack_last_send_rto` on the ESTABLISHED slice: the row's SYN is acknowledged, so the
log is established. -/
theorem same_ack_last_send_rto_slice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {at_ : Usize} {nm' : Nat} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {rs : ReceiveState}
    {x : Rx} {m : RecvMore}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hiu : c.state ≠ .Established → c.send.iss.val < c.send.una.val)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hentries : entries inc'.log = entries inc.log ++ [Entry.received x m])
    (hagreed : inc'.agreed = inc.agreed)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false) :
    TcpLayerTopFrame.Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hsa : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    have hle0 := env.iss_le_una
    by_contra hge
    by_cases hE : c.state = .Established
    · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hne heq with h | h | h | h <;> rw [hE] at h <;> cases h
    · exact hge (hiu hE)
  have hest_old : established inc.agreed inc.proto = true := by
    have hs := (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hsa env.una_le_max)).2.2.2.1
    unfold established
    rw [env.peer_syn, hs, decide_eq_true hsa]
    rfl
  exact same_ack_last_send_rto hmatch0 hft hentries hagreed hproto hest_old
    (by rw [env.snd_una]; exact hnoadv)

#print axioms same_ack_last_send_rto_slice

open TcpLayerTopDataGeneralGo (receiveSettings) in
open TcpLayerTopDataGeneralGoLog (procInc) in
open TcpLayerTopFrame (Fld) in
private theorem received_settings_field {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hmatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hact : x.d.action = .process) (hno_syn : x.seg.header.flags.syn = false)
    (hsame : receiveSettings c' = receiveSettings c) :
    Fld.holds (bufLaw laws) (runsLaw laws) l' nm' c' (procInc inc [Entry.received x m])
      .settings_sync := by
  simp only [receiveSettings, Prod.mk.injEq] at hsame
  obtain ⟨hn, halg, hr2, hu, hk, hrep, htos, hhop, hopen⟩ := hsame
  obtain ⟨ln, lalg, lr2, lu, lk, lrep, ltos, lhop, lopen, _⟩ :=
    TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed tcpEndpointConfig
      (entries inc.log) x m hact hno_syn hmatch.not_ended
  dsimp only [Fld.holds]
  rw [TcpLayerTopDataGeneralGoLog.procInc_entries, ln, lalg, lr2, lu, lk, lrep, ltos, lhop, lopen,
    hn, halg, hr2, hu, hk, hrep, htos, hhop, hopen]
  exact hmatch.settings_sync

/-- The row parts a same-ACK receive run on an ESTABLISHED row may change
(`go_slice_match_fields`): every part but the state, the ends, the clock, the Agreed, ISS,
SND.MAX, the send FIN, the user settings and the repair flag. -/
def goSliceChanged : List TcpLayerTopFrame.Part :=
  [.bound, .opened, .reopenFromTw, .offerTs, .ecnEnabled, .ecnState, .sendUna, .sendNext,
    .sendWindow, .sendWl, .sendMaxWindow, .sendBuffer, .recvNext, .recvEdge, .recvIrs, .recvFin,
    .recvBuffer, .recvEarly, .recvUrgent, .recvUnack, .recvColdUrgent, .recvColdTs, .recvColdFin,
    .sendColdTs, .sendColdLoss, .sendColdUrgent, .rxAckWindow, .tsRecent, .lastAckSent, .ackOwed,
    .nagle, .userTimeoutMs, .keepAliveMs, .tos, .hopLimit, .retransState, .congestion, .cubic,
    .timersAck, .timersRetransmit, .probesUnanswered, .idle, .lastHeard, .keepAliveFrom,
    .keepAliveOwed, .probeAnswered, .outstandingSince, .rtt, .karn, .crossing]

/-- The groups of log observers a same-ACK receive keeps: the record names and the bytes sent. -/
def goSliceKept : List TcpLayerTopFrame.Obs := [.names, .bytesSent]

open TcpLayerTopFrame in
/-- One field of the frame theorem (`rowMatchesInc_frame`): a field that reads no changed part
and only kept groups of log observers holds for the new row against the extended log. -/
theorem holds_of_untouched {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)} (f : Fld)
    (hm : RowMatchesInc lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.Kept nm l inc l' sfx)
    (ht : f.Touched changed kept = false) :
    f.holds lwB lwE l' nm row' (Inc.appendOwn inc sfx) :=
  f.row_frame (fun p hp => hrow p (Fld.untouched_row ht p hp))
    (f.log_frame hm hb (fun o ho => hlog o (Fld.untouched_log ht o ho)) (rowMatchesInc_field hm f))

#print axioms holds_of_untouched

/-- The parts a same-ACK receive run keeps (`goSliceChanged`), from the run's equalities. -/
theorem goSlice_parts_same {Bf Rn : Type} {c c' : conn.Conn Bf Rn}
    (st : c'.state = c.state) (ends : c'.ends = c.ends) (now : c'.now = c.now)
    (agr : c'.agreed = c.agreed) (iss : c'.send.iss = c.send.iss) (max : c'.send.max = c.send.max)
    (fin : c'.send.fin = c.send.fin) (settings : c'.settings = c.settings)
    (repair : c'.congestion.repair = c.congestion.repair) :
    ∀ p, p ∉ goSliceChanged → p.Same c c' := by
  intro p hp
  cases p
  all_goals first
    | exact (hp (by decide)).elim
    | exact ⟨by rw [settings], by rw [settings], by rw [settings]⟩
    | simp only [TcpLayerTopFrame.Part.Same, st, ends, now, agr, iss, max, fin, settings, repair,
        Nat.le_refl]

#print axioms goSlice_parts_same

open TcpLayerTopFrame (Fld) in
/-- Every field of `RowMatchesInc` the frame touches for `go_slice_match_fields` is one of these. -/
private theorem goSlice_fld_exhaust (f : Fld)
    (htouched : f.Touched goSliceChanged goSliceKept = true)
    (h0 : f ≠ .ts_sync) (h1 : f ≠ .ack_timer_unacked) (h2 : f ≠ .snd_sync)
    (h3 : f ≠ .no_pending_obl) (h4 : f ≠ .cong_sync) (h5 : f ≠ .ecn_sync) (h6 : f ≠ .owed_sync)
    (h7 : f ≠ .alive_sync) (h8 : f ≠ .ack_allowance_sync) (h9 : f ≠ .retrans_sync)
    (h10 : f ≠ .karn_sync) (h11 : f ≠ .retrans_timer_ge_lastSend)
    (h14 : f ≠ .no_owed_rst) (h15 : f ≠ .not_ended)
    (h16 : f ≠ .not_awaiting_rst) (h17 : f ≠ .not_pending_abort) (h18 : f ≠ .no_abort_call)
    (h20 : f ≠ .rcv_sync) (h21 : f ≠ .recv_buf_bytes)
    (h22 : f ≠ .recv_early_bytes) (h23 : f ≠ .listening_eq) (h24 : f ≠ .agreed_scaling_sync)
    (h24s : f ≠ .agreed_sack_sync)
    (h25 : f ≠ .fin_called_iff) (h26 : f ≠ .fin_sent_iff) (h27 : f ≠ .phase_eq)
    (h28 : f ≠ .live_sync) (h29 : f ≠ .early_above_next) (h30 : f ≠ .state_sync)
    (h31 : f ≠ .rx_ack_window_sync) (h32 : f ≠ .rx_urgent_sync) (h33 : f ≠ .rx_urgent_floor)
    (h34 : f ≠ .sent_before) (h35 : f ≠ .written_eq) (h36 : f ≠ .send_buf_bytes)
    (h37 : f ≠ .listen_sync) (h38 : f ≠ .syn_sent_syns) (h39 : f ≠ .syn_recv_passive)
    (h40 : f ≠ .syn_recv_reopened) (h41 : f ≠ .syn_recv_not_resumed)
    (h42 : f ≠ .syn_recv_listen_carried)
    (h44 : f ≠ .syn_unacked_no_text) (h45 : f ≠ .syn_ack_peer_sync) (h46 : f ≠ .tw_una_max)
    (h47 : f ≠ .unsent_syn_no_syns) (h48 : f ≠ .ecn_setup_syn_ack)
    (h49 : f ≠ .syn_probe_unanswered) (h51 : f ≠ .path_room)
    (h52 : f ≠ .our_syns_ws) (h53 : f ≠ .agreed_sync) (h54 : f ≠ .rto_sync)
    (h55 : f ≠ .settings_sync) (h56 : f ≠ .urgent_sync) (h57 : f ≠ .last_send_rto)
    (h58 : f ≠ .kept_fin_backed) (h59 : f ≠ .tw_retransmit_clear) (h60 : f ≠ .settings_reads)
    (h61 : f ≠ .crossing_offers) (h62 : f ≠ .syn_recv_crossing_offer) (hcubic : f ≠ .cubic_sync) :
    False := by
  cases f <;> first
    | exact absurd htouched (by decide)
    | contradiction


open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoLog (procInc) in
open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt) in
open TcpLayerSackInv (boardOf) in
open TcpLayerTopDataRunsMem (boardSeqs) in
open TcpLayerTopFrame (Fld) in
/-- The fields of `RowMatchesInc` that follow from the run and the old row for
the processed row of the same-ACK slice, against the record's log with the
arrival appended: every field except `ts_sync`, `ack_timer_unacked` and
`snd_sync` (the processed row's `ProcRowOk` proves them), `no_pending_obl`
(the step's endpoint rules give it) and the eight proved field by field
(`cong_sync`, `ecn_sync`, `owed_sync`, `alive_sync`, `ack_allowance_sync`,
`retrans_sync`, `karn_sync`, `retrans_timer_ge_lastSend`) and `cubic_sync`, which
reads the reaction log. The premises are
the same-ACK take path's. -/
theorem go_slice_match_fields {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key s cs l)
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hslot : SlotSome mem s at_ c)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce' = true)
    (m : RecvMore)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c).toList) samp)
    (hinc' : inc' = procInc inc [Entry.received x m])
    (hl' : l' = l ++ [procEv (slotRecordId at_ c) inc.pair x m]) :
    ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f ≠ .no_pending_obl → f ≠ .cong_sync → f ≠ .ecn_sync → f ≠ .owed_sync →
      f ≠ .alive_sync → f ≠ .ack_allowance_sync → f ≠ .retrans_sync → f ≠ .karn_sync →
      f ≠ .retrans_timer_ge_lastSend → f ≠ .cubic_sync →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, hurgp⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  obtain ⟨-, t_st, t_agr, -, -, -, -, t_ends, -, t_gen, -,
    -, -, t_un, t_nm, t_now, t_fin_eq, t_has, t_window, t_iss, t_una, t_max, t_send_buf,
    t_rtt, t_settings, t_urg, t_rcv, t_buf, t_early, t_est⟩ :=
    go_slice_tail_owes (config := config) (key := key)
    hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hnoadv
    hce_back hbytes hdata samp hsamp
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    rw [hinc', TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hentries : entries inc'.log = entries inc.log ++ [Entry.received x m] := by
    rw [hinc', TcpLayerTopDataGeneralGoLog.procInc_entries]
  have hagreed : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have hdelivered : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    rw [hentries]
    exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) [] x m
      (fun _ h => by cases h)
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rcases hest with e | e | e <;> rw [e]
  have hact : x.d.action = .process := by rw [hx]; rfl
  have haccept : x.d.verdict = .accept := by rw [hx]; exact hverd
  have hno_syn : x.seg.header.flags.syn = false := by rw [hx]; exact hsyn
  have hsame_una := sndState_una_snoc_rx_at_una inc.agreed inc.proto x
    (by rw [hx, env.snd_una]; exact hnoadv)
  obtain ⟨hpeer1, hpeer_syns, hcrossing, hours, hfin_seq, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
  obtain ⟨-, -, -, -, -, -, -, -, -, hlistening, hclose_call, habort_call⟩ :=
    TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed tcpEndpointConfig
      (entries inc.log) x m hact hno_syn hmatch0.not_ended
  obtain ⟨hended, hawaiting, habort, howed⟩ :=
    TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed inc.proto x
      hact haccept hphase hmatch0.not_ended
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hsyn_acked : c'.send.una ≠ c'.send.iss := by
    intro he
    rw [t_una, t_iss] at he
    by_cases hE : c.state = .Established
    · rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 he with hs | hs | hs | hs <;>
        rw [hE] at hs <;> cases hs
    · have hlt := hkf1.iss_lt_una hE
      rw [he] at hlt
      exact Nat.lt_irrefl _ hlt
  have hmax_ne_iss : c'.send.max.val ≠ c'.send.iss.val := by
    have hle : c'.send.iss.val ≤ c'.send.una.val := by rw [t_iss, t_una]; exact env.iss_le_una
    intro h
    exact hsyn_acked (UScalar.eq_of_val_eq (by omega))
  have hest_old : established inc.agreed inc.proto = true := by
    have hne : c.send.iss.val ≠ c.send.una.val := by
      intro h
      apply hsyn_acked
      rw [t_una, t_iss]
      exact UScalar.eq_of_val_eq h.symm
    have hlt := Nat.lt_of_le_of_ne env.iss_le_una hne
    have hs := (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hlt env.una_le_max)).2.2.2.1
    unfold established
    rw [env.peer_syn, hs, decide_eq_true hlt]
    rfl
  have hphase_after : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized := by
    rw [hx]
    unfold phase tcpOcts
    rw [t_est]
    rfl
  have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro impossible <;> cases impossible
  -- the receive run (`goStep_slice_recv_tail`): its text stage, the urgent part and the frame
  obtain ⟨_, text, _, stage, _, textFacts, _, tail⟩ :=
    goStep_slice_recv_tail hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun
      hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes hdata samp hsamp
  obtain ⟨_, _, _, _, _, _, urgentPost, frame⟩ := textFacts
  obtain ⟨shape, _, _, backed⟩ := frame
  have stateText : text.state = c.state := by
    rw [shape]
    exact stage.2.2.2.1
  obtain ⟨unsent, _, rowEq⟩ := tail (by
    rw [stateText]; exact TcpLayerTopDataGeneralGoTakesText.TakesText.ne_closed hest)
  have finalSettings : c'.settings = c.settings := by
    rw [rowEq]
    change text.settings = c.settings
    rw [shape]
    exact stage.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have finalRepair : c'.congestion.repair = c.congestion.repair := by
    rw [rowEq]
    change text.congestion.repair = c.congestion.repair
    rw [shape]
    exact stage.repair
  -- RCV.UP and the urgent signal of the processed row against the log after the arrival
  -- (`go_slice_text_urgent`, with or without URG)
  have urgentAfter :
      TcpLayerTopDataGeneralGoTextSpec.RxUrgentAt c' inc.agreed (inc.proto ++ [.received x])
        (receivedStream (entries inc.log)).length ∧
      c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
      (c'.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v →
          v ≤ (receivedStream (entries inc.log)).length) := by
    obtain ⟨-, -, -, -, hur, hlo, hsignal⟩ :=
      go_slice_text_urgent (bufLaw laws) (runsLaw laws) (c' := c') (x := x) env hmatch0 hest hrfin
        stage urgentPost (by rw [hx]; exact hseg) (by rw [hx]; exact hurgp) hact
        (by rw [hx]; exact phase_synchronized_of_established t_est) (by rw [hx]; rfl) tail
    exact ⟨hur, hlo, hsignal⟩
  have urgentObserver : rcvUpOffset inc'.agreed inc'.proto =
      rcvUpOffset inc.agreed (inc.proto ++ [.received x]) := by
    rw [hagreed, hproto]
  have h_rx_urgent_sync : Fld.rx_urgent_sync.holds (bufLaw laws) (runsLaw laws)
      l' (slotRecordId at_ c') c' inc' := by
    intro _ _ _
    dsimp only
    rw [urgentObserver, hdelivered]
    exact urgentAfter.1
  have h_rx_urgent_floor : Fld.rx_urgent_floor.holds (bufLaw laws) (runsLaw laws)
      l' (slotRecordId at_ c') c' inc' := by
    intro _ _ _
    rw [urgentObserver, hdelivered]
    exact urgentAfter.2
  obtain ⟨h_no_recv_fin, h_early_above, h_slot_wf⟩ :=
    go_slice_slot_wf (config := config) (key := key) hRows hslot hmatch0 env
    hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes hdata
    samp hsamp l' inc'
  have hsend_fields := same_ack_send_fields (l' := l') (nm' := slotRecordId at_ c')
    (x := x) (m := m) hmatch0 hft (by rw [hx, env.snd_una]; exact hnoadv)
    t_iss t_una t_max t_send_buf t_fin_eq
  have hagreed_rto := same_ack_agreed_rto_fields (l' := l') (nm' := slotRecordId at_ c')
    (m := m) hmatch0 hft (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h) hest_old hno_syn t_agr t_ends t_rtt
  intro f hts hack_timer hsnd hobl hcong_f hecn_f howed_f halive_f hallow_f hretrans_f hkarn_f hrtimer_f hcubic
  -- the frame (`rowMatchesInc_frame`'s per-field step): a field that reads only the parts the
  -- run keeps and the record names or bytes sent is carried from the old match
  cases htouched : f.Touched goSliceChanged goSliceKept
  · have hlog : ∀ o ∈ goSliceKept, o.Kept (slotRecordId at_ c) l inc l'
        ([Entry.received x m].map Ev.entry) := by
      intro o ho
      simp only [goSliceKept, List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl
      · intro n hn
        rw [hl', toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
        exact Or.inl hn
      · intro t
        change bytesSent (procInc inc [Entry.received x m]).proto t = bytesSent inc.proto t
        rw [← hinc', hproto, TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
    have hid : slotRecordId at_ c' = slotRecordId at_ c := by
      unfold slotRecordId
      rw [t_gen]
    rw [hid, hinc']
    exact holds_of_untouched f hmatch0 (TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot)
      goSliceChanged (goSlice_parts_same t_st t_ends t_now t_agr t_iss t_max
        t_fin_eq finalSettings finalRepair) goSliceKept hlog htouched
  by_cases hr : f = .no_owed_rst
  · subst f
    change ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc'.agreed inc'.proto
    rw [hproto, hagreed, howed]
    exact hmatch0.no_owed_rst
  by_cases he : f = .not_ended
  · subst f
    change ended inc'.proto = false
    rw [hproto]
    exact hended
  by_cases hw : f = .not_awaiting_rst
  · subst f
    change awaitingRstClose inc'.proto = false
    rw [hproto]
    exact hawaiting
  by_cases ha : f = .not_pending_abort
  · subst f
    change pendingAbort inc'.agreed inc'.proto = false
    rw [hproto, hagreed]
    exact habort
  by_cases hc : f = .no_abort_call
  · subst f
    change (entries inc'.log).any TcpProtoSpec.Entry.abortCall = false
    rw [hentries, habort_call]
    exact hmatch0.no_abort_call
  by_cases hs : f = .rcv_sync
  · subst f
    change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RcvSyncAt (runsLaw laws) c' inc'.agreed inc'.proto
    intro _ _
    rw [hproto, hagreed, hx]
    exact t_rcv
  by_cases hb : f = .recv_buf_bytes
  · subst f
    change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RecvBufAt (bufLaw laws) c' inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length
    intro _ _
    rw [hproto, hagreed, hdelivered, hx]
    exact t_buf
  by_cases hy : f = .recv_early_bytes
  · subst f
    change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc'.agreed inc'.proto
    intro _ _
    rw [hproto, hagreed, hx]
    exact t_early
  by_cases hl : f = .listening_eq
  · subst f
    change listening (entries inc'.log) =
      (match c'.state with | .Listen => true | _ => false)
    rw [hentries, hlistening, hmatch0.listening_eq, t_st]
    rcases hest with e | e | e <;> rw [e]
  by_cases hg : f = .agreed_scaling_sync
  · subst f
    change HasFourTuple c'.state → c'.state ≠ .SynSent →
      (c'.agreed.scaling = conn.Scaling.On ↔
        (TcpProtoSpec.peerSyns inc'.proto).any (fun s => !s.wsValues.isEmpty) = true)
    intro _ _
    rw [t_agr, hproto, hpeer_syns]
    exact hmatch0.agreed_scaling_sync hft (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
  by_cases hgs : f = .agreed_sack_sync
  · subst f
    change HasFourTuple c'.state → c'.state ≠ .SynSent → c'.state ≠ .TimeWait →
      (c'.agreed.sack = conn.Sack.On ↔
        (TcpProtoSpec.peerSyn inc'.proto).any (fun r => r.seg.hasSackPermitted) = true) ∧
      (c'.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns inc'.proto ≠ [] →
        (TcpProtoSpec.ourSyns inc'.proto).any (·.hasSackPermitted) = true)
    intro _ _ _
    rw [t_agr, hproto, hpeer1, hours]
    exact hmatch0.agreed_sack_sync hft (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
      (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
  by_cases hfc : f = .fin_called_iff
  · subst f
    change HasFourTuple c'.state →
      (c'.send.fin ≠ conn.Fin.None ↔ List.any (entries inc'.log) TcpProtoSpec.Entry.closeCall = true)
    intro _
    rw [t_fin_eq, hentries, hclose_call]
    exact hmatch0.fin_called_iff hft
  by_cases hfs : f = .fin_sent_iff
  · subst f
    change HasFourTuple c'.state →
      (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
        ourFinSeq inc'.proto = some (UInt32.ofNat at'.val)) ∧
      ((c'.send.fin = conn.Fin.None ∨ c'.send.fin = conn.Fin.Queued) →
        ourFinSeq inc'.proto = none)
    intro _
    rw [t_fin_eq, hproto, hfin_seq]
    exact hmatch0.fin_sent_iff hft
  by_cases hph : f = .phase_eq
  · subst f
    change phase inc'.agreed inc'.proto = rowPhase c'
    rw [hproto, hagreed, hphase_after]
    unfold rowPhase
    rw [t_st]
    rcases hest with e | e | e <;> rw [e]
  by_cases hv : f = .live_sync
  · subst f
    change HasFourTuple c'.state →
      connectionLive inc'.agreed (entries inc'.log) inc'.start.isReopened = true ∧
        (c'.state = .SynSent → listens inc'.log = false)
    intro _
    refine ⟨?_, fun h => absurd (t_st.symm.trans h)
      (TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest)⟩
    have hstart : inc'.start = inc.start := by rw [hinc']; rfl
    rw [hentries, hagreed, hstart,
      TcpLayerTopDataProcSnd.connectionLive_snoc_process_open inc.agreed (entries inc.log)
        x m inc.start.isReopened hact hphase hphase_after hmatch0.not_ended]
    exact (hmatch0.live_sync hft).1
  by_cases hba : f = .early_above_next
  · subst f
    exact fun _ => h_early_above
  by_cases hst : f = .state_sync
  · subst f
    change HasFourTuple c'.state →
      timeWait inc'.agreed inc'.proto = (match c'.state with | .TimeWait => true | _ => false) ∧
      closing inc'.agreed inc'.proto = (match c'.state with | .Closing => true | _ => false) ∧
      lastAck inc'.agreed inc'.proto = (match c'.state with | .LastAck => true | _ => false) ∧
      ourFinAcked inc'.agreed inc'.proto =
        (match c'.state with | .FinWait2 | .TimeWait => true | _ => false)
    intro _
    have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h
    obtain ⟨-, -, -, -, -, hpeer, -⟩ := hmatch0.rcv_sync hft hnss
    obtain ⟨-, -, -, -, -, hpeer_new, -⟩ := t_rcv
    rw [hrfin] at hpeer
    have hxText := hx
    unfold tcpOcts at hxText
    rw [h_no_recv_fin, ← hxText] at hpeer_new
    have hpeer_eq : peerFinSeq inc.agreed (inc.proto ++ [.received x]) =
        peerFinSeq inc.agreed inc.proto := by
      have eq_none (peer : Option UInt32) (h : peer.isSome = false) : peer = none := by
        cases peer with
        | none => rfl
        | some _ => cases h
      exact (eq_none _ hpeer_new).trans (eq_none _ hpeer).symm
    obtain ⟨hfin_acked, hlast, hwait, hclosing⟩ :=
      TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin inc.agreed inc.proto x hno_syn hpeer_eq
    obtain ⟨-, -, hlast_old, hfin_acked_old⟩ := hmatch0.state_sync hft
    rw [hproto, hagreed, t_st]
    rcases hest with e | e | e <;> rw [e] at hlast_old hfin_acked_old ⊢ <;>
      exact ⟨by rw [hwait, hpeer]; simp, by rw [hclosing, hpeer]; simp, hlast.trans hlast_old,
        by rw [hfin_acked, hsame_una]; exact hfin_acked_old⟩
  by_cases hwin : f = .rx_ack_window_sync
  · subst f
    change HasFourTuple c'.state →
      (if c'.has_rx_ack_window then some (UInt16.ofNat c'.last_rx_ack_window.val) else none) =
        ((rxs inc'.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
          (·.seg.header.window)
    rw [hinc']
    exact TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go (es := [])
      (fun _ h => by cases h) hact (by rw [hx]; exact hack)
      t_has t_window (by rw [hx]; exact hseg.window)
  by_cases hus : f = .rx_urgent_sync
  · subst f
    exact h_rx_urgent_sync
  by_cases huf : f = .rx_urgent_floor
  · subst f
    exact h_rx_urgent_floor
  by_cases hsent : f = .sent_before
  · subst f
    rw [hinc']
    exact hsend_fields.1
  by_cases hwritten : f = .written_eq
  · subst f
    rw [hinc']
    exact hsend_fields.2.1
  by_cases hbytes : f = .send_buf_bytes
  · subst f
    rw [hinc']
    exact hsend_fields.2.2
  by_cases hlisten : f = .listen_sync
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hsyn_sent : f = .syn_sent_syns
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hpassive : f = .syn_recv_passive
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hreopened : f = .syn_recv_reopened
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hresumed : f = .syn_recv_not_resumed
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hcarried : f = .syn_recv_listen_carried
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hsyn_text : f = .syn_unacked_no_text
  · subst f
    intro _ h _
    exact (hsyn_acked h).elim
  by_cases hsyn_peer : f = .syn_ack_peer_sync
  · subst f
    intro _ _ h
    exact (hsyn_acked h).elim
  by_cases htw : f = .tw_una_max
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hno_syns : f = .unsent_syn_no_syns
  · subst f
    exact fun _ h => (hmax_ne_iss h).elim
  by_cases hecn_syn : f = .ecn_setup_syn_ack
  · subst f
    exact fun _ _ h => (hsyn_acked h).elim
  by_cases hsyn_probe : f = .syn_probe_unanswered
  · subst f
    exact fun _ h => (hsyn_acked h).elim
  by_cases hroom : f = .path_room
  · subst f
    dsimp only [Fld.holds]
    rw [hproto]
    intro e he t n hmtu
    rcases List.mem_append.mp he with hn | hn
    · exact hmatch0.path_room e hn t n hmtu
    · rw [List.mem_singleton] at hn
      subst e
      rcases hmtu with hm | hm <;> cases hm
  by_cases hsyn_ws : f = .our_syns_ws
  · subst f
    dsimp only [Fld.holds]
    rw [hproto, hcrossing, hours]
    exact hmatch0.our_syns_ws
  by_cases hag : f = .agreed_sync
  · subst f
    rw [hinc']
    exact hagreed_rto.1
  by_cases hrt : f = .rto_sync
  · subst f
    rw [hinc']
    exact hagreed_rto.2.1
  by_cases hset : f = .settings_sync
  · subst f
    rw [hinc']
    exact received_settings_field hmatch0 hact hno_syn t_settings
  by_cases hsend_urgent : f = .urgent_sync
  · subst f
    have hoff : ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) =
        ackedStreamOffset inc.agreed inc.proto := by
      conv_lhs => unfold ackedStreamOffset
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      dsimp only
      rw [← TcpLayerTopDataUserHelpers.sndState_snoc, hsame_una,
        TcpProtoSpec.SendStream.lt32_self, Bool.and_false]
      rfl
    dsimp only [Fld.holds]
    intro _
    rw [hentries, TcpLayerTopDataArriveRfcCore.urgentEndOffset_snoc_rx, hagreed, hproto,
      hoff, t_iss, t_urg.1, t_urg.2]
    exact hmatch0.urgent_sync hft
  by_cases hlast_rto : f = .last_send_rto
  · subst f
    exact same_ack_last_send_rto_slice hRows hslot hest hkf1.iss_lt_una hmatch0 env hentries hagreed hproto
      (by rw [hx]; exact hnoadv)
  by_cases hkept : f = .kept_fin_backed
  · subst f
    intro _ present
    rw [rowEq] at present ⊢
    exact backed present
  by_cases htw_retransmit : f = .tw_retransmit_clear
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hsettings_reads : f = .settings_reads
  · subst f
    dsimp only [Fld.holds]
    have reopened : inc'.start.isReopened = inc.start.isReopened := by rw [hinc']; rfl
    obtain ⟨offer, limit, interval⟩ := settingsReads_append_noSettings inc.agreed inc.agreed
      inc.start.isReopened inc.start.isReopened (entries inc.log) [.received x m]
      (by simp [Entry.setting])
    rw [hentries, hagreed, reopened, offer, limit, interval, finalSettings]
    exact hmatch0.settings_reads
  by_cases hcross : f = .crossing_offers
  · subst f
    intro _ e
    rw [hagreed, hproto, hx] at e
    try unfold tcpOcts at e
    rw [t_est] at e
    cases e
  by_cases hsrco : f = .syn_recv_crossing_offer
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  exact (goSlice_fld_exhaust f htouched hts hack_timer hsnd hobl hcong_f hecn_f howed_f halive_f
    hallow_f hretrans_f hkarn_f hrtimer_f hr he hw ha hc hs hb hy hl hg hgs hfc hfs hph hv hba hst
    hwin hus huf hsent hwritten hbytes hlisten hsyn_sent hpassive hreopened hresumed hcarried
    hsyn_text hsyn_peer htw hno_syns hecn_syn hsyn_probe hroom hsyn_ws hag hrt
    hset hsend_urgent hlast_rto hkept htw_retransmit hsettings_reads hcross hsrco hcubic).elim
#print axioms go_slice_match_fields


open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerSackInv (boardOf)

/-- The actual row writer and native report ownership update publish the
receive and its optional urgent report, given the ordinary post-row invariant. -/
theorem take_general_go_slice_urgent {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx}
    -- the host before the call
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    -- the take path
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max now.val s.clock.val)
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
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    -- the row's record
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    -- the arrival: its segment is the one the decoder names
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hingress : Lookup.discardsIngress arv = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what the take path does not furnish
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce' = true)
    (hnet : network inc.pair = some (TcpSegmentRfc.netOf netR))
    (m : RecvMore) (hlocal : m.localAddress = (TcpSegmentRfc.netOf netR).localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m))) :
    ∃ rows' c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n));
      let rest : List (CallsEv Msg) := match optUrg with
        | none => []
        | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)];
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      let s' : Tcp M Bf Rn Rw Ow := { s with
        clock := c.now, rows := rows',
        reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending,
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed };
      let r := tcpHostForm config.receive_bytes key;
      let t := r.clock l now;
      ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, s') ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' at_ = ok (some c') ∧
      TcpTopRel mem laws config key s' l' (h ++ [.below b]) ∧
        r.At t (procEv (slotRecordId at_ c) inc.pair x m :: rest) ∧
        OnTime r l (procEv (slotRecordId at_ c) inc.pair x m :: rest) t t := by
  obtain ⟨rows', htake, hcnt, hat, hother⟩ :=
    take_general_go_row mem laws s netR bytes sy ce now hdec hsg hign hfind hslot hest hnow
      hquiet hfar hroute hrun
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, hurgp⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hports : ∀ q, ConnectionPortsOk (inc.proto ++
      [.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp)]) :=
    fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hfits.1, hfits.2.1⟩
  have hactive : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rw [hest]; intro hh; cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    TcpLayerTopDataArrivePrep.targetsRow_dispatch_tcb hR hactive (by rw [hest]; trivial) arv hingress
  have hclk : (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val := by
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max now.val ((tcpHostForm config.receive_bytes key).latest l) = max now.val s.clock.val
    rw [hlat]
  have hnow_t : c.now.val = (tcpHostForm config.receive_bytes key).clock l now := by rw [hclk]; exact hnow
  let s' : Tcp M Bf Rn Rw Ow := { s with
    clock := c.now, rows := rows',
    reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending,
    advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
  obtain ⟨c5, c6, h6, hk, hearly, hout⟩ := goStep_slice_urgent (s' := s')
    hrel hR hRows hslot hcs_nm hmatch0 env hnow_t hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun
    hest hrfin hnoKept hfin hverd hurgp hnoadv hce_back hbytes hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch hfresh
  have hx6 : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp := by
    rw [hx, hearly]
  unfold tcpOcts at hx6
  rw [← hx6] at hout
  refine ⟨rows', c5, c6, h6, hk, hearly, ?_⟩
  intro optUrg es rest inc' l' st r t hok est
  have actual := hout.2.2 hok est
  have hadv : s'.advice_owed = s.advice_owed := by
    show (s.advice_owed || c.retrans.negative_advice_owed) = s.advice_owed
    cases hs : s.advice_owed
    · rw [hrel.host_queue.advice_owed_sound hs at_ c hslot]; rfl
    · rfl
  refine ⟨htake, hat, ?_⟩
  exact arrive_process_step_rel_of_out (s' := s') hrel hR hRows hNB hDue hslot
    (by rw [hest]; trivial) hcs_nm hmatch0 hb actual hnow rfl rfl rfl
    rfl rfl rfl hadv rfl rfl hcnt hother hat

#print axioms take_general_go_slice_urgent

end TcpLayerTopDataGeneralGoHost

namespace TcpLayerTopDataArriveRst

open TcpLayerTopAssembly TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcHostRx TcpLayerTopDataUserHelpers TcpLayerTopDataArriveRfcCore

/-- An out-of-window reset or a segment missing its negotiated timestamp
leaves the selected row unchanged. At a quiet ESTABLISHED row the actual
host take writes that row back, retaining all observable host fields apart
from its effective clock. The general-route equation is explicit. -/
theorem take_general_silent_drop_row {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (netR : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {l : List (CallsEv Msg)} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {at_ : Usize} {c : conn.Conn Bf Rn}
    (hq : HostQueueInv mem laws s l)
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max now.val s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
    (htx : RingWf (bufLaw laws) c.send_buffer)
    (hrx : RingWf (bufLaw laws) c.recv_buffer)
    (hnlo : 4294967296 ≤ c.recv.next.val) (hnhi : c.recv.next.val < 2 ^ 62)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (hroute : ∀ ends, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ends ce c.now =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hdrop :
      ((Flags.ofNat sg.flags.val).rst = true ∧
        sg.seq.val ≠ c.recv.next.val % 4294967296 ∧
        ¬ rstInCurrentWindow 0 (c.recv.edge.val - c.recv.next.val)
          ((UInt32.ofNat sg.seq.val - UInt32.ofNat c.recv.next.val).toNat : Int)) ∨
      ((Flags.ofNat sg.flags.val).rst = false ∧
        TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = true)) :
    ∃ sf, Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, sf) ∧
      TcpLayerTopDataGeneralDefs.TcpObsEq mem sf { s with clock := c.now } := by
  have run : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c) := by
    rcases hdrop with ⟨hrst, hseq, hout⟩ | ⟨hrst, hmissing⟩
    · obtain ⟨c', hr, _, _, _, _, _, _, _, _, _⟩ :=
        TcpLayerTopDataArriveAck.arrive_reset_check_sync_spec (bufLaw laws) (runsLaw laws)
          c sg.seq (by change c.state ≠ .SynReceived; rw [hest]; intro h; cases h) htx hrx hnhi
      have same := (TcpLayerArrive.arrive_reset_eq _ _ _ _ c c' sg.seq hnlo hnhi hwnd hr).2.2 hseq hout
      subst c'
      unfold arrive.Conn.arrive_open_general_with
      rw [TcpLayerArrive.has_rst, bind_ok, hrst]
      simp only [↓reduceIte, hr, bind_ok]
    · have inactive : c.state ≠ .SynReceived := by
        rw [hest]
        exact conn.State.noConfusion
      have hunsent := TcpLayerArrive.syn_ack_unsent_false
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c (.inl inactive)
      unfold arrive.Conn.arrive_open_general_with
      rw [TcpLayerArrive.has_rst, bind_ok, hrst]
      simp only [Bool.false_eq_true, ↓reduceIte, hunsent, bind_ok, not_false_eq_true,
        decide_true, Bool.and_true]
      cases hs : c.agreed.stamps <;>
        simp only [TcpLayerTopDataGeneralOpenBranch.missingStamp, hs, Bool.false_and,
          Bool.true_and, Bool.false_eq_true] at hmissing
      simp only [bind_ok, uncurry_apply_pair, hmissing, Bool.true_and, ↓reduceIte]
      rw [← hs]
  obtain ⟨rows', takeRun, count, selected, other⟩ :=
    TcpLayerTopDataGeneralGoHost.take_general_go_row mem laws s netR bytes sy ce now
      hdec hsg hign hfind hslot hest hnow hquiet hfar hroute run
  have reports : (s.reports_owed || c.reports.pending || c.reports.pending) = s.reports_owed := by
    cases hs : s.reports_owed with
    | true => simp
    | false => rw [hq.reports_owed_sound hs at_ c hslot]; rfl
  have advice : (s.advice_owed || c.retrans.negative_advice_owed) = s.advice_owed := by
    cases hs : s.advice_owed with
    | true => simp
    | false => rw [hq.advice_owed_sound hs at_ c hslot]; rfl
  rw [reports, advice] at takeRun
  refine ⟨{ s with clock := c.now, rows := rows' }, takeRun, rfl, count, ?_⟩
  intro j
  by_cases same : j = at_
  · subst j
    obtain ⟨_, _, _, original⟩ := hslot
    exact selected.trans original.symm
  · exact other j same

/-- The actual silent-drop host certificate supplies the complete state
frame for the existing receive-history and timing step. -/
theorem take_general_silent_drop_step_rel {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {at_ : Usize} {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hest : row.state = .Established)
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws)
      row inc.agreed inc.proto rs)
    (hnow : row.now.val = max now.val s.clock.val)
    (source : ∃ sf, Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, sf) ∧
      TcpLayerTopDataGeneralDefs.TcpObsEq mem sf { s with clock := row.now })
    (hdrop : x.d.action = .dropSilent) (hce : x.d.ceHonored = false)
    (hinv : x.d.invalidate = TcpLayerTopDataGeneralRx.rxInv row x.seg)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : x.d.queued = rs.queued)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x) :
    let r := tcpHostForm config.receive_bytes key
    let ev : CallsEv Msg := .host (.conn (slotRecordId at_ row)
      ⟨some inc.pair, none, .entry (.received x m)⟩)
    ∃ sf, Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, sf) ∧
      TcpTopRel mem laws config key sf (l ++ [ev]) (h ++ [.below b]) ∧
      r.At (r.clock l now) [ev] ∧ OnTime r l [ev] (r.clock l now) (r.clock l now) := by
  intro r ev
  obtain ⟨sf, run, obs⟩ := source
  let rows := sf.rows
  let final : Tcp M Bf Rn Rw Ow := { s with clock := row.now, rows := rows }
  have heq : sf = final := by
    have eq := congrArg (fun host : Tcp M Bf Rn Rw Ow => ({ host with rows := sf.rows } : Tcp M Bf Rn Rw Ow)) obs.1
    exact eq
  rw [heq] at run obs
  refine ⟨final, run, ?_⟩
  have hft : HasFourTuple row.state := by rw [hest]; trivial
  have hne : x.d.action ≠ .process := by rw [hdrop]; decide
  have hts : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824 := by
    intro hon tc htc
    have hon' : TcpLayerTopDataGeneralRx.rxTsOn row = true := by
      simp only [TcpLayerTopDataGeneralRx.rxTsOn, hon]
    have kept := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row row x
      env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync hinv hne rfl rfl rfl (le_refl _) hon' tc htc
    have someTs := env.ts_some hon'
    cases old : tsState inc.agreed inc.proto with
    | none => rw [old] at someTs; cases someTs
    | some prior =>
      obtain ⟨_, _, _, _, _, _, priorFacts⟩ := hm.ts_sync hft hon
      have priorBounds := priorFacts prior old
      exact ⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2, priorBounds.2.2.2.2⟩
  apply arrive_nonProcess_step_rel (s' := final) (row' := row)
    (hrel := hrel) (hR := hR) (hRows := hRows) (hNB := hNB) (hDue := hDue)
    (hslot := hslot) (hft := hft)
    (hnot_tw := by rw [hest]; intro h0; cases h0)
    (hph_ne := by rw [env.phase]; intro h0; cases h0)
    (hcs_nm := hcs) (hmatch0 := hm) (hact := Or.inr hdrop) (hnc := hnc)
    (hq := fun rs' hrs => by rw [env.rcv] at hrs; cases hrs; exact hq)
    (hxt := hxt) (hb := hb) (hfits := hfits) (hretRoute := hret)
    (hdispatch := hdispatch)
    (hchallenge := hchallenge) (hrecv := hrecv) (hs'_clk := hnow)
    (hs'_cnt := obs.2.1) (hs'_other := fun j _ => obs.2.2 j)
    (hs'_at := by obtain ⟨_, _, _, read⟩ := hslot; exact (obs.2.2 at_).trans read)
    (hchal := env.challenge_le) (hnow' := le_refl _) (hnow_ge := le_refl _)
    (hcold' := env.cold) (howes_mono := id) (hack_mono := id)
    (hreply_owes := by intro impossible; rw [hdrop] at impossible; cases impossible)
    (hreply_ack := by intro impossible; rw [hdrop] at impossible; cases impossible)
    (hts_sync' := hts)
    (hece_sync' := by
      rw [TcpLayerTopHandshakeSynSentDropSpec.eceOn_snoc_rx hce hne]
      exact (hm.ecn_sync hft).2.2.2.1)
  all_goals rfl

#print axioms take_general_silent_drop_step_rel

#print axioms take_general_silent_drop_row

end TcpLayerTopDataArriveRst
