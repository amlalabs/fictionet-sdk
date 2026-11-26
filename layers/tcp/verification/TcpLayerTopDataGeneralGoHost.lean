import TcpLayerTopDataGeneralGo
import TcpLayerTopDataGeneralGoAckBuf
import TcpLayerTopDataSend
import TcpLayerTopDataGeneralRowWith
import TcpLayerTopDataGeneralGoTextBounds
import TcpLayerTopDataProcBurstObs
import TcpLayerTopCloseArriveTextSpec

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

`take_general_go_slice`: the same-ACK slice of `GoStep` from that call: the
segment `decode_received_rfc_with_options` names for the octets is the
arrival's, the row is the selected one, and `goStep_slice_take`,
`goStep_slice_procRowOk` and `arrive_process_step_rel_of_out` give the host
relation after the step with the processed row written back.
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
    (hfar : ((now1 = seq.FAR) && row.reopen.tw_at_far) = false) :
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
  have hrw : ({ row with state := conn.State.Established, now := row.now } : conn.Conn Bf Rn) = row := by
    rw [← hest]
  unfold Tcp.tick_row_for_take
  rw [hmut_r, bind_ok]
  simp only [hest, bind_ok, uncurry_apply_pair, hng, ↓reduceIte,
    TcpLayerTopDataTick.seq_reached_spec, hquiet, hfar, Bool.false_eq_true]
  rw [hrw]
  simp only [hest, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hp : row.reports.pending <;> cases ha : row.retrans.negative_advice_owed <;>
    simp only [Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte, bind_ok]

#print axioms tick_row_for_take_quiet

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
    (hfar : ((c.now = seq.FAR) && c.reopen.tw_at_far) = false)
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
  have hcst : ({ c with state := conn.State.Established } : conn.Conn Bf Rn) = c := by
    rw [← hest]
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
    simp only [hwo, Bool.false_eq_true, ↓reduceIte, hmut_r, bind_ok, uncurry_apply_pair, hest,
      hcst, hrw]
    cases hcs : c'.state <;> cases hp : c'.reports.pending <;>
      simp [htos, hcs, hp, bind_ok, uncurry_apply_pair]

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
  have he : ({ c with
      state := conn.State.Established,
      idle := c.idle,
      agreed := { c.agreed with stamps := c.agreed.stamps },
      send := { c.send with fin := c.send.fin } } : conn.Conn B E) = c := by
    rw [← hest]
  have bind_eq {α β : Type} {m : Result α} {k : α → Result β} {r : Result β} (P : α → Prop)
      (hm : ∃ a, m = ok a ∧ P a) (hk : ∀ a, P a → k a = r) : Std.bind m k = r := by
    obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hk a hpa
  unfold arrive.Conn.arrive_open
  rw [hest]
  simp only [bind_ok, uncurry_apply_pair, lift, hw]
  refine bind_eq (fun p : conn.Fin × Bool => p.1 = c.send.fin) ?_ ?_
  · cases c.send.fin <;> exact ⟨_, rfl, rfl⟩
  rintro ⟨f, b1⟩ hf
  dsimp only at hf; subst hf
  refine bind_eq (fun p : conn.Idle × Bool => p.1 = c.idle) ?_ ?_
  · cases c.idle <;> exact ⟨_, rfl, rfl⟩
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
    (hsel : (((match c.agreed.sack with | .On => true | .Off => false) &&
            decide (decoded.options.sack_len > 0#u8) &&
            ((sg.flags &&& arrive.ACK) != 0#u8)) ||
          (ce && (match c.agreed.ecn with | .On => true | .Off => false))) = true) :
    ∀ ends, arrive.Conn.arrive_open_with bR bM eR eM c decoded sg bytes ends ce now =
      arrive.Conn.arrive_open_general_with bR bM eR eM c sg bytes decoded.options.sack
        decoded.options.sack_len ce := fun ends => by
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec bR bM eR eM c decoded sg bytes ends
    ce now hstw]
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
    ce now hstw]
  refine (hif _ _ ?_).trans ?_
  · exact fun hh => Bool.false_ne_true (hsel.symm.trans hh)
  · rw [arrive_open_same_ack_pure bR bM eR eM c sg bytes hest htext hge hlim hak]
    rfl

#print axioms route_same_ack_pure

/-- The segment `decode_received_rfc_with_options` names for octets that
`decode_received` accepts as `decoded`: the arrival's segment at the host
step. -/
noncomputable def takeSeg {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)) :
    Segment :=
  Classical.choose (TcpLayerCalls.decode_received_rfc_with_options netR bytes _ hdec)

/-- The octets are accepted as `takeSeg hdec`, whose options are the decoded
ones. -/
theorem takeSeg_spec {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)) :
    Received (TcpSegmentRfc.netOf netR) (tcpOcts bytes.val) (.accept (takeSeg hdec)) ∧
      TcpSegmentRfc.Rep decoded.options (takeSeg hdec).options := by
  have h := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options netR bytes _ hdec)
  refine ⟨?_, h.2.2⟩
  have h1 := h.1
  revert h1
  cases netR <;> exact id

#print axioms takeSeg_spec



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
  (x.sacked, x.send, x.ack_delay_ms, x.challenge, x.congestion, x.cc, x.ends, x.tx_base_sum,
    x.tx_max_len, x.rtt_config, x.timers.persist, x.timers.time_wait, x.reopen.tw_at_far, x.state, x.ecn.timer_hold)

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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    ackView c' = ackView c2 ∧ c'.rtt = c2.rtt ∧ c'.now = c2.now ∧
      c'.timers.retransmit = c2.timers.retransmit ∧ c2.state = .Established ∧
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
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, h5now, -, -, -⟩ := hkeep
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
        { c4 with ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2] at hm5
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
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.recv.early.rows) c.recv.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  obtain ⟨c6', hc6', hpost⟩ := arrive_text_nofin_open_bytes_spec lwB lwE c5 sg bytes
    (Or.inl h5st) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
    (by rw [h5recv]; exact hwf) (by rw [h5recv]; exact hruns) (by rw [h5recv]; exact hroom)
    (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge) (by rw [h5recv]; exact hnot) hbytes
  rw [hc6] at hc6'
  obtain rfl := TcpLayerArrive.ok_inj hc6'
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, _, _, _, _, _, _, htake⟩ := hpost
  dsimp only [TakeTextBytesPost] at htake
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, retransmit, timeWait, persist, _⟩ := htake
  have h6st : c6.state = .Established := by rw [heq]; exact h5st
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
  obtain ⟨u, -, rfl⟩ := hncl (by rw [h6st]; intro hh; cases hh)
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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (clock : U64) (prior : PersistWake clock c) :
    (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
    PersistWake clock c' ∧
    c'.timers.time_wait = c.timers.time_wait ∧ c'.reopen.tw_at_far = c.reopen.tw_at_far ∧
    c'.state = .Established ∧ c'.now = c.now ∧ c'.rtt_config = c.rtt_config := by
  obtain ⟨view, _, rowNow, _, state, _, stamps⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨_, send, _, _, _, _, _, _, _, config, persistTail, timeWaitTail, farTail, stateTail, _⟩ := view
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, _, outside, inside, _, persist, _, timeWait, _⟩ :=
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
  obtain ⟨_, _, _, _, configAck, _, _, _, _, _, una, _, next, _, _, now, _, agreed, _⟩ := inside range
  have notClosing : c.state ≠ .Closing := by rw [hest]; intro h; cases h
  have notLast : c.state ≠ .LastAck := by rw [hest]; intro h; cases h
  obtain ⟨timeWaitAck, farAck, _⟩ := timeWait notClosing notLast
  refine ⟨by rw [persistTail]; exact persist, ?_, timeWaitTail.trans timeWaitAck,
    farTail.trans farAck, stateTail.trans state, rowNow.trans now, config.trans configAck⟩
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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (outstanding : ack.val < c.send.max.val) :
    c'.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ c'.now.val + max 1000 c'.rtt.rto.val := by
  obtain ⟨_, rtt, now, retransmit, established, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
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
    (by rw [established]; intro h; cases h) (by rw [established]; intro h; cases h)
  rw [rtt, now, retransmit]
  exact actual

#print axioms go_slice_advancing_retransmit_armed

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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    ackView c' = ackView c2 := by
  exact (go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
    hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes).1

#print axioms go_slice_ack_view

open TcpLayerTopDataGeneralGoAckBuf in
private theorem advancing_ack_send_readback {B E : Type}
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
    row.send.buffer.len.val = c.send.buffer.len.val - (min ack.val (finAt c) - textStart c) ∧
    (∀ k, k < row.send.buffer.len.val →
      ringByteAt lwB row.send.buffer k =
        ringByteAt lwB c.send.buffer ((min ack.val (finAt c) - textStart c) + k)) ∧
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
  have buffer : after.send.buffer.len.val =
      c.send.buffer.len.val - (min ack.val (finAt c) - textStart c) ∧
      ∀ k, k < after.send.buffer.len.val →
        ringByteAt lwB after.send.buffer k =
          ringByteAt lwB c.send.buffer ((min ack.val (finAt c) - textStart c) + k) := by
    have actualBuffer := (window inRange).2.2.1 advancing
    cases h : c.send.fin <;> simpa only [finAt, textStart, h] using actualBuffer
  rw [send]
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
    matched established synAcked shift decode noSyn isAck arrival process run rfl afterFour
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
/-- Match an advancing timestamp sample to an earlier sent echo with a
certified age within one wire clock period. -/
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
    (arrival : x.arrival = arv) (process : x.d.action = .process) (clock : x.t = c.now.val)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack) (advancing : c.send.una.val < ack.val)
    {value echo : U32} {i : Nat} {sent : Tx} {more : SendMore} {sentStamp : UInt32 × UInt32}
    (enabled : c.agreed.stamps = .On) (stamps : seg.stamps = some (value, echo))
    (negotiated : tsOkNow inc.agreed inc.proto = true)
    (index : i < (entries inc.log).length) (entry : (entries inc.log)[i]? = some (.sent sent more))
    (sentHasStamp : sentStamp ∈ sent.seg.tsValues)
    (echoMatches : UInt32.ofNat echo.val = sentStamp.1)
    (encoded : sentStamp.1 = UInt32.ofNat sent.t + UInt32.ofNat c.send_cold.ts_offset.val)
    (chronology : sent.t ≤ x.t) (fresh : x.t - sent.t < 4294967296)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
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
  have rxStamp : (UInt32.ofNat value.val, UInt32.ofNat echo.val) ∈ x.seg.tsValues := by
    change (UInt32.ofNat value.val, UInt32.ofNat echo.val) ∈ x.arrival.segment.tsValues
    rw [arrival]
    apply List.mem_of_head?
    exact (by simpa only [stamps, Option.map_some] using decode.stamps.symm)
  by_cases accepted : (core.num.U32.wrapping_sub tv echo).val < 2147483648
  · simp only [ackRttSample, enabled, stamps, accepted, ↓reduceIte, Option.some.injEq] at selected
    subst sample
    have elapsed := ack_timestamp_elapsed iR iM eR eM c tsval (echoMatches.trans encoded)
      (by rw [← clock]; exact chronology)
    rw [← clock, Nat.mod_eq_of_lt fresh] at elapsed
    refine ⟨update, ⟨Nat.zero_le _, Or.inl rfl⟩, cleared, ackNew, Or.inr
      ⟨negotiated, i, sent, more, index, entry, ?_,
        (UInt32.ofNat value.val, UInt32.ofNat echo.val), rxStamp, sentStamp, sentHasStamp, echoMatches⟩⟩
    change (core.num.U32.wrapping_sub tv echo).val - 0 = x.t - sent.t
    rwa [Nat.sub_zero]
  · have rejected : ackRttSample c seg.stamps ack tv = none := by
      simp only [ackRttSample, enabled, stamps, accepted, ↓reduceIte]
    rw [rejected] at selected
    cases selected

#print axioms advancing_ack_timestamp_sample_history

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
  obtain ⟨native, nativeRun, nativeClock⟩ :=
    TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  rw [tsval] at nativeRun
  obtain rfl := Result.ok_injective nativeRun
  have clock : UInt32.ofNat tv.val = (tcpLocalConfigOf rb key).tsValue net
      arv.segment.header.dstPort arv.segment.header.srcPort c.now.val := by
    rw [nativeClock, offset]
    apply UInt32.toNat_inj.mp
    simp only [LocalConfig.tsValue, tcpLocalConfigOf, Nat.zero_add, id_eq, UInt32.toNat_add,
      UInt32.toNat_ofNat', Nat.mod_mod]
    omega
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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val)
    (synAcked : c.send.iss.val < c.send.una.val) :
    AckRttObservation iR iM eR eM c sg.stamps ack c'.rtt env.rtt_valid := by
  obtain ⟨frame, sameRtt, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observations⟩ :=
    advancing_ack_send_readback lwB lwE env hest hgo lifted advancing frame
  rw [sameRtt]
  exact (observations synAcked).2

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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (synAcked : c.send.iss.val < c.send.una.val)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (floor : 1000 ≤ c.rtt.rto.val) (cap : c.rtt.rto.val ≤ 60000) :
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 := by
  obtain ⟨_, sameRtt, _⟩ := go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
    hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  rw [sameRtt]
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, _, outside, inside, _, _, _, _, _, same, _, observations, _⟩ :=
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
  · have observation := (observations hest synAcked advancing rfl).2
    obtain ⟨tv, native, _⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
    have sample := observation tv native
    cases chosen : ackRttSample c sg.stamps ack tv with
    | none =>
      simp only [chosen] at sample
      rw [sample]
      exact ⟨floor, cap⟩
    | some observed =>
      simp only [chosen] at sample
      exact observed_rto_range c.rtt c2.rtt c.rtt_config env.rtt_valid (RttProofs.sample observed)
        config floor cap sample
  · have notFinWait : c.state ≠ .FinWait1 := by rw [hest]; intro h; cases h
    have notClosing : c.state ≠ .Closing := by rw [hest]; intro h; cases h
    have notLast : c.state ≠ .LastAck := by rw [hest]; intro h; cases h
    rw [(same notFinWait notClosing notLast range advancing).1]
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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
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
      hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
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
    hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes synAcked config floor cap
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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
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
      hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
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
        (c'.timers.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ c.now.val + max 1000 c'.rtt.rto.val) := by
  obtain ⟨frame, _, finalNow, _, established, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  obtain ⟨inRange, afterNow, iss, una, maxSeq, _, _, _, _⟩ :=
    advancing_ack_send_readback lwB lwE env hest hgo lifted advancing frame
  have send : c'.send = c2.send := congrArg (fun fields => fields.2.1) frame
  have four : HasFourTuple c2.state := by rw [established]; trivial
  have iss2 : c2.send.iss = c.send.iss := by rw [← send]; exact iss
  have max2 : c2.send.max = c.send.max := by rw [← send]; exact maxSeq
  have una2 : c2.send.una.val = ack.val := by rw [← send]; exact una
  have observed := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (m := m) lwB lwE
    env hm hest synAcked shift hseg hsyn hack arrival process hgo rfl four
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
    hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes lifted advancing remaining
  rw [clock] at armed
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
    (sendBound : c.send.max.val ≤ textStart c + c.send.buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (finPosition : ∀ at' : U64, c.send.fin = .Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send.buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send.buffer.len.val = 0)) :
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.holds lwB lwE l' nm' row inc' .written_eq ∧
      Fld.holds lwB lwE l' nm' row inc' .send_buf_bytes := by
  obtain ⟨inFlight, _, iss, una, maxSeq, fin, length, bytes, _⟩ :=
    advancing_ack_send_readback lwB lwE env established run lifted advancing frame
  have length' : row.send.buffer.len.val =
      if c.send.una.val < ack.val then
        c.send.buffer.len.val - min (min ack.val (finAt c) - textStart c) c.send.buffer.len.val
      else c.send.buffer.len.val := by
    rw [length]
    simp only [advancing, ↓reduceIte]
    omega
  have bytes' (k : Nat) (hk : k < row.send.buffer.len.val) :
      ringByteAt lwB row.send.buffer k =
        ringByteAt lwB c.send.buffer (k + if c.send.una.val < ack.val then
          min (min ack.val (finAt c) - textStart c) c.send.buffer.len.val else 0) := by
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
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send.buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send.buffer.len.val = 0)) :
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
      matched established synAcked shift decode noSyn isAck arrival process run send rowFour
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
    (h : coldTx { x with ecn := { x.ecn with ece_owed := false } } = true) : coldTx x = true := by
  unfold coldTx at h ⊢
  cases hx : x.ecn.ece_owed
  · simpa [hx] using h
  · simp [hx]

#print axioms coldTx_clear_ece

/-- On the slice `go_slice_keep` reads, the processed row's cold mask is
sound: `arrive_ack_with` leaves it sound, `heard`, `note_timestamp` and the
ECN steps either refresh it (`refresh_cold_mask_sound`) or change no field
it summarises but clear `ece_owed`, `arrive_text`'s own walk
(`arrive_text_open_total_spec`) keeps it sound, and the last `owes` is not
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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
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
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, h5now, -, -, -⟩ := hkeep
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
    · exact TcpLayerTopDataUser.refresh_cold_mask_sound iR iM eR eM _ c5 (hc5a hce.1 hce.2)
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
  have hB5 : c5.recv.next.val < 2 ^ 62 := by
    rw [h5recv]
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hskip : ∀ pos : U64, seq.lift_seq c5.recv.next sg.seq = ok pos →
      c5.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by
    intro pos hp
    obtain ⟨p', hp', hpv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c5.recv.next sg.seq hB5)
    rw [hp] at hp'
    obtain rfl := TcpLayerArrive.ok_inj hp'
    rw [hpv, UScalarTy.Usize_numBits_eq]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> split <;> omega
  obtain ⟨c6', hc6', hcms6, -⟩ := TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_spec iR iM eR eM
    lwB lwE c5 sg bytes (Or.inl h5st) (by rw [h5recv]; exact hrfin) hcms5
    (by rw [h5recv]; exact hwf) (by rw [h5recv]; exact hruns) (by rw [h5recv]; exact hle)
    (by rw [h5recv]; exact env.next_lim) (by rw [h5recv]; exact hedge) hbytes hskip
  rw [hc6] at hc6'
  obtain rfl := TcpLayerArrive.ok_inj hc6'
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
      TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
      c'.ack_delay_ms.val ≤ 200 ∧
      c'.challenge.count.val ≤ c'.challenge.limit.val ∧
      c'.send.window.val ≤ 1073741824 ∧
      c'.send.max_window.val ≤ 1073725440 ∧
      TxChecksumAndMtuOk c' ∧
      CongestionWf c'.congestion c'.cc.cubic ∧
      RingWf (bufLaw laws) c'.send.buffer ∧
      config.send_bytes.val ≤ ((bufLaw laws).view c'.send.buffer.storage).length ∧
      seq.CYCLE.val ≤ c'.send.iss.val ∧ c'.send.iss.val ≤ c'.send.una.val ∧
      c'.send.una.val ≤ c'.send.next.val ∧ c'.send.next.val ≤ c'.send.max.val ∧
      c'.send.max.val < seq.LIMIT.val ∧ c'.send.max.val - c'.send.una.val ≤ 1073741826 ∧
      (RttProofs.config c'.rtt_config).Valid ∧ (RttProofs.tcp c'.rtt).Bounded ∧
      (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
        (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send.buffer.len.val) ∧
        (at'.val < c'.send.una.val → c'.send.buffer.len.val = 0)) ∧
      c'.send.max.val ≤ textStart c' + c'.send.buffer.len.val +
        (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨issFloor, issUna, unaNext, nextMax, maxLimit, flightLimit, w_wn, w_mw, w_ss, -, -, -, hle, -, -, hedge, -, -, -, -, -, -, -, -,
    w_txm, -, oldFin, hroom, -, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  -- the send side, the SACK table, the ACK delay, the challenge count, the congestion
  -- state, the ends and the checksum and MTU state as `arrive_ack_with` left them
  obtain ⟨hv, rowRtt, _⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1
      hroom hle (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at hv
  obtain ⟨e_sk, e_send, e_ad, e_ch, e_cg, e_cc, e_ends, e_tbs, e_tml, rowRttConfig, _, _, _, _, _⟩ := hv
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwin2, -, -⟩ :=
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
    have notFinWait : c.state ≠ .FinWait1 := by rw [hest]; intro h; cases h
    have notClosing : c.state ≠ .Closing := by rw [hest]; intro h; cases h
    have notLast : c.state ≠ .LastAck := by rw [hest]; intro h; cases h
    by_cases finAcked : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) = true
    · exact ((acknowledged finAcked).2.2.2 notFinWait notClosing notLast).2.2.2.2.2.1
    · exact (ordinary (Bool.eq_false_iff.mpr finAcked)).2.2.2.2.2.1
  have finGeometry : ∀ at' : U64, c2.send.fin = conn.Fin.Sent at' →
      (c2.send.una.val ≤ at'.val → at'.val = textStart c2 + c2.send.buffer.len.val) ∧
      (at'.val < c2.send.una.val → c2.send.buffer.len.val = 0) := by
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
        ack_fin_geometry c.send.iss.val c.send.una.val ack.val at'.val c.send.buffer.len.val old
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
  have r_ch : c'.challenge.count.val ≤ c'.challenge.limit.val := by
    rw [e_ch, ch2]; exact hwf.2.2.2.2.2.2.2.2.2.1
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
  have sendSpace : c2.send.max.val ≤ textStart c2 + c2.send.buffer.len.val +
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
  refine ⟨r_sk, r_sb, r_ad, r_ch, r_wn, r_mw, r_tx, r_cg, ?_⟩
  simp only [textStart, e_send, sendCapacity, rowRttConfig, rttConfig, rowRtt]
  exact ⟨ring, hwf.2.2.2.1, (by rw [iss]; exact issFloor), coordinates.1, coordinates.2.1,
    coordinates.2.2.1, (by rw [maxSeq]; exact maxLimit), coordinates.2.2.2, env.rtt_valid, bounded, (by simpa only [textStart] using finGeometry),
    (by simpa only [textStart] using sendSpace)⟩

#print axioms go_slice_slot_rest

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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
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
    c'.state = .Established ∧ c'.agreed = c.agreed ∧
    c'.reset = c.reset ∧ c'.retrans.r1_ms = c.retrans.r1_ms ∧ c'.retrans.r2_ms = c.retrans.r2_ms ∧
    c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
    c'.ends = c.ends ∧ c'.reports = c.reports ∧ c'.generation = c.generation ∧
    ((bufLaw laws).view c'.recv.buffer.storage).length =
      ((bufLaw laws).view c.recv.buffer.storage).length ∧
    (c'.send.fin ≠ conn.Fin.None → c'.owes = true) ∧
    (c'.send.next.val - c'.send.una.val < c'.send.buffer.len.val → c'.owes = true) ∧
    c'.send.una.val ≤ c'.send.next.val ∧ c'.send.next.val ≤ c'.send.max.val ∧
    c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = sg.window ∧
    receiveSettings c' = receiveSettings c ∧
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp
    RcvSyncAt (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt (bufLaw laws) c' inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) ∧
    established inc.agreed (inc.proto ++ [.received x]) = true := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, w_un, w_nm, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    o_os, -, -, -, -, hroom, -, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨c5, c6, -, hk, ⟨hhas5, hwindow5, hsettings5⟩, hx, -, hncl⟩ :=
    goStep_slice_recv hRows hslot hmatch0 env hrecv hseg
    hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hce_back hbytes hdata samp hsamp
  have hk' := hk
  obtain ⟨h5recv, -, -, h5st, h5agr, h5gen, h5ends, -, h5rep, -, -, h5owes, h5reset, h5r1, h5r2,
    h5r2s, h5tso⟩ := hk'
  obtain ⟨-, hrcv, hbuf, hearly, hestL, hpost⟩ := hx
  have hpost' := hpost
  dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at hpost'
  have h6st : c6.state = .Established := by rw [hpost'.1]; exact h5st
  have h6owes : c6.owes = c5.owes := by rw [hpost'.1]
  have h6agr : c6.agreed = c5.agreed := by rw [hpost'.1]
  have h6reset : c6.reset = c5.reset := by rw [hpost'.1]
  have h6retrans : c6.retrans = c5.retrans := by rw [hpost'.1]
  have h6tso : c6.send_cold = c5.send_cold := by rw [hpost'.1]
  have h6ends : c6.ends = c5.ends := by rw [hpost'.1]
  have h6gen : c6.generation = c5.generation := by rw [hpost'.1]
  have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hseg.flags]; exact hurg
  obtain ⟨htext, -, -, -, -, -, hnot, htake⟩ := hpost'
  have h6rep : c6.reports = c5.reports :=
    hnot (by
      rw [TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags) hurg']
      rfl)
  have h6len : ((bufLaw laws).view c6.recv.buffer.storage).length =
      ((bufLaw laws).view c5.recv.buffer.storage).length := by
    dsimp only [TcpLayerTopDataProcText.TakeTextBytesPost] at htake
    exact htake.2.2.1
  obtain ⟨-, -, -, -, -, -, hdef, -, -⟩ := go_slice_row (bufLaw laws) (runsLaw laws)
    (t := c.now.val) hk hpost hurg' hncl (Nat.le_refl _)
  obtain ⟨u, hu, hc'⟩ := hncl (by rw [h6st]; intro hh; cases hh)
  obtain ⟨u', hu', huv⟩ := TcpLayerTopDataFast.conn_unsent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c6
  rw [hu] at hu'; obtain rfl := ok_inj hu'
  have hsend : c'.send = c6.send := by rw [hc']
  have howes : c'.owes = (c6.owes || tailOwes c6 u) := by rw [hc']
  have hsettings6 : receiveSettings c6 = receiveSettings c5 := by
    unfold receiveSettings
    rw [h6rep, htext]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, unaNext, nextMax, -⟩ :=
    go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  refine ⟨fun hr => ?_, by rw [hc']; exact h6st, by rw [hc']; exact h6agr.trans h5agr,
    by rw [hc']; exact h6reset.trans h5reset,
    by rw [hc']; show c6.retrans.r1_ms = _; rw [h6retrans]; exact h5r1,
    by rw [hc']; show c6.retrans.r2_ms = _; rw [h6retrans]; exact h5r2,
    by rw [hc']; show c6.retrans.r2_syn_ms = _; rw [h6retrans]; exact h5r2s,
    by rw [hc']; show c6.send_cold.ts_offset = _; rw [h6tso]; exact h5tso,
    by rw [hc']; exact h6ends.trans h5ends, by rw [hc']; exact h6rep.trans h5rep,
    by rw [hc']; exact h6gen.trans h5gen,
    by rw [hc']; show ((bufLaw laws).view c6.recv.buffer.storage).length = _; rw [h6len, h5recv],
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
    rw [hsend] at hlt
    have hpos : u.val > 0 := by rw [huv]; omega
    simp [hpos]
  · rw [hc']
    exact ⟨hrcv, hbuf, hearly, hestL⟩

#print axioms go_slice_tail_owes_general

open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt) in
open TcpLayerSackInv (boardOf) in
open TcpLayerTopDataRunsMem (boardSeqs) in
/-- The same-ACK projection retains the original unchanged sender facts. -/
theorem go_slice_tail_owes {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hurg : arv.segment.header.flags.urg = false)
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
    c'.state = .Established ∧ c'.agreed = c.agreed ∧
    c'.reset = c.reset ∧ c'.retrans.r1_ms = c.retrans.r1_ms ∧ c'.retrans.r2_ms = c.retrans.r2_ms ∧
    c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
    c'.ends = c.ends ∧ c'.reports = c.reports ∧ c'.generation = c.generation ∧
    ((bufLaw laws).view c'.recv.buffer.storage).length =
      ((bufLaw laws).view c.recv.buffer.storage).length ∧
    (c'.send.fin ≠ conn.Fin.None → c'.owes = true) ∧
    (c'.send.next.val - c'.send.una.val < c'.send.buffer.len.val → c'.owes = true) ∧
    c'.send.una.val ≤ c'.send.next.val ∧ c'.send.next.val ≤ c'.send.max.val ∧
    c'.now = c.now ∧ c'.send.fin = c.send.fin ∧
    c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = sg.window ∧
    c'.send.iss = c.send.iss ∧ c'.send.una = c.send.una ∧
    c'.send.max = c.send.max ∧ c'.send.buffer = c.send.buffer ∧
    c'.rtt = c.rtt ∧
    receiveSettings c' = receiveSettings c ∧
    (c'.send_cold.urgent = c.send_cold.urgent ∧
      c'.send_cold.urgent_active = c.send_cold.urgent_active) ∧
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp
    RcvSyncAt (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt (bufLaw laws) c' inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) ∧
    established inc.agreed (inc.proto ++ [.received x]) = true := by
  obtain ⟨ready, state, agreed, reset, r1, r2, r2syn, tsOffset, ends, reports, generation,
    capacity, finOwes, textOwes, unaNext, nextMax, hasWindow, window, settings, received⟩ :=
    go_slice_tail_owes_general hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun
      hest hrfin hfin hverd hurg hce_back hbytes hdata samp hsamp
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    outstanding, -, -, -, -, room, -, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨-, -, una, -, now, -, -, -, -, -, iss, maxSeq, buffer, fin, rtt, -, urgent, -⟩ :=
    go_slice_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1
      hwf.2.2.2.2.2.2.2.1 room hle (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest hrfin
      hfin hverd hak hbytes hwf.2.2.2.2.2.2.2.2.2.2.1 hwf.2.2.2.2.2.2.2.2.2.2.2.1
      hwf.2.2.2.2.2.2.2.2.2.2.2.2.1 outstanding
  exact ⟨ready, state, agreed, reset, r1, r2, r2syn, tsOffset, ends, reports, generation,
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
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
    (∀ r ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len,
      c'.recv.next.val < r.1) ∧
    (RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' →
      RingWf (bufLaw laws) c'.recv.buffer ∧
      RingWf (bufLaw laws) c'.send.buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv.buffer.storage).length ∧
      config.send_bytes.val ≤ ((bufLaw laws).view c'.send.buffer.storage).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.recv.early.rows).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
      TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
      TcpLayerSackInv.RunsInv (runsLaw laws) c'.recv.early c'.recv.next.val
        (min c'.recv.edge.val
          (c'.recv.next.val +
            (((bufLaw laws).view c'.recv.buffer.storage).length - c'.recv.buffer.len.val))) ∧
      c'.ack_delay_ms.val ≤ 200 ∧
      c'.challenge.count.val ≤ c'.challenge.limit.val ∧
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
          (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send.buffer.len.val) ∧
          (at'.val < c'.send.una.val → c'.send.buffer.len.val = 0)) ∧
        c'.recv.edge.val - c'.recv.next.val ≤
          ((bufLaw laws).view c'.recv.buffer.storage).length - c'.recv.buffer.len.val ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
          c'.generation.val > 0)) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  have w_rb := hwf.2.2.1
  have w_er := hwf.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, w_ss, w_rs, w_cirs, w_in, hle, w_e30,
    w_esh, hedge, -, -, -, -, -, -, o_os, -, -, -, w_fin, hroom, -, w_ex⟩ :=
    hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, -, -, w_gpos⟩ := w_ex
  obtain ⟨c5, c6, -, hk, -, hx, -, hncl⟩ := goStep_slice_recv hRows hslot hmatch0 env hrecv hseg
    hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hce_back hbytes hdata samp hsamp
  obtain ⟨h5recv, -, -, h5st, h5agr, h5gen, -⟩ := hk
  obtain ⟨r_sk, r_sb, r_ad, r_ch, r_wn, r_mw, r_tx, r_cg, ring, capacity,
    issFloor, issUna, unaNext, nextMax, maxLimit, flightLimit, rttConfig, rttBound, finGeometry, -⟩ :=
    go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd
      hbytes
  obtain ⟨-, -, -, -, -, hpost⟩ := hx
  have hroom5 : c5.recv.edge.val - c5.recv.next.val ≤
      ((bufLaw laws).view c5.recv.buffer.storage).length - c5.recv.buffer.len.val := by
    rw [h5recv]; exact hroom
  obtain ⟨b_wf, b_slen, b_elen, b_runs, b_nge, b_nle, b_edge, b_irs, b_fin, b_agr, b_st, b_room,
    b_next_clear, -, -⟩ := TcpLayerTopDataGeneralGoTextBounds.text_open_bounds (bufLaw laws) (runsLaw laws)
      hpost hroom5
  simp only [h5recv] at b_slen b_elen b_nge b_edge b_irs
  have h6st : c6.state = .Established := b_st.trans h5st
  obtain ⟨u, -, hc'⟩ := hncl (by rw [h6st]; intro hh; cases hh)
  have finalState : c'.state = .Established := by rw [hc']; exact h6st
  have e_recv : c'.recv = c6.recv := by rw [hc']
  have e_agr : c'.agreed = c.agreed := by rw [hc']; exact b_agr.trans h5agr
  have e_gen : c'.generation = c.generation := by
    rw [hc']; show c6.generation = c.generation
    rw [← h5gen]; obtain ⟨heq, -⟩ := hpost; rw [heq]
  have hev : c6.recv.edge.val = c.recv.edge.val := by rw [b_edge]
  refine ⟨by rw [e_recv, b_fin, h5recv]; exact hrfin, ?_, fun hm' => ?_⟩
  · rw [e_recv]
    exact TcpLayerTopDataEarlyAbove.above_of_runs b_runs b_next_clear
  refine ⟨by rw [e_recv]; exact b_wf, ring,
    by rw [e_recv, b_slen]; exact w_rb, capacity,
    by rw [e_recv, b_elen]; exact w_er, r_sk, r_sb, by rw [e_recv]; exact b_runs, r_ad, r_ch,
    (fun hh => by rw [finalState] at hh; cases hh), (fun hh => by rw [finalState] at hh; cases hh),
    fun _ => ?_⟩
  refine ⟨issFloor, issUna, unaNext, nextMax, maxLimit, flightLimit, r_wn, r_mw,
    by rw [e_agr]; exact w_ss, by rw [e_agr]; exact w_rs,
    by rw [e_recv, b_irs]; exact w_cirs, by rw [e_recv, b_irs]; omega,
    by rw [e_recv]; exact b_nle, by rw [e_recv]; omega,
    by rw [e_recv, e_agr]; exact Nat.le_trans (by omega) w_esh,
    by rw [e_recv, hev]; exact hedge, rttConfig, rttBound,
    r_tx, r_cg, finGeometry, by rw [e_recv]; exact b_room, hm', by rw [e_gen]; exact w_gpos⟩
#print axioms go_slice_slot_wf

open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoLog (procInc) in
open TcpLayerTopFrame (Fld) in
private theorem same_ack_send_fields {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hft : HasFourTuple c.state) (hack : x.seg.header.ack = (sndState inc.agreed inc.proto).una)
    (t_iss : c'.send.iss = c.send.iss) (t_una : c'.send.una = c.send.una)
    (t_max : c'.send.max = c.send.max) (t_send_buf : c'.send.buffer = c.send.buffer)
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
  have hsame_una := sndState_una_snoc_rx_at_una inc.agreed inc.proto x hack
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
  obtain ⟨hn, halg, hr1, hr2, hu, hk, hrep, htos, hhop, hopen⟩ := hsame
  obtain ⟨ln, lalg, lr2, lu, lk, lrep, ltos, lhop, lopen, _⟩ :=
    TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed tcpEndpointConfig
      (entries inc.log) x m hact hno_syn hmatch.not_ended
  dsimp only [Fld.holds]
  rw [TcpLayerTopDataGeneralGoLog.procInc_entries, ln, lalg, lr2, lu, lk, lrep, ltos, lhop, lopen,
    hn, halg, hr1, hr2, hu, hk, hrep, htos, hhop, hopen]
  exact hmatch.settings_sync

open TcpLayerTopFrame (Fld) in
/-- Every field of `RowMatchesInc` is one of these. -/
private theorem fld_exhaust (f : Fld)
    (h0 : f ≠ .ts_sync) (h1 : f ≠ .ack_timer_unacked) (h2 : f ≠ .snd_sync)
    (h3 : f ≠ .no_pending_obl) (h4 : f ≠ .cong_sync) (h5 : f ≠ .ecn_sync) (h6 : f ≠ .owed_sync)
    (h7 : f ≠ .alive_sync) (h8 : f ≠ .ack_allowance_sync) (h9 : f ≠ .retrans_sync)
    (h10 : f ≠ .karn_sync) (h11 : f ≠ .retrans_timer_ge_lastSend) (h12 : f ≠ .in_names)
    (h13 : f ≠ .pair_eq) (h14 : f ≠ .no_owed_rst) (h15 : f ≠ .not_ended)
    (h16 : f ≠ .not_awaiting_rst) (h17 : f ≠ .not_pending_abort) (h18 : f ≠ .no_abort_call)
    (h19 : f ≠ .sent_le_now) (h20 : f ≠ .rcv_sync) (h21 : f ≠ .recv_buf_bytes)
    (h22 : f ≠ .recv_early_bytes) (h23 : f ≠ .listening_eq) (h24 : f ≠ .agreed_scaling_sync)
    (h25 : f ≠ .fin_called_iff) (h26 : f ≠ .fin_sent_iff) (h27 : f ≠ .phase_eq)
    (h28 : f ≠ .live_sync) (h29 : f ≠ .early_above_next) (h30 : f ≠ .state_sync)
    (h31 : f ≠ .rx_ack_window_sync) (h32 : f ≠ .rx_urgent_sync) (h33 : f ≠ .rx_urgent_floor)
    (h34 : f ≠ .sent_before) (h35 : f ≠ .written_eq) (h36 : f ≠ .send_buf_bytes)
    (h37 : f ≠ .listen_sync) (h38 : f ≠ .syn_sent_syns) (h39 : f ≠ .syn_recv_passive)
    (h40 : f ≠ .syn_recv_reopened) (h41 : f ≠ .syn_recv_not_resumed)
    (h42 : f ≠ .syn_recv_listen_carried) (h43 : f ≠ .fin_in_closing)
    (h44 : f ≠ .syn_unacked_no_text) (h45 : f ≠ .syn_ack_peer_sync) (h46 : f ≠ .tw_una_max)
    (h47 : f ≠ .unsent_syn_no_syns) (h48 : f ≠ .ecn_setup_syn_ack)
    (h49 : f ≠ .syn_probe_unanswered) (h50 : f ≠ .receive_mss_ok) (h51 : f ≠ .path_room)
    (h52 : f ≠ .our_syns_ws) (h53 : f ≠ .agreed_sync) (h54 : f ≠ .rto_sync)
    (h55 : f ≠ .settings_sync) (h56 : f ≠ .urgent_sync) : False := by
  cases f <;> contradiction

open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoLog (procInc) in
open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt) in
open TcpLayerSackInv (boardOf) in
open TcpLayerTopDataRunsMem (boardSeqs) in
open TcpLayerTopFrame (Fld) in
/-- The fields of `RowMatchesInc` that `take_general_go_slice` proves for the
processed row of the same-ACK slice, against the record's log with the
arrival appended: every field except `ts_sync`, `ack_timer_unacked` and
`snd_sync` (`goStep_slice_procRowOk` proves them), `no_pending_obl` (the
step's endpoint rules give it) and the eight it names
(`cong_sync`, `ecn_sync`, `owed_sync`, `alive_sync`, `ack_allowance_sync`,
`retrans_sync`, `karn_sync`, `retrans_timer_ge_lastSend`). The premises are
`take_general_go_slice`'s. -/
theorem go_slice_match_fields {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key s cs l)
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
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
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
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
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
    (hinc' : inc' = procInc inc [Entry.received x m])
    (hl' : l' = l ++ [procEv (slotRecordId at_ c) inc.pair x m]) :
    ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f ≠ .no_pending_obl → f ≠ .cong_sync → f ≠ .ecn_sync → f ≠ .owed_sync →
      f ≠ .alive_sync → f ≠ .ack_allowance_sync → f ≠ .retrans_sync → f ≠ .karn_sync →
      f ≠ .retrans_timer_ge_lastSend →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  obtain ⟨-, t_st, t_agr, -, -, -, -, -, t_ends, -, t_gen, -,
    -, -, t_un, t_nm, t_now, t_fin_eq, t_has, t_window, t_iss, t_una, t_max, t_send_buf,
    t_rtt, t_settings, t_urg, t_rcv, t_buf, t_early, t_est⟩ :=
    go_slice_tail_owes (config := config) (key := key)
    hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hak
    hurg hce_back hbytes hdata samp hsamp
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
    rw [hmatch0.phase_eq]; unfold rowPhase; rw [hest]
  have hact : x.d.action = .process := by rw [hx]; rfl
  have haccept : x.d.verdict = .accept := by rw [hx]; exact hverd
  have hno_syn : x.seg.header.flags.syn = false := by rw [hx]; exact hsyn
  have hsame_una := sndState_una_snoc_rx_at_una inc.agreed inc.proto x
    (by rw [hx, env.snd_una]; exact hak)
  obtain ⟨-, hpeer_syns, hcrossing, hours, hfin_seq, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
  obtain ⟨-, -, -, -, -, -, -, -, -, hlistening, hclose_call, habort_call⟩ :=
    TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed tcpEndpointConfig
      (entries inc.log) x m hact hno_syn hmatch0.not_ended
  obtain ⟨hended, hawaiting, habort, howed⟩ :=
    TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed inc.proto x
      hact haccept hphase hmatch0.not_ended
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hsyn_acked : c'.send.una ≠ c'.send.iss := by
    intro he
    rw [t_una, t_iss] at he
    rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 he with hs | hs | hs | hs <;>
      rw [hest] at hs <;> cases hs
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
    unfold phase
    rw [t_est]
    rfl
  have hnss : c.state ≠ .SynSent := by rw [hest]; intro impossible; cases impossible
  have urgentKept : c'.recv.irs = c.recv.irs ∧ c'.recv.urgent = c.recv.urgent ∧
      c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by
    obtain ⟨preText, text, _, stage, _, textFacts, _, tail⟩ :=
      goStep_slice_recv hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun
        hest hrfin hfin hverd hce_back hbytes hdata samp hsamp
    obtain ⟨_, _, _, _, _, post⟩ := textFacts
    have stateText : text.state = .Established := by
      rw [post.1]
      exact stage.2.2.2.1
    obtain ⟨unsent, _, rowEq⟩ := tail (by rw [stateText]; intro impossible; cases impossible)
    have mask : (sg.flags &&& arrive.URG) = 0#u8 :=
      TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags)
        (by rw [← hseg.flags]; exact hurg)
    dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at post
    obtain ⟨shape, pointer, _, _, signaled, _, _, _⟩ := post
    have pointerEq : text.recv.urgent = preText.recv.urgent := by
      apply UScalar.eq_of_val_eq
      simpa only [mask, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] using pointer
    have signaledEq : text.recv_cold.urgent_signaled = preText.recv_cold.urgent_signaled := by
      simpa only [mask, bne_self_eq_false, Bool.false_and, Bool.false_or] using signaled
    rw [rowEq]
    refine ⟨?_, ?_, ?_⟩
    · change text.recv.irs = c.recv.irs
      rw [shape, stage.1]
    · change text.recv.urgent = c.recv.urgent
      rw [pointerEq, stage.1]
    · change text.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled
      rw [signaledEq, stage.2.1]
  have urgentObserver : rcvUpOffset inc'.agreed inc'.proto = rcvUpOffset inc.agreed inc.proto := by
    have noPeerFin : (peerFinSeq inc.agreed inc.proto).isNone = true := by
      obtain ⟨_, _, _, _, _, finSync, _⟩ := hmatch0.rcv_sync hft hnss
      rw [hrfin] at finSync
      cases fin : peerFinSeq inc.agreed inc.proto with
      | none => rfl
      | some seq => rw [fin] at finSync; cases finSync
    have noUrgFlag : x.seg.header.flags.urg = false := by rw [hx]; exact hurg
    have noUrgent : rxUrgentOffset inc.agreed inc.proto x = none := by
      simp only [rxUrgentOffset, rxUrgent, noUrgFlag, Bool.false_eq_true, ↓reduceIte]
    rw [hagreed, hproto,
      TcpLayerTopDataProcRfc.rcvUpOffset_snoc_process_open inc.agreed inc.proto x hact
        (by rw [hx]; exact t_est) noPeerFin, noUrgent]
  have h_rx_urgent_sync : Fld.rx_urgent_sync.holds (bufLaw laws) (runsLaw laws)
      l' (slotRecordId at_ c') c' inc' := by
    intro _ _ _
    dsimp only
    rw [urgentObserver, hdelivered, urgentKept.1, urgentKept.2.1, urgentKept.2.2]
    exact hmatch0.rx_urgent_sync hft hnss hrfin
  have h_rx_urgent_floor : Fld.rx_urgent_floor.holds (bufLaw laws) (runsLaw laws)
      l' (slotRecordId at_ c') c' inc' := by
    intro _ _ _
    rw [urgentObserver, hdelivered, urgentKept.1, urgentKept.2.1, urgentKept.2.2]
    exact hmatch0.rx_urgent_floor hft hnss hrfin
  obtain ⟨h_no_recv_fin, h_early_above, h_slot_wf⟩ :=
    go_slice_slot_wf (config := config) (key := key) hRows hslot hmatch0 env
    hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hce_back hbytes hdata
    samp hsamp l' inc'
  have hsend_fields := same_ack_send_fields (l' := l') (nm' := slotRecordId at_ c')
    (x := x) (m := m) hmatch0 hft (by rw [hx, env.snd_una]; exact hak)
    t_iss t_una t_max t_send_buf t_fin_eq
  have hagreed_rto := same_ack_agreed_rto_fields (l' := l') (nm' := slotRecordId at_ c')
    (m := m) hmatch0 hft (by rw [hest]; intro h; cases h) hest_old hno_syn t_agr t_ends t_rtt
  intro f hts hack_timer hsnd hobl hcong_f hecn_f howed_f halive_f hallow_f hretrans_f hkarn_f hrtimer_f
  by_cases hn : f = .in_names
  · subst f
    change slotRecordId at_ c' ∈ names (toHostLog l')
    have hid : slotRecordId at_ c' = slotRecordId at_ c := by
      unfold slotRecordId
      rw [t_gen]
    rw [hid, hl', toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
    exact Or.inl hmatch0.in_names
  by_cases hp : f = .pair_eq
  · subst f
    change HasFourTuple c'.state → endsToPair c'.ends = inc'.pair
    intro _
    rw [t_ends, hinc']
    exact hmatch0.pair_eq hft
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
  by_cases ht : f = .sent_le_now
  · subst f
    change ∀ t, c'.now.val ≤ t → bytesSent inc'.proto t = bytesSent inc'.proto c'.now.val
    intro t ht
    rw [hproto, t_now, TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx,
      TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
    exact hmatch0.sent_le_now t (by rwa [t_now] at ht)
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
    rw [hentries, hlistening, hmatch0.listening_eq, hest, t_st]
  by_cases hg : f = .agreed_scaling_sync
  · subst f
    change HasFourTuple c'.state → c'.state ≠ .SynSent →
      (c'.agreed.scaling = conn.Scaling.On ↔
        (TcpProtoSpec.peerSyns inc'.proto).any (fun s => !s.wsValues.isEmpty) = true)
    intro _ _
    rw [t_agr, hproto, hpeer_syns]
    exact hmatch0.agreed_scaling_sync hft (by rw [hest]; intro h; cases h)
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
  by_cases hv : f = .live_sync
  · subst f
    change HasFourTuple c'.state →
      connectionLive inc'.agreed (entries inc'.log) inc'.start.isReopened = true ∧
        (c'.state = .SynSent → listens inc'.log = false)
    intro _
    refine ⟨?_, fun h => by rw [t_st] at h; cases h⟩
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
    have hnss : c.state ≠ .SynSent := by rw [hest]; intro h; cases h
    obtain ⟨-, -, -, -, -, hpeer, -⟩ := hmatch0.rcv_sync hft hnss
    obtain ⟨-, -, -, -, -, hpeer_new, -⟩ := t_rcv
    rw [hrfin] at hpeer
    rw [h_no_recv_fin, ← hx] at hpeer_new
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
    rw [hest] at hlast_old hfin_acked_old
    rw [hproto, hagreed, t_st]
    refine ⟨?_, ?_, hlast.trans hlast_old, ?_⟩
    · rw [hwait, hpeer]
      simp
    · rw [hclosing, hpeer]
      simp
    · rw [hfin_acked, hsame_una]
      exact hfin_acked_old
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
    cases state
  by_cases hsyn_sent : f = .syn_sent_syns
  · subst f
    intro state
    rw [t_st] at state
    cases state
  by_cases hpassive : f = .syn_recv_passive
  · subst f
    intro state
    rw [t_st] at state
    cases state
  by_cases hreopened : f = .syn_recv_reopened
  · subst f
    intro state
    rw [t_st] at state
    cases state
  by_cases hresumed : f = .syn_recv_not_resumed
  · subst f
    intro state
    rw [t_st] at state
    cases state
  by_cases hcarried : f = .syn_recv_listen_carried
  · subst f
    intro state
    rw [t_st] at state
    cases state
  by_cases hfin_closing : f = .fin_in_closing
  · subst f
    intro state
    rw [t_st] at state
    rcases state with impossible | impossible | impossible | impossible | impossible <;> cases impossible
  by_cases hsyn_text : f = .syn_unacked_no_text
  · subst f
    intro _ _ state
    rw [t_st] at state
    cases state
  by_cases hsyn_peer : f = .syn_ack_peer_sync
  · subst f
    intro _ state _
    rw [t_st] at state
    rcases state with impossible | impossible <;> cases impossible
  by_cases htw : f = .tw_una_max
  · subst f
    intro state
    rw [t_st] at state
    cases state
  by_cases hno_syns : f = .unsent_syn_no_syns
  · subst f
    exact fun _ h => (hmax_ne_iss h).elim
  by_cases hecn_syn : f = .ecn_setup_syn_ack
  · subst f
    exact fun _ _ h => (hsyn_acked h).elim
  by_cases hsyn_probe : f = .syn_probe_unanswered
  · subst f
    exact fun _ h => (hsyn_acked h).elim
  by_cases hmss : f = .receive_mss_ok
  · subst f
    dsimp only [Fld.holds]
    intro _
    rw [t_agr]
    exact hmatch0.receive_mss_ok hft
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
  exact (fld_exhaust f hts hack_timer hsnd hobl hcong_f hecn_f howed_f halive_f hallow_f
    hretrans_f hkarn_f hrtimer_f hn hp hr he hw ha hc ht hs hb hy hl hg hfc hfs hph hv hba hst
    hwin hus huf hsent hwritten hbytes hlisten hsyn_sent hpassive hreopened hresumed hcarried
    hfin_closing hsyn_text hsyn_peer htw hno_syns hecn_syn hsyn_probe hmss hroom hsyn_ws hag hrt
    hset hsend_urgent).elim

#print axioms go_slice_match_fields

open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoLog (procInc) in
open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt) in
open TcpLayerSackInv (boardOf) in
open TcpLayerTopDataRunsMem (boardSeqs) in
open TcpLayerTopFrame (Fld) in
/-- The same-ACK slice of `GoStep` from the host's take call. The host
`s` meets `TcpTopRel`; `Tcp.take_general` runs on octets `bytes` that decode
to `sg` and select the ESTABLISHED row `c` in slot `at_`, and
`arrive_open_with` runs `arrive_open_general_with` with SACK blocks `sack`,
`sack_len` and CE mark `ce'` (`hroute`: the SACK/CE branch, `route_general`,
or the header-prediction fall-through of a same-ACK segment without text,
`route_same_ack_pure`; `take_general_go_row`'s premises); the arrival's
segment is the one
`decode_received_rfc_with_options` names (`takeSeg`); the segment carries
<ACK> but no RST, SYN, FIN or URG, is accepted, acknowledges SND.UNA, and
`arrive_ack_with` answered `Go`. Then the call answers `.Row at_` with the
host whose slot `at_` holds the processed row `c'`, and that host meets
`TcpTopRel` against the log with the arrival appended, the step on time.
What the take path does not furnish is named: the reading of the datagram
(`hb`), the pair's network, ports and IP facts, the RTT sample, the ACK
timing of the old log (`hfresh`), and every clause of `ProcRowOk` that
`goStep_slice_procRowOk` takes as a premise but those proved here: the five
the run gives (`go_slice_tail_owes`: the Ready transport, the persist half of
`zwp_armed`, `fin_queued_progress`, `fin_queued_ready`, `unsent_progress`),
`owed_conn_replies` (an accepted segment processed in a synchronized phase
demands no reply, so `DueInv`'s clause for the old row carries over), and
`pre_sync_clean`, `receive_shift_sync`, `live_no_reset`,
`pending_reset_tracked`, `retrans_limits_wf`, `ts_offset_sync`,
`live_no_close_report`, `rx_shift_eq` and `gen_mono` (the row stays
ESTABLISHED with the old agreement, reset owed, retransmission limits,
timestamp offset, ends, reports, generation and receive buffer storage, and
the arrival is the record's own event, so `RowsInv`'s clauses for the old row
hold), and `slot_wf` (`go_slice_slot_wf`: the text stage's receive bounds,
the old row's send sequence numbers and the send side `arrive_ack_with`
left) and `cold_mask_sound` (`go_slice_cold_mask_sound`). The
premises are stated for the host's clock after the call (`c.now`) and its
reports bit. -/
theorem take_general_go_slice {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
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
    (hfar : ((c.now = seq.FAR) && c.reopen.tw_at_far) = false)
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
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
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
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true)
    -- the record's new last log
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
    (hinc' : inc' = procInc inc [Entry.received x m])
    (hl' : l' = l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f ≠ .in_names → f ≠ .pair_eq → f ≠ .no_pending_obl → f ≠ .no_owed_rst →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_abort_call →
      f ≠ .sent_le_now → f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes →
      f ≠ .listening_eq → f ≠ .agreed_scaling_sync → f ≠ .fin_called_iff → f ≠ .fin_sent_iff →
      f ≠ .phase_eq → f ≠ .live_sync →
      f ≠ .early_above_next → f ≠ .state_sync →
      f ≠ .rx_ack_window_sync → f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor →
      f ≠ .sent_before → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max →
      f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack → f ≠ .syn_probe_unanswered →
      f ≠ .receive_mss_ok → f ≠ .path_room → f ≠ .our_syns_ws →
      f ≠ .agreed_sync → f ≠ .rto_sync →
      f ≠ .settings_sync → f ≠ .urgent_sync →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc') :
    ∃ rows',
      let s' : Tcp M Bf Rn Rw Ow := { s with
        clock := c.now
        rows := rows'
        reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let es := [procEv (slotRecordId at_ c) inc.pair x m]
      Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, s') ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' at_ = ok (some c') ∧
      TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r l es t t ∧
      (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  obtain ⟨rows', htake, hcnt, hat, hother⟩ :=
    take_general_go_row mem laws s netR bytes sy ce now hdec hsg hign hfind hslot hest hnow hquiet
      hfar hroute hrun
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  -- the processed row's cold mask is sound (`go_slice_cold_mask_sound`)
  have h_cold_mask_sound : ColdMaskSound c' := by
    have hft : HasFourTuple c.state := by rw [hest]; trivial
    have hwf := hRows.slot_wf at_ c hslot
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -⟩ :=
      hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    exact go_slice_cold_mask_sound (bufLaw laws) (runsLaw laws) env hwf.1
      hwf.2.2.2.2.2.2.2.1 hle (by omega) hseg hrst hsyn hack hgo hrun hest hrfin hverd hbytes
  -- the end of the `Go` tail leaves `owes` set for a queued or sent FIN and for
  -- octets past SND.NXT: the four progress clauses of `ProcRowOk`
  obtain ⟨hready, t_st, t_agr, t_reset, t_r1, t_r2, t_r2s, t_tso, t_ends, t_rep, t_gen, t_slen,
    t_fin, t_len, t_un, t_nm, t_now, t_fin_eq, t_has, t_window, t_iss, t_una, t_max, t_send_buf,
    t_rtt, t_settings, t_urg, t_rcv, t_buf, t_early, t_est⟩ :=
    go_slice_tail_owes (config := config) (key := key)
    hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hak
    hurg hce_back hbytes hdata samp hsamp
  have hclk_t : (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val := by
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max now.val ((tcpHostForm config.receive_bytes key).latest l) = max now.val s.clock.val
    rw [hlat]
  have hnow_t : c.now.val = (tcpHostForm config.receive_bytes key).clock l now := by
    rw [hclk_t]; exact hnow
  let s' : Tcp M Bf Rn Rw Ow := { s with
    clock := c.now
    rows := rows'
    reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
    advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
  obtain ⟨c5, c6, -, -, hearly, -, hnp, himp⟩ := goStep_slice_take (s' := s') hrel hR hRows hslot hcs_nm
    hmatch0 env hnow_t hrecv0 hdec hsg rfl hrep0 hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin
    hverd hurg hak hce_back hnet m hlocal hret samp hsamp hfits hfresh
  have hx6 : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.recv.early.rows) c6.recv.early.len)) samp := by
    rw [hx, hearly]
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    rw [hinc', TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hagreed : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rw [hest]
  have hact : x.d.action = .process := by rw [hx]; rfl
  have haccept : x.d.verdict = .accept := by rw [hx]; exact hverd
  have hno_syn : x.seg.header.flags.syn = false := by rw [hx]; exact hsyn
  obtain ⟨-, -, -, howed⟩ :=
    TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed inc.proto x
      hact haccept hphase hmatch0.not_ended
  have hnp' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened := by
    rw [hinc', hx6]
    exact hnp
  have h_owed_conn_replies : TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] →
      RowReadyOrDeferred c' := by
    intro hne
    apply hready
    have hact : ActiveRowInc mem laws s cs l at_ c inc :=
      ⟨hslot, (by rw [hest]; intro hh; cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
    apply hDue.owed_conn_replies at_ c inc hact
    rwa [hproto, hagreed, howed] at hne
  -- the processed row is ESTABLISHED with the old agreement: `pre_sync_clean` holds
  -- vacuously and `receive_shift_sync` is the old row's
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hsyn_acked : c'.send.una ≠ c'.send.iss := by
    intro he
    rw [t_una, t_iss] at he
    rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 he with hs | hs | hs | hs <;>
      rw [hest] at hs <;> cases hs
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
  have h_pre_sync_clean : (c'.state = .Closed →
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .Listen →
        c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
        c'.recv.buffer.len = 0#usize ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .SynSent →
        c'.recv.fin = false ∧ c'.recv.buffer.len = 0#usize ∧
        c'.send.max.val ≤ c'.send.iss.val + 1 ∧
        c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        c'.recv.early.len = 0#usize) := by
    rw [t_st]
    exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun hh => by cases hh)⟩
  have h_receive_shift_sync : HasFourTuple c'.state →
      c'.agreed.receive_shift.val =
        (match c'.state, c'.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0) := by
    intro _
    have h0 := hRows.receive_shift_sync at_ c hslot hft
    rw [t_st, t_agr]
    rw [hest] at h0
    exact h0
  -- the reset owed, the retransmission limits, the timestamp offset and the ends are the
  -- old row's: `live_no_reset`, `pending_reset_tracked`, `retrans_limits_wf` and
  -- `ts_offset_sync` are its clauses
  have hncl0 : c.state ≠ .Closed := by rw [hest]; intro hh; cases hh
  have hreset0 := hRows.live_no_reset at_ c hslot hncl0
  have h_live_no_reset : c'.state ≠ .Closed → c'.reset = conn.Reset.None :=
    fun _ => t_reset.trans hreset0
  have h_pending_reset_tracked : c'.reset ≠ conn.Reset.None → c'.owes = true :=
    fun hne => absurd (t_reset.trans hreset0) hne
  have h_retrans_limits_wf : c'.retrans.r1_ms = 3000#u64 ∧ c'.retrans.r2_syn_ms = 180000#u64 ∧
      (c'.retrans.r2_ms = seq.FAR ∨ 3000 < c'.retrans.r2_ms.val) := by
    rw [t_r1, t_r2, t_r2s]; exact hRows.retrans_limits_wf at_ c hslot
  have h_ts_offset_sync : HasFourTuple c'.state →
      let net := match c'.ends.network with
        | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
        | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
      c'.send_cold.ts_offset.val =
        (tcpTsOffset key net (UInt16.ofNat c'.ends.local_port.val)
          (UInt16.ofNat c'.ends.remote_port.val)) % 4294967296 := by
    intro _
    rw [t_tso, t_ends]
    exact hRows.ts_offset_sync at_ c hslot hft
  -- the reports and the receive buffer's storage are the old row's:
  -- `live_no_close_report` and `rx_shift_eq` are its clauses
  have h_live_no_close_report : c'.state ≠ .Closed → c'.reports.close = conn.CloseReport.None :=
    fun _ => by rw [t_rep]; exact hRows.live_no_close_report at_ c hslot hncl0
  have h_rx_shift_eq : tcpShiftFor ((bufLaw laws).view c'.recv.buffer.storage).length =
      tcpShiftFor config.receive_bytes.val := by
    rw [t_slen]; exact hRows.rx_shift_eq at_ c hslot
  -- `gen_mono`: the arrival is the record's own event, at the row's generation
  have h_gen_mono : ∀ g, tcpNameId { row := at_, generation := g } ∈ names (toHostLog l') →
      g.val ≤ c'.generation.val := by
    intro g hg
    rw [t_gen]
    rw [hl', toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append] at hg
    rcases hg with hg | hg
    · exact hRows.gen_mono at_ c g hslot hg
    · have heq : tcpNameId { row := at_, generation := g } = slotRecordId at_ c := by
        simpa [procEv, toHostLog, names] using hg
      have hg' := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
      simp only at hg'
      rw [hg']
  -- `slot_wf`: the receive side from the text stage's certificate, the send side,
  -- RTT state, agreement and generation the old row's (`go_slice_slot_wf`)
  obtain ⟨-, -, h_slot_wf⟩ :=
    go_slice_slot_wf (config := config) (key := key) hRows hslot hmatch0 env
    hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hce_back hbytes hdata
    samp hsamp l' inc'
  have hagreed_rto := same_ack_agreed_rto_fields (l' := l') (nm' := slotRecordId at_ c')
    (m := m) hmatch0 hft (by rw [hest]; intro h; cases h) hest_old hno_syn t_agr t_ends t_rtt
  have hmatch_fields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    intro f hts hack_timer hsnd
    by_cases ho : f = .no_pending_obl
    · subst f
      change NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened
      exact hnp'
    by_cases hopen : f = .cong_sync ∨ f = .ecn_sync ∨ f = .owed_sync ∨ f = .alive_sync ∨
        f = .ack_allowance_sync ∨ f = .retrans_sync ∨ f = .karn_sync ∨
        f = .retrans_timer_ge_lastSend
    · rcases hopen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (apply hfields <;> intro hcontra <;> cases hcontra)
    simp only [not_or] at hopen
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hopen
    exact go_slice_match_fields hRows hdec hsg hslot hest hgo hrun hmatch0 env harv hdisc hce hrst
      hsyn hack hrfin hfin hverd hurg hak hce_back m samp hsamp hx hinc' hl' f hts hack_timer hsnd
      ho h1 h2 h3 h4 h5 h6 h7 h8
  have timerWf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, recvLe, -, -, recvLimit, -, -, oldRtoFloor, oldRtoCap, -, -,
    -, -, -, -, -, recvRoom, -⟩ := timerWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have active : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rw [hest]; intro closed; cases closed), (by rw [hcs_nm]; simp), hmatch0⟩
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h | h | h | h <;> rw [hest] at h <;> cases h
  have rtoRange := go_slice_rto_range (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
    timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    hest hrfin hfin hverd hbytes oldSynAcked (hNB.rtt_min_floor at_ c hslot).2 oldRtoFloor oldRtoCap
  obtain ⟨persist, persistWake, timeWait, farFlag, state, nowEq, configEq⟩ :=
    go_slice_persist_wake (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
      hest hrfin hfin hverd hbytes s.clock (hNB.persist_at_una at_ c inc active)
  have persistFloor : c'.timers.persist ≠ seq.FAR →
      ∃ t, t ≤ c'.now.val ∧ min (t + 1) seq.FAR.val ≤ c'.timers.persist.val := by
    intro finite
    have kept := persist.resolve_right finite
    have oldFinite : c.timers.persist ≠ seq.FAR := fun far => finite (kept.trans far)
    obtain ⟨t, before, floor⟩ := hNB.persist_floor at_ c inc active oldFinite
    exact ⟨t, by rw [nowEq]; exact before, by rw [kept]; exact floor⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sendSpace⟩ :=
    go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  have hok : ProcRowOk mem laws config key s' l' at_ c' inc' :=
    goStep_slice_procRowOk (s' := s') hR hRows hNB hDue hslot hcs_nm hmatch0 env hrecv0 hdec hsg
      rfl hrep0 hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hak hce_back samp hsamp m
      hx hinc' hl' hmatch_fields h_gen_mono h_cold_mask_sound h_live_no_reset h_live_no_close_report
      h_rx_shift_eq h_retrans_limits_wf h_ts_offset_sync h_receive_shift_sync h_pre_sync_clean
      rtoRange ⟨persistFloor, persistWake, (fun tw => by rw [state] at tw; cases tw),
        (by rw [configEq]; exact hNB.rtt_min_floor at_ c hslot)⟩
      sendSpace h_slot_wf h_owed_conn_replies (by show s.clock.val ≤ c.now.val; omega)
      (by show c.now.val ≤ c.now.val; exact Nat.le_refl _) hready
      (fun _ _ hlen he => Or.inl (Or.inl (t_len (by rw [he]; omega))))
      (fun hq => Or.inl (Or.inl (t_fin (by rw [hq]; intro hh; cases hh))))
      (fun hq _ _ => Or.inl (t_fin (by rw [hq]; intro hh; cases hh)))
      (fun _ _ hlen he => Or.inl (Or.inl (t_len (by
        have e : c'.send.una.val = c'.send.max.val := by rw [he]
        omega))))
      h_pending_reset_tracked (fun h => False.elim (h hnp'))
  subst hx6 hinc' hl'
  have hout := himp hok
  -- The row produced no new negative advice.
  have hadv : s'.advice_owed = s.advice_owed := by
    show (s.advice_owed || c.retrans.negative_advice_owed) = s.advice_owed
    cases hs : s.advice_owed
    · rw [hrel.host_queue.advice_owed_sound hs at_ c hslot]; rfl
    · rfl
  obtain ⟨related, stamped, onTime⟩ :=
    arrive_process_step_rel_of_out (s' := s') hrel hR hRows hNB hDue hslot
      (by rw [hest]; trivial) hcs_nm hmatch0 hb hout (by show c.now.val = _; exact hnow)
      rfl rfl rfl rfl rfl rfl hadv rfl rfl hcnt hother hat
  exact ⟨rows', htake, hat, related, stamped, onTime, hagreed_rto.2.2⟩

#print axioms take_general_go_slice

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
    (hfar : ((c.now = seq.FAR) && c.reopen.tw_at_far) = false)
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
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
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
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true)
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m))) :
    ∃ rows' c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.recv.early = c6.recv.early ∧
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
      ProcRowOk mem laws config key s' l' at_ c' inc' →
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
  have hnd : discardsSyn arv = false := by
    cases h0 : discardsSyn arv
    · rfl
    · rw [h0] at hdisc; cases hdisc
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    TcpLayerTopDataArrivePrep.targetsRow_dispatch_tcb hR hactive (by rw [hest]; trivial) arv hnd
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
    hest hrfin hfin hverd hurgp hak hce_back hbytes hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch hfresh
  have hx6 : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.recv.early.rows) c6.recv.early.len)) samp := by
    rw [hx, hearly]
  rw [← hx6] at hout
  refine ⟨rows', c5, c6, h6, hk, hearly, ?_⟩
  intro optUrg es rest inc' l' st r t hok
  have actual := hout.2.2 hok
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
