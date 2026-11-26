import TcpLayerTopDataGeneralGo
import TcpLayerTopDataGeneralRowWith

/-! # The same-ACK slice from the host's take call (`TcpLayerTopDataGeneralGoHost`)

`take_general_go_row`: `Tcp.take_general` on octets that decode
(`decode_received`, `seg_of`), are not an ignored SYN, and select the
ESTABLISHED row `c` in slot `at_` (`find_for`), where the row is at the call's
clock and no timer of it is due, and where `arrive_open_with` takes its
general branch (SACK blocks with <ACK> on a SACK row, or CE on an ECN row):
the host steps the clock, `tick_row_for_take` leaves the row as it is,
`arrive_row_with` hands it to `arrive_open_with`, which runs
`arrive_open_general_with` with the decoded SACK blocks; its row `c'` is
written back to slot `at_` and the host owes reports when `c'` does.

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
(`hsel`: SACK blocks with <ACK> on a SACK row, or CE on an ECN row) and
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
    (hsel : (((match c.agreed.sack with | .On => true | .Off => false) &&
            decide (decoded.options.sack_len > 0#u8) &&
            ((sg.flags &&& arrive.ACK) != 0#u8)) ||
          (ce && (match c.agreed.ecn with | .On => true | .Off => false))) = true)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes decoded.options.sack
      decoded.options.sack_len ce = ok (arrive.Reply.None, c')) :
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
  have hstw : c.state ≠ .TimeWait := by rw [hest]; intro h; cases h
  have hrw : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c s.key decoded sg bytes netR
      decoded.fields.source_port decoded.fields.destination_port ce c.now =
        ok (arrive.Reply.None, c') := by
    rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec _ _ _ _ c c s.key decoded sg bytes
      netR _ _ ce c.now ends hrt (Or.inr (Or.inl hest)) hends,
      TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec _ _ _ _ c decoded sg bytes ends ce
        c.now hstw]
    rw [hrun]
    exact ite_eq_left_of_eq_true _ _ (eq_true hsel)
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

end TcpLayerTopDataGeneralGoHost
