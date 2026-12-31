import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.TakeGeneral.RowQuiet
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.NoKeyTactic

/-! # The general path on an open row

`take_general_open_row`: `TcpEffect.takeGeneral` on octets that decode (`decode_received`,
`seg_of`), are not an ignored SYN, and select a row `c` in ESTABLISHED, FIN-WAIT-1,
FIN-WAIT-2 or CLOSE-WAIT (`find_for`) with no timer due at the stepped clock: the tick
moves the row's clock up to the host's when it is behind (`tick_row_for_take_stepped`),
`arrive_row_with_mtu` runs on that row, and the row it answers is written back to the slot. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerGeneralTake

variable {M Bf Rn Rw Ow : Type}


/-- `tick_row_for_take` on a live row that is not CLOSED, with no timer due at `now1`:
the row is written back with its clock moved up to `now1` when behind it, and the
host owes reports and negative advice when the row does. -/
theorem tick_row_for_take_stepped
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (notClosed : row.state ≠ .Closed)
    (hquiet : ¬ (row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val))
    (hfar : ¬ (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) :
    ∃ rows2, Tcp.tick_row_for_take mem s at_ now1 =
        ok (false, { s with
          rows := rows2
          reports_owed := s.reports_owed || row.reports.pending
          advice_owed := s.advice_owed || row.retrans.negative_advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows2 =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 at_ =
        ok (some { row with now := if now1 > row.now then now1 else row.now }) ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  obtain ⟨o, back, hrow_r, hmut_r⟩ := laws.rows.1 s.rows at_
  rw [hrow] at hrow_r; obtain rfl := Library.ok_inj hrow_r
  obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows at_ row back hmut_r { row with now := if now1 > row.now then now1 else row.now }
  have run := TcpLayerTickRowForTake.tickRun_quiet mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 hquiet hfar
  refine ⟨back (some { row with now := if now1 > row.now then now1 else row.now }), ?_, hcnt, by rw [hread at_]; simp, fun j hj => by
    rw [hread j]; simp [hj]⟩
  rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s at_ now1 row _ back hmut_r run]
  have closed : TcpLayerTickRowForTake.stateClosed row.incarnation.state = false := by
    have : row.incarnation.state ≠ .Closed := notClosed
    cases h : row.incarnation.state <;> first | rfl | exact (this h).elim
  unfold TcpLayerTickRowForTake.raiseFlags
  simp only [closed, Bool.or_comm]

/-- `TcpEffect.takeGeneral` on octets that decode to `sg`, are not an ignored SYN and select
the row `c` in ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 or CLOSE-WAIT in slot `at_`, with its
no timer due at the stepped clock: `arrive_row_with_mtu` runs on `c` with its clock moved up
to the stepped clock when behind it, and the row `c'` it answers with no reply is written back to slot `at_`;
every other slot is kept, and the host owes reports when `c` or `c'` does and negative
advice when `c` does. -/
theorem take_general_open_row {mtu : U32}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (netR : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (traffic : U8) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c' : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hopen : TcpLayerTopAssembly.IsOpenDataState c.state)
    (hquiet : ¬ (c.timers.wake.val ≤ (TcpLayerStepClock.effNow s now).val ∧
      c.timers.wake.val < seq.FAR.val))
    (hfar : ¬ (TcpLayerStepClock.effNow s now = seq.FAR ∧ c.incarnation.tw_at_far = true))
    (hrw : arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { c with now := if TcpLayerStepClock.effNow s now > c.now then TcpLayerStepClock.effNow s now else c.now } s.key s.micros
      decoded sg bytes netR decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic)
      (TcpEffect.rowSynOffer { c with now := if TcpLayerStepClock.effNow s now > c.now then TcpLayerStepClock.effNow s now else c.now } sg)
      (TcpLayerStepClock.effNow s now) mtu = ok (.None, c')) :
    ∃ rows', TcpEffect.takeGeneral mem s netR bytes sy traffic now mtu =
        ok (.Row at_, { s with
          clock := TcpLayerStepClock.effNow s now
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
  have nativeOpen : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .FinWait2 ∨ c.incarnation.state = .CloseWait := by
    have : TcpLayerTopAssembly.IsOpenDataState c.incarnation.state := hopen
    cases h : c.incarnation.state <;> rw [h] at this <;> simp_all [TcpLayerTopAssembly.IsOpenDataState]
  set e := TcpLayerStepClock.effNow s now with he
  have hsc : Tcp.step_clock mem s now = ok (e, { s with clock := e }) := by
    rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq]
  have hfind1 : Tcp.find_for mem { s with clock := e } netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem s { s with clock := e } netR _ _ rfl (fun _ => rfl)
      (some at_) hfind
  obtain ⟨rows2, htick, hcnt2, hrow2, hread2⟩ :=
    tick_row_for_take_stepped mem laws { s with clock := e } at_ c e hrow
      (by rcases nativeOpen with h | h | h | h <;> intro c0 <;> rw [show c.state = c.incarnation.state from rfl, h] at c0 <;> cases c0)
      hquiet hfar
  have hslot2 : SlotSome mem { s with
      clock := e
      rows := rows2
      reports_owed := s.reports_owed || c.reports.pending
      advice_owed := s.advice_owed || c.retrans.negative_advice_owed } at_ { c with now := if e > c.now then e else c.now } := by
    obtain ⟨n, hn, hlt, -⟩ := hslot
    exact ⟨n, by show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows2 = ok n; rw [hcnt2]; exact hn,
      hlt, hrow2⟩
  have hwo := TcpLayerTopDataTick.row_would_owe_reset_open_data_spec mem _ at_ { c with now := if e > c.now then e else c.now } sg hslot2
    hopen
  obtain ⟨o3, back2, hrow_r, hmut_r⟩ := laws.rows.1 rows2 at_
  rw [hrow2] at hrow_r; obtain rfl := Library.ok_inj hrow_r
  obtain ⟨hcnt3, hread3⟩ := laws.rows.2.1 rows2 at_ { c with now := if e > c.now then e else c.now } back2 hmut_r c'
  have notSynSent : ({ c with now := if e > c.now then e else c.now } : conn.Conn Bf Rn).incarnation.state ≠ .SynSent := by
    rcases nativeOpen with h | h | h | h <;> intro c0 <;> simp only [h] at c0 <;> cases c0
  have notListen : ({ c with now := if e > c.now then e else c.now } : conn.Conn Bf Rn).incarnation.state ≠ .Listen := by
    rcases nativeOpen with h | h | h | h <;> intro c0 <;> simp only [h] at c0 <;> cases c0
  have listenerGate := TcpEffect.syn_would_owe_reset_quiet mem sg decoded.options.mss netR mtu
    (host := { s with
      clock := e, rows := rows2, reports_owed := s.reports_owed || c.reports.pending
      advice_owed := s.advice_owed || c.retrans.negative_advice_owed }) hrow2 notSynSent notListen
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem
    ({ s with
      clock := e, rows := rows2, reports_owed := s.reports_owed || c.reports.pending
      advice_owed := s.advice_owed || c.retrans.negative_advice_owed } : Tcp M Bf Rn Rw Ow)
    at_ netR decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss mtu
    _ hrow2 (by rcases nativeOpen with h | h | h | h <;> intro c0 <;> simp only [h] at c0 <;> cases c0)
  refine ⟨back2 (some c'), ?_, hcnt3.trans hcnt2, by rw [hread3]; simp, fun j hj => by
    rw [hread3 j]; simp only [hj, ↓reduceIte]; exact hread2 j hj⟩
  rw [TcpLayerTakeGeneralRowQuiet.row_quiet mem hsc hdec hsg hign hfind1 htick handoff
    ((owedLaw laws).as_ref _) (fun _ => ⟨hwo, listenerGate⟩) hmut_r laws.rows hrw
    (by rcases nativeOpen with h | h | h | h <;> intro c0 <;> simp only [h] at c0 <;> cases c0)]
  cases hp : c'.reports.pending
  · rw [ite_eq_right Bool.false_ne_true, Bool.or_false]
  · rw [ite_eq_left rfl, Bool.or_true]

end TcpLayerGeneralTake
