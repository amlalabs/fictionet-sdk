import TcpLayer.Lemmas.Data.General.Go.Host.Take.TakeGeneralGoRow
import TcpLayer.Effect.Tcp.RowWouldOweReset

/-! # Native row writeback while completing an orderly TCP close -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

namespace StackGlue.Poll

variable {M Bf Rn Rw Ow : Type}

/-- `tick_row_for_take` on a closing row at the call's clock with no
timer due: the row is written back as it was, and the host owes reports and
negative advice when the row does. -/
theorem fin_tick_row_for_take_quiet
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (state : row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .LastAck) (hnow : row.now = now1)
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
  have wake : ¬ (row.incarnation.timers.wake.val ≤ now1.val ∧
      row.incarnation.timers.wake.val < seq.FAR.val) := by
    intro due
    have h1 : row.incarnation.timers.wake ≤ now1 := due.1
    have h2 : row.incarnation.timers.wake < seq.FAR := due.2
    simp [h1, h2] at hquiet
  have far : ¬ (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    intro late; simp [late.1, late.2] at hfar
  have run := TcpLayerTickRowForTake.tickRun_quiet mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 wake far
  have hclk : (if now1 > row.now then now1 else row.now) = row.now := by simp [hng]
  have hrw : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn) = row :=
    congrArg (fun t => ({ row with now := t } : conn.Conn Bf Rn)) hclk
  rw [hrw] at run
  rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s at_ now1 row row back hmut_r run,
    TcpLayerTickRowForTake.raiseFlags, Bool.or_comm row.reports.pending,
    Bool.or_comm row.incarnation.retrans.negative_advice_owed]
  rcases state with h | h | h <;> change row.incarnation.state = _ at h <;> rw [h] <;> rfl

#print axioms fin_tick_row_for_take_quiet

/-- The quiet take on a closing row writes back the actual row produced by its native receive. -/
theorem loopback_take_general_write_closing_row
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
    (state : c.state = .FinWait1 ∨ c.state = .FinWait2 ∨ c.state = .LastAck)
    (hnow : c.now.val = max (callTime now) s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
    (hrw : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c s.key s.micros decoded sg bytes netR
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer c sg) c.now = ok (.None, c')) :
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
    fin_tick_row_for_take_quiet mem laws { s with clock := c.now } at_ c c.now hrow state rfl hquiet hfar
  have hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 at_ = ok (some c) := by
    rw [hread2]; exact hrow
  let stepped : Tcp M Bf Rn Rw Ow := { s with
    clock := c.now
    rows := rows2
    reports_owed := s.reports_owed || c.reports.pending
    advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
  have noReset : Tcp.row_would_owe_reset mem stepped at_ sg = ok false := by
    have hrowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row stepped.rows at_ =
        ok (some c) := hrow2
    apply TcpLayerRowWouldOweReset.synchronized_eq mem hrowAt
    all_goals
      rcases state with st | st | st <;> change c.incarnation.state = _ at st <;> rw [st] <;> intro h <;> cases h
  obtain ⟨o3, back2, hrow_r, hmut_r⟩ := laws.rows.1 rows2 at_
  rw [hrow2] at hrow_r; obtain rfl := ok_inj hrow_r
  obtain ⟨hcnt3, hread3⟩ := laws.rows.2.1 rows2 at_ c back2 hmut_r c'
  have notSynSent : c.incarnation.state ≠ .SynSent := by
    rcases state with st | st | st <;> change c.incarnation.state = _ at st <;> rw [st] <;> intro h <;> cases h
  have notTimeWait : c.incarnation.state ≠ .TimeWait := by
    rcases state with st | st | st <;> change c.incarnation.state = _ at st <;> rw [st] <;> intro h <;> cases h
  have listenerGate : TcpEffect.synResetWithoutDevice mem { s with
        clock := c.now
        rows := rows2
        reports_owed := s.reports_owed || c.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed } at_ sg decoded.options.mss =
      ok false := by
    rw [TcpLayerTier1.opening_syn_would_owe_reset_spec mem _ at_ c sg _ hrow2 notSynSent]
    rcases state with st | st | st <;> change c.incarnation.state = _ at st <;> simp only [st, Bool.and_false]
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem
    ({ s with
      clock := c.now, rows := rows2, reports_owed := s.reports_owed || c.reports.pending
      advice_owed := s.advice_owed || c.retrans.negative_advice_owed } : Tcp M Bf Rn Rw Ow)
    at_ netR decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss 0#u32
    c hrow2 notTimeWait
  refine ⟨back2 (some c'), ?_, hcnt3.trans hcnt2, by rw [hread3]; simp, fun j hj => by
    rw [hread3 j]; simp only [hj, ↓reduceIte]; exact hread2 j⟩
  have noCookie : TcpLayerCookieQuiet.ConfirmQuiet s c sg :=
    TcpLayerCookieQuiet.quiet_of_state (by
      rcases state with st | st | st <;> change c.incarnation.state = _ at st <;> rw [st] <;> intro h <;> cases h)
  rw [TcpLayerTakeGeneralRowQuiet.row_quiet mem hsc hdec hsg hign hfind1 htick handoff
    ((owedLaw laws).as_ref _) (fun _ => ⟨noReset, listenerGate⟩) hmut_r laws.rows hrw noCookie]
  cases hp : c'.reports.pending
  · rw [ite_eq_right Bool.false_ne_true, Bool.or_false]
  · rw [ite_eq_left rfl, Bool.or_true]

#print axioms loopback_take_general_write_closing_row

end StackGlue.Poll
