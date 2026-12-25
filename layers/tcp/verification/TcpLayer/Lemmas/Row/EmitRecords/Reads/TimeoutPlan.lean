import TcpLayer.Lemmas.Emit.Plan.Window
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.FirstAtUna
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanTextAtMax

/-! # The segment timeout recovery plans

In timeout recovery a planned segment that uses sequence space starts at SND.NXT, also when the first octet is
owed again, or repairs the path (`timeout_plan_start`). Below SND.MAX it needs an open window, carries the SYN, or
ends at most one octet past SND.UNA (`timeout_plan_permitted`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersBurstSent (PlanPathRetry)

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- The SYN/FIN-masked SYN bit is the SYN bit. -/
theorem syn_and_eq_mask (f : U8) :
    ((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = (f &&& arrive.SYN) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, UScalar.val_and, UScalar.val_and, UScalar.val_or]
  have hs : (arrive.SYN : U8).val = 2 := arrive.SYN_val
  have hf : (arrive.FIN : U8).val = 1 := arrive.FIN_val
  rw [hs, hf, Nat.land_assoc, show ((2 : Nat) ||| 1) &&& 2 = 2 from rfl]

theorem syn_and_ne_iff (f : U8) : (f &&& arrive.SYN) ≠ 0#u8 ↔ f.val.testBit 1 = true := by
  rw [← TcpLayerTopTimersRowEmitActive.synMask_testBit, syn_and_eq_mask]
  simp [bne_iff_ne]

/-- In timeout recovery a planned segment that uses sequence space starts at SND.NXT, or repairs the path: with the
first octet owed again SND.NXT is SND.UNA, where `plan_first` starts. -/
theorem timeout_plan_start (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (timeout : row.incarnation.congestion.recovery = .Timeout)
    (occupies : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    s'.built.plan.seq = row.incarnation.send.next ∨ PlanPathRetry row s'.built.plan := by
  have reads := C.hRowsP.reads (inc := inc) C.hslot (by rw [C.hcs_nm]; simp)
  obtain ⟨none | ⟨first, atUna, acked⟩, rxt, -⟩ := reads.timer_resend_cursor C.hfour timeout
  · exact (C.ready.plan_start none occupies).imp_left (·.1)
  · have slot := C.hRowsP.1.slot_wf at_ row C.hslot
    have live := slot.connected C.hfour
    have board := slot.sack_board
    obtain ⟨source, same, -, planned⟩ := C.ready.plan_source occupies
    have owed : source.incarnation.resend = .First := (congrArg (·.incarnation.resend) same).trans first
    have rxt := rxt acked
    have issUna := live.iss_le_una
    have unaNext := live.una_le_next
    have nextMax := live.next_le_max
    rw [← same] at board issUna unaNext nextMax atUna rxt ⊢
    refine .inl ?_
    rcases TcpLayerTopTimersBurstSent.plan_owed_origin _ _ _ _ source _ (fun _ => issUna)
        (fun _ => issUna.trans unaNext) (fun _ _ => unaNext) (fun _ => nextMax) (fun _ => unaNext.trans nextMax)
        planned occupies with atNext | ⟨-, planned⟩ | ⟨lost, -⟩ | ⟨none, -⟩
    · exact atNext
    · exact (TcpLayerSackRecovery.plan_first_at_una planned board (unaNext.trans nextMax)
        (rxt.trans (Nat.le_of_eq (congrArg UScalar.val atUna)))).trans atUna.symm
    · exact nomatch owed.symm.trans lost
    · exact nomatch owed.symm.trans none

/-- A planned FIN is the last octet sent: its segment ends at or past SND.MAX. -/
theorem fin_ends_at_max (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (bit0 : s'.built.plan.flags.val.testBit 0 = true) :
    row.incarnation.send.max.val ≤ s'.built.plan.seq.val + s'.built.plan.text.val + 1 := by
  have rows := C.hRowsP.1
  have reads := C.hRowsP.reads (inc := inc) C.hslot (by rw [C.hcs_nm]; simp)
  have issUna := ((rows.slot_wf at_ row C.hslot).connected C.hfour).iss_le_una
  obtain ⟨fin, -, unaSeq, lenSeq, -⟩ := C.hfinOk bit0
  have maxBuf := rows.send_max_le_buf at_ row C.hslot C.hfour
  have finAt := (rows.connected C.hslot C.hfour).fin_sent
  -- with SND.UNA = ISS no text is queued
  have empty : row.incarnation.send.una.val = row.incarnation.send.iss.val → row.send_buffer.len.val = 0 := by
    intro same
    have unaIss : row.send.una = row.send.iss := UScalar.eq_of_val_eq same
    refine congrArg UScalar.val (?_ : row.send_buffer.len = 0#usize)
    rcases (rows.syn_una_iss_sync at_ row C.hslot C.hfour).2 unaIss with synSent | synRecv | finWait | closing
    · exact nomatch bit0.symm.trans (C.hplan.1.synSent_only synSent).2.1
    · exact C.hplan.1.synRecv_fin_empty synRecv bit0
    · exact C.hrm0.syn_unacked_no_text C.hfour unaIss finWait
    · exact reads.closing_no_text closing unaIss
  unfold textStart at maxBuf finAt
  cases state : row.incarnation.send.fin with
  | None => exact absurd state fin
  | Queued =>
    rw [state] at maxBuf
    dsimp only [conn.Conn.send, conn.Conn.send_buffer] at *
    omega
  | Sent at0 =>
    rw [state] at maxBuf
    have past := reads.fin_past_iss C.hfour at0 state
    have place := finAt at0 state
    have fresh := (C.hplan.1.fin_sent_fresh bit0 at0 state).imp_right fun h =>
      And.intro (congrArg UScalar.val h.1) (mt UScalar.eq_of_val_eq h.2)
    dsimp only [conn.Conn.send, conn.Conn.send_buffer] at *
    split at maxBuf <;> omega

/-- In timeout recovery a planned segment that uses sequence space and ends below SND.MAX needs an open window,
carries the SYN, or ends at most one octet past SND.UNA: the probe of a closed window. -/
theorem timeout_plan_permitted (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (timeout : row.incarnation.congestion.recovery = .Timeout)
    (occupies : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (below : end1.val < row.incarnation.send.max.val) :
    0 < row.incarnation.send.window.val ∨ (s'.built.plan.flags &&& arrive.SYN) ≠ 0#u8 ∨
      row.incarnation.send.una = row.incarnation.send.iss ∨ end1.val ≤ row.incarnation.send.una.val + 1 := by
  have ends := emit_end_val C
  have used : end1.val ≠ s'.built.plan.seq.val := fun same =>
    C.hcur.end_ne.mpr occupies (UScalar.eq_of_val_eq same)
  cases fin : s'.built.plan.flags.val.testBit 0 with
  | true =>
    have last := fin_ends_at_max C fin
    have noSyn := (C.hfinOk fin).2.1
    simp only [fin, noSyn, Bool.false_eq_true, ↓reduceIte] at ends
    omega
  | false =>
    cases syn : s'.built.plan.flags.val.testBit 1 with
    | true => exact .inr (.inl ((syn_and_ne_iff _).mpr syn))
    | false =>
      simp only [fin, syn, Bool.false_eq_true, ↓reduceIte] at ends
      rcases timeout_plan_start C timeout occupies with atNext | repair
      swap
      · exact .inl repair.windowOpen
      have nextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := C.ready.next_max
      obtain ⟨source, same, -, planned⟩ := C.ready.plan_source occupies
      have send : source.incarnation.send = row.incarnation.send := congrArg (·.incarnation.send) same
      have window := TcpLayerTopEmitPlanWindow.plan_window _ _ _ _ source _ planned (by rw [send]; exact nextMax)
      have again : row.incarnation.send.next ≠ row.incarnation.send.max := fun atMax => by
        rw [atNext, atMax] at ends
        omega
      rw [TcpLayerTopEmitPlanWindow.PlanInWindow, send, TcpEffect.openWindow_of_ne again] at window
      omega

end TcpLayerTopRowEmitRecords
