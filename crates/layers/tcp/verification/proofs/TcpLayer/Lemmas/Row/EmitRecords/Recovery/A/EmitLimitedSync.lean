import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Reads.FinMaskTestBit
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanTextAtMax
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Ecn.EcnHoldClockAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.Kept
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowsInvPlus (RowsInvPlus)
open TcpLayerTopRowRecovery (RowRecovery FlightCover)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitCallsEvs)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil RowEmitStepResidual)
open TcpLayerTopTimersRowEmitResidual (SentPost PlanFlagFacts HeldBelow)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Emit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **NewReno's `recover` on a row whose SYN has not gone** (SND.MAX = ISS): it is the ISS.
SYN-SENT has it (`SynSentFresh.recover_iss`), a seated SYN-RECEIVED row too (`SynRecvCong.recover_iss`); a FIN-WAIT-1 or CLOSING row has sent its FIN, so
SND.MAX is past ISS. -/
theorem emit_recover_unsent (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hmi : row.send.max = row.send.iss) :
    row.congestion.recover = row.send.iss := by
  have hR := emit_old_reads C
  obtain ⟨hiu, hun, hnm, _, _⟩ := emit_send_wf C
  have hmiv : row.send.max.val = row.send.iss.val := congrArg (·.val) hmi
  have hui : row.send.una = row.send.iss := by
    apply UScalar.eq_of_val_eq
    change row.incarnation.send.una.val = row.incarnation.send.iss.val
    change row.incarnation.send.max.val = row.incarnation.send.iss.val at hmiv
    change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at hiu
    have : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
    ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
  rcases emit_syn_unacked_state C hui with st | st | st | st
  · exact (hR.syn_sent st).recover_iss
  · exact (hR.syn_recv_fresh st).recover_iss
      (Or.inl fun hd => C.ready.syn_seated ⟨hd, Or.inr st, hmi⟩)
  all_goals
    exfalso
    have hcl : row.state = .FinWait1 ∨ row.state = .Closing := by
      first | exact Or.inl st | exact Or.inr st
    have hne : row.send.fin ≠ conn.Fin.None := by
      rcases hcl with e | e
      · exact C.hrm0.fin_in_closing (Or.inl e)
      · exact C.hrm0.fin_in_closing (Or.inr (Or.inr (Or.inl e)))
    have hnq : row.send.fin ≠ conn.Fin.Queued := C.hrm0.syn_unacked_fin_sent C.hfour hui hcl
    cases hf : row.send.fin with
    | None => exact hne hf
    | Queued => exact hnq hf
    | Sent at0 =>
      have := hR.fin_past_iss C.hfour at0 hf
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)

theorem emit_newreno_sync (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
          (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        (row'.congestion.recover.val + 1 ≤ row'.send.max.val ∨
          (row'.send.una.val = row'.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
          (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ .sent tx more :: [] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  have hrecover : row'.congestion.recover = row.congestion.recover := C.hpost.recover_eq
  have hrecovery : row'.congestion.recovery = row.congestion.recovery := C.hpost.recovery_eq
  have hm := C.hcur.max_val
  obtain ⟨hiu, hun, hnm, _, _⟩ := emit_send_wf C
  have hum : row.send.una.val ≤ row.send.max.val := C.ready.una_max
  have hmax_ge : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
    rw [hm]; exact Nat.le_max_right _ _
  have hend := emit_end_val C
  -- the SYN bit and its facts when our SYN has not gone
  have unsentFacts : row.send.max.val = row.send.iss.val →
      s'.built.plan.flags.val.testBit 1 = true := by
    intro hmi
    have hnx : row.send.next = row.send.iss := by
      apply UScalar.eq_of_val_eq
      change row.incarnation.send.next.val = row.incarnation.send.iss.val
      have : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := C.ready.iss_next
      change row.incarnation.send.next.val ≤ row.incarnation.send.max.val at hnm
      change row.incarnation.send.max.val = row.incarnation.send.iss.val at hmi
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    have hmx : row.send.max = row.send.iss := UScalar.eq_of_val_eq hmi
    have hui : row.send.una = row.send.iss := by
      apply UScalar.eq_of_val_eq
      change row.incarnation.send.una.val = row.incarnation.send.iss.val
      change row.incarnation.send.max.val = row.incarnation.send.iss.val at hmi
      change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at hiu
      change row.incarnation.send.una.val ≤ row.incarnation.send.max.val at hum
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    have ntw : row.state ≠ .TimeWait := by
      rcases emit_syn_unacked_state C hui with st | st | st | st <;> rw [st] <;> (intro e; cases e)
    exact C.ready.unsent_syn hnx hmx ntw
  apply TcpLayerTopRowRecovery.newreno_sync_sent (x := tx) (m := more) (es := []) h
    (fun _ => C.hfour) (fun _ => hu) (fun _ => hmax_ge)
    (fun _ => hrecover)
  · -- `pre`
    by_cases hlt : row.send.iss.val < row.send.max.val
    · exact Or.inl hlt
    · right
      have hmi : row.send.max.val = row.send.iss.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
      obtain ⟨hnil, _⟩ := C.hrm0.unsent_syn_no_syns C.hfour hmi
      refine ⟨TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil _ _ hnil, ?_⟩
      have hb := unsentFacts hmi
      rw [htxseg]
      unfold Segment.isSyn
      rw [C.hsyn, hb]
  · -- `firstSyn`
    intro hnone hsynx
    have hmi : row.send.max.val = row.send.iss.val := by
      by_contra hne
      have hlt : row.send.iss.val < row.send.max.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
      obtain ⟨hi, _⟩ := C.hrm0.snd_sync C.hfour hlt
      change (sndState inc.agreed inc.proto).iss = none at hnone
      rw [hi] at hnone
      cases hnone
    have hb1 := unsentFacts hmi
    obtain ⟨hseqI, htext0, hb0⟩ := C.hplan.1.syn_at_iss hb1
    have hrec : row'.congestion.recover = row.send.iss := by
      rw [hrecover]; exact emit_recover_unsent C (UScalar.eq_of_val_eq hmi)
    have hseqv : s'.built.plan.seq.val = row.send.iss.val := congrArg (·.val) hseqI
    have htextv : s'.built.plan.text.val = 0 := by rw [htext0]; rfl
    rw [hb1, hb0] at hend
    simp only [↓reduceIte, Bool.false_eq_true] at hend
    have hrv : row'.congestion.recover.val = row.send.iss.val := congrArg (·.val) hrec
    have hmax' : row'.send.max.val = max end1.val row.send.max.val := hm
    refine ⟨?_, ?_, ?_⟩
    · rw [htxseg, C.hseq, hrv, hseqv, UInt32.ofNat_add]
      rfl
    · rw [hrv, hu]; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    · rw [hrv, hmax']; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
  · intro hf; rw [hrecovery] at hf; exact hf
  · rfl
  · rw [hent]
  · intro e he; cases he

/-! ## `flight_cover` -/

/-- A FIN already sent goes again at the same position: an emit keeps `Fin.Sent`. -/
theorem emit_fin_kept (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (p : U64) (hp : row.send.fin = .Sent p) : row'.send.fin = .Sent p := by
  have hfe := C.hpost.fin_eq
  rw [finMask_testBit] at hfe
  cases hb : s'.built.plan.flags.val.testBit 0
  · rw [hb] at hfe
    simp only [Bool.false_eq_true, ↓reduceIte] at hfe
    change row'.incarnation.send.fin = _
    rw [hfe]; exact hp
  · rw [hb] at hfe
    simp only [↓reduceIte] at hfe
    change row'.incarnation.send.fin = _
    rw [hfe]
    obtain ⟨hiu, hun, hnm, hlim, _⟩ := emit_send_wf C
    have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
    obtain ⟨_, hb1, huseq, hulen, htlen⟩ := C.hfinOk hb
    -- the position the FIN goes at
    have hpos : s'.built.plan.seq.val + s'.built.plan.text.val = p.val := by
      rcases hflags.fin_sent_fresh hb p hp with e | ⟨hsn, hne⟩
      · exact e
      · have hsnv : s'.built.plan.seq.val = row.send.next.val := congrArg (·.val) hsn
        have hnev : row.send.next.val ≠ row.send.iss.val := fun e => hne (UScalar.eq_of_val_eq e)
        rcases hflags.fin_sent_at_ge hb p hp with e | hnp
        · exact e
        · have hfa := (C.hRowsP.rows.connected C.hslot C.hfour).fin_sent p hp
          have hge : row.send.una.val ≤ p.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
          have hat := hfa.1 hge
          unfold textStart at hat
          by_cases hacked : row.send.iss.val + 1 ≤ row.send.una.val
          · have hat' : p.val = row.send.una.val + row.send_buffer.len.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            by_cases tp : 0 < s'.built.plan.text.val
            · have := htlen tp; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            · ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
          · have hui : row.send.una = row.send.iss := by
              apply UScalar.eq_of_val_eq
              change row.incarnation.send.una.val = row.incarnation.send.iss.val
              change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at hiu
              change ¬ (row.incarnation.send.iss.val + 1 ≤ row.incarnation.send.una.val) at hacked
              ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            have hlen0 : row.send_buffer.len.val = 0 := by
              rcases emit_syn_unacked_state C hui with st | st | st | st
              · exact absurd hb (by rw [(hflags.synSent_only st).2.1]; decide)
              · rw [hflags.synRecv_fin_empty st hb]; rfl
              · rw [C.hrm0.syn_unacked_no_text C.hfour hui st]; rfl
              · rw [(emit_old_reads C).closing_no_text st hui]; rfl
            by_cases tp : 0 < s'.built.plan.text.val
            · have := htlen tp; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            · ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    apply congrArg conn.Fin.Sent
    apply UScalar.eq_of_val_eq
    have hlt64 : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
      rw [hpos]; exact p.hBounds
    change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = p.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, hpos]

/-- An emit that occupies sequence space is a stream send (no RST, no keep-alive). -/
theorem emit_stream (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (occ : ¬ end1 = s'.built.plan.seq) :
    streamSend inc.agreed (proj (entries inc.log)) tx.seg = true := by
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hend := emit_end_val C
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  have hoccv : end1.val ≠ s'.built.plan.seq.val := fun e => occ (UScalar.eq_of_val_eq e)
  obtain ⟨hiu, hun, hnm, hlim, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  -- a stream send: no RST, no keep-alive
  obtain ⟨_, _, hrst_bit, _⟩ :=
    TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair C.ready C.hspan
      ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ (C.hrm0.pair_eq C.hfour) C.hwr C.hencs
  have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hflags.no_rst
  unfold streamSend
  rw [htxseg, hno_rst]
  have kaf : keepAliveForm (sndState inc.agreed (proj (entries inc.log))) seg = false := by
    unfold keepAliveForm
    cases hs : seg.header.flags.syn
    · cases hf : seg.header.flags.fin
      · have hb1 : s'.built.plan.flags.val.testBit 1 = false := by rw [← C.hsyn, hs]
        have hb0 : s'.built.plan.flags.val.testBit 0 = false := by rw [← C.hfin, hf]
        rw [hb1, hb0] at hend
        simp only [Bool.false_eq_true, ↓reduceIte] at hend
        have tpos : 0 < s'.built.plan.text.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
        obtain ⟨hspan_u, _, _⟩ := C.hspan tpos
        have issLt : row.send.iss.val < row.send.max.val :=
          TcpLayerTopTimersRowEmitResidual.prepared_text_has_iss C.ready tpos
        obtain ⟨_, huna0, hnxt0, _⟩ := C.hrm0.snd_sync C.hfour issLt
        have hlast : (((sndState inc.agreed (proj (entries inc.log))).una ==
            (sndState inc.agreed (proj (entries inc.log))).nxt) &&
            (seg.header.seq == (sndState inc.agreed (proj (entries inc.log))).nxt - 1)) =
            false := by
          show (((sndState inc.agreed inc.proto).una == (sndState inc.agreed inc.proto).nxt) &&
            (seg.header.seq == (sndState inc.agreed inc.proto).nxt - 1)) = false
          rw [huna0, hnxt0, C.hseq]
          by_cases hsm : s'.built.plan.seq.val = row.send.max.val
          · rw [hsm, ofNat_ne_sub_one']; simp
          · have hne : (UInt32.ofNat row.send.una.val == UInt32.ofNat row.send.max.val) =
                false := by
              apply beq_eq_false_iff_ne.mpr
              intro e
              have e2 := congrArg UInt32.toNat e
              simp only [UInt32.toNat_ofNat'] at e2
              have hp : (2 : Nat) ^ 32 = 4294967296 := rfl
              rw [hp] at e2
              ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            rw [hne]; simp
        cases hb : ((sndState inc.agreed (proj (entries inc.log))).una ==
            (sndState inc.agreed (proj (entries inc.log))).nxt)
        · simp [hb]
        · have hh : (seg.header.seq == (sndState inc.agreed (proj (entries inc.log))).nxt - 1) =
              false := by
            rw [hb] at hlast; simpa using hlast
          simp [hh]
      · simp
    · simp
  rw [kaf]; rfl

theorem emit_flight_cover (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    FlightCover row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  have hm := C.hcur.max_val
  obtain ⟨hiu, hun, hnm, hlim, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  obtain ⟨hlg, htl⟩ := emit_largest C
  have hend := emit_end_val C
  have hseglen := emit_segLen C
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  by_cases occ : end1 = s'.built.plan.seq
  · -- no sequence space: SND.MAX stays
    have hev : end1.val = s'.built.plan.seq.val := congrArg (·.val) occ
    refine TcpLayerTopRowRecovery.flightCover_of h.flight_cover (fun _ => C.hfour) hiss
      (Nat.le_of_eq (congrArg (·.val) hu.symm)) ?_ (emit_fin_kept C) hlg rfl ⟨_, hent⟩
    show row'.incarnation.send.max.val ≤ row.incarnation.send.max.val
    rw [hm]; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
  · have hoccv : end1.val ≠ s'.built.plan.seq.val := fun e => occ (UScalar.eq_of_val_eq e)
    have hseg_ge : s'.built.plan.seq.val ≤ end1.val := by rw [hend]; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    have hstream := emit_stream C occ
    refine TcpLayerTopRowRecovery.flightCover_sent (σ := s'.built.plan.seq.val) h.flight_cover
      (fun _ => C.hfour) hiss (Nat.le_of_eq (congrArg (·.val) hu.symm)) (emit_fin_kept C) hlg rfl
      hent hstream (by rw [htxseg]; exact C.hseq) hseq_le ?_
    intro k hk1 hk2 hk3 hk4
    have hmax' : row'.send.max.val = max end1.val row.send.max.val := hm
    have hkend : k < end1.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    refine ⟨by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega), ?_⟩
    have hiss' : row'.send.iss.val = row.send.iss.val := congrArg (·.val) hiss
    cases hb1 : s'.built.plan.flags.val.testBit 1
    · cases hb0 : s'.built.plan.flags.val.testBit 0
      · rw [hb1, hb0] at hend
        simp only [Bool.false_eq_true, ↓reduceIte] at hend
        have tpos : 0 < s'.built.plan.text.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
        have := htl tpos
        ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
      · -- the FIN's own position is excluded
        rw [hb1, hb0] at hend
        simp only [Bool.false_eq_true, ↓reduceIte] at hend
        have hfe := C.hpost.fin_eq
        rw [finMask_testBit, hb0] at hfe
        simp only [↓reduceIte] at hfe
        have hlt64 : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
          have : end1.val < 2 ^ 64 := end1.hBounds
          ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
        have hkf := hk4 _ hfe
        have hval : (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)) : U64).val =
            s'.built.plan.seq.val + s'.built.plan.text.val := by
          change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt64
        rw [hval] at hkf
        by_cases tpos : 0 < s'.built.plan.text.val
        · have := htl tpos
          ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
        · ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    · -- the SYN alone, at ISS
      obtain ⟨hseqI, htext0, hb0⟩ := hflags.syn_at_iss hb1
      have hseqv : s'.built.plan.seq.val = row.send.iss.val := congrArg (·.val) hseqI
      have htextv : s'.built.plan.text.val = 0 := by rw [htext0]; rfl
      rw [hb1, hb0] at hend
      simp only [Bool.false_eq_true, ↓reduceIte] at hend
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)

/-- **A segment with text at SND.MAX past cwnd is Limited Transmit**, whatever resend is owed
(`plan_text_at_max`: a resend owed plans below SND.MAX or falls back to `plan_no_resend`): it was
planned (`PreparedRowReady.plan_source`) with the same cwnd as the prepared row, and of the planner's sources (`PlanKind`) only Limited Transmit sends new text at
SND.MAX with the flight at or above cwnd and data outstanding: the SYN carries no text, sendable
text ends within cwnd of SND.UNA, a FIN alone has none, and a persist probe needs SND.MAX = SND.UNA.
Limited Transmit spends credit and is planned only with a cold bit set (`plan_new_cold`). -/
theorem emit_limited_credit (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (htext : 0 < s'.built.plan.text.val) (hseqMax : s'.built.plan.seq = row.incarnation.send.max)
    (hcw : row.incarnation.congestion.cwnd.val ≤
      row.incarnation.send.max.val - row.incarnation.send.una.val)
    (hfl : row.incarnation.send.una.val < row.incarnation.send.max.val) :
    row.incarnation.send_cold.limited_credit ≠ 0#u8 ∧
      (row.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠ 0#u8 := by
  obtain ⟨src, srcEq, srcCwnd, srcPlan⟩ := C.ready.plan_source (Or.inl htext)
  have esend : src.incarnation.send = row.incarnation.send :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) srcEq; exact e
  have eresend : src.incarnation.resend = row.incarnation.resend :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.resend) srcEq; exact e
  have ecold : src.incarnation.send_cold = row.incarnation.send_cold :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send_cold) srcEq; exact e
  have emask : src.incarnation.cold_mask = row.incarnation.cold_mask :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.cold_mask) srcEq; exact e
  have esack : src.sacked = row.sacked :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.sacked) srcEq; exact e
  have estate : src.incarnation.state = row.incarnation.state :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.state) srcEq; exact e
  have issUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := C.ready.iss_una
  have issNext : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := C.ready.iss_next
  have nextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := C.ready.next_max
  have unaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour
  have unaNext := hwf.una_le_next
  have lost := TcpLayerTopInv.hlost_of_rowsInv C.hRowsP.1 C.hslot
  obtain ⟨atNext, kind⟩ := TcpLayerTopTimersBurstSent.plan_text_at_max _ _ _ _ src s'.built.plan
    (fun _ => by rw [esend]; exact issUna) (fun _ => by rw [esend]; exact issNext)
    (fun _ _ => by rw [esend]; exact unaNext) (fun _ => by rw [esend]; exact nextMax)
    (fun _ => by rw [esend]; exact unaMax)
    (fun _ _ hl => by
      rw [eresend] at hl
      rw [esack, esend]
      exact lost hl) srcPlan htext (by rw [esend]; exact hseqMax)
  have nextIsMax : row.incarnation.send.next.val = row.incarnation.send.max.val := by
    have e := congrArg UScalar.val (atNext.symm.trans hseqMax)
    rw [esend] at e
    exact e
  rcases kind with syn | ⟨_, bound⟩ | ⟨ht0, _, _⟩ | ⟨_, atUna, _⟩ | ⟨limited, _, cold⟩
  · exfalso
    rw [TcpLayerTopTimersRowEmitActive.synMask_testBit] at syn
    obtain ⟨_, _, noSyn⟩ := C.hspan htext
    rw [noSyn] at syn
    cases syn
  · exfalso
    rw [esend] at bound
    have hm := Nat.min_le_right (TcpEffect.openWindow row.incarnation.send) src.incarnation.congestion.cwnd.val
    omega
  · exfalso
    rw [ht0] at htext
    exact Nat.lt_irrefl 0 htext
  · exfalso
    rw [esend] at atUna
    have e := congrArg UScalar.val atUna
    omega
  · refine ⟨?_, ?_⟩
    · rw [← ecold]; exact limited.2.1
    · rw [← emask]; exact cold

/-- **`RowRecovery.limited_sync` across the emit**, from the one fact it reads that no invariant
carries yet: with nothing outstanding and a duplicate ACK counted, cwnd is not zero (`idle`). A
segment with text at SND.MAX past cwnd with data outstanding is Limited Transmit
(`emit_limited_credit`). -/
theorem emit_limited_sync_of (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc)
    (idle : row.incarnation.send.una = row.incarnation.send.max →
      1 ≤ dupAcks inc.agreed (entries inc.log) → 0 < row.incarnation.congestion.cwnd.val)
 :
    HasFourTuple row'.state →
    established (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (Inc.appendOwn inc [.entry (.sent tx more)]).proto = true →
    (lossEpisode (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)).1 = none →
    dupAcks (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) < 3 →
    limitedSent (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) ≤
        row'.send_cold.limited_sent.val := by
  intro _ hest hep hdup
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  change established inc.agreed (proj (entries (Inc.appendOwn inc
    [.entry (.sent tx more)]).log)) = true at hest
  rw [hent, TcpLayerTopRowRecovery.proj_snoc_sent,
    TcpLayerTopTimersSendRfc.established_snoc_sent] at hest
  rw [hag, hent, TcpLayerTopRowsInvPlusClose.lossEpisode_fst_snoc_sent] at hep
  rw [hag, hent, TcpLayerTopRowsInvPlusClose.dupAcks_snoc_sent] at hdup
  have old := h.limited_sync C.hfour hest hep hdup
  change limitedSent inc.agreed (entries inc.log) ≤ row.incarnation.send_cold.limited_sent.val at old
  obtain ⟨mono, spend⟩ := sent_limited _ _ _ _ s'.clock row row' s'.built C.hsent
  rw [hag, hent, limitedSent_snoc_sent]
  split_ifs with hcond
  · by_cases hz : newOctets inc.agreed (proj (entries inc.log)) tx.seg = 0
    · rw [hz]
      change limitedSent inc.agreed (entries inc.log) + 0 ≤
        row'.incarnation.send_cold.limited_sent.val
      omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hallow, hcw⟩, hseqn⟩ := hcond
      have hdup1 : 1 ≤ dupAcks inc.agreed (entries inc.log) := by
        unfold limitedTransmitAllowed at hallow
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hallow
        exact hallow.1.1.1
      have htx := C.htx
      have hdl : tx.seg.data.length = s'.built.plan.text.val := by rw [htx]; exact C.hdlen
      have hnew := newOctets_le_length inc.agreed (proj (entries inc.log)) tx.seg
      have htext : 0 < s'.built.plan.text.val := by omega
      have issUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := C.ready.iss_una
      have unaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
      have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour
      have hflight : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 :=
        (span_of_room hwf.send_room)
      have una_next := hwf.una_le_next
      have next_max := hwf.next_le_max
      have hissMax : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
        by_contra hge
        have hmi : row.send.max.val = row.send.iss.val := by
          change row.incarnation.send.max.val = row.incarnation.send.iss.val
          omega
        obtain ⟨hnil, _⟩ := C.hrm0.unsent_syn_no_syns C.hfour hmi
        have hsa := sndState_synAcked_of_ourSyns_nil inc.agreed (proj (entries inc.log)) hnil
        unfold established at hest
        rw [hsa] at hest
        simp at hest
      obtain ⟨hsi, hsu, hsn, _⟩ := C.hrm0.snd_sync C.hfour hissMax
      have seqLe : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
        C.ready.plan_facts.seq_le_max
      have seqGe : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
        C.hplan.2.2.1 (runsLaw laws) issUna una_next next_max (Or.inl htext)
      have hseqMax : s'.built.plan.seq = row.incarnation.send.max := by
        apply UScalar.eq_of_val_eq
        have e : UInt32.ofNat s'.built.plan.seq.val =
            UInt32.ofNat row.incarnation.send.max.val := by
          rw [← C.hseq]
          have e1 : (sndState inc.agreed (proj (entries inc.log))).nxt =
              UInt32.ofNat row.incarnation.send.max.val := hsn
          rw [← e1, ← hseqn, htx]
        have e2 := congrArg UInt32.toNat e
        simp only [UInt32.toNat_ofNat'] at e2
        omega
      have hfs : flightSize inc.agreed (proj (entries inc.log)) =
          row.incarnation.send.max.val - row.incarnation.send.una.val := by
        unfold flightSize
        have hsi' : (sndState inc.agreed (proj (entries inc.log))).iss =
            some (UInt32.ofNat row.incarnation.send.iss.val) := hsi
        have hsu' : (sndState inc.agreed (proj (entries inc.log))).una =
            UInt32.ofNat row.incarnation.send.una.val := hsu
        have hsn' : (sndState inc.agreed (proj (entries inc.log))).nxt =
            UInt32.ofNat row.incarnation.send.max.val := hsn
        simp only [hsi', Option.isSome_some, ↓reduceIte, hsu', hsn']
        exact u32_sub_toNat unaMax (by omega)
      obtain ⟨⟨c, hc, hcwnd, _, _⟩, _⟩ := C.hrm0.cong_sync C.hfour hest
      have hcw' : row.incarnation.congestion.cwnd.val ≤
          row.incarnation.send.max.val - row.incarnation.send.una.val := by
        rw [hc] at hcw
        simp only [Option.any_some, decide_eq_true_eq] at hcw
        rw [hfs] at hcw
        change c.cwnd = row.incarnation.congestion.cwnd.val at hcwnd
        omega
      have hfl : row.incarnation.send.una.val < row.incarnation.send.max.val := by
        by_contra hno
        have he : row.incarnation.send.una = row.incarnation.send.max :=
          UScalar.eq_of_val_eq (by omega)
        have := idle he hdup1
        omega
      obtain ⟨hcr, hm⟩ : row.incarnation.send_cold.limited_credit ≠ 0#u8 ∧
          (row.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠
            0#u8 := by
        exact emit_limited_credit C htext hseqMax hcw' hfl
      have sp := spend hcr htext hseqMax hcw' hm
      -- the Limited Transmit octets are new octets, at most SND.MAX
      have hsn_le : sentNew inc.agreed (entries inc.log) ≤ row.incarnation.send.max.val :=
        sentNew_le_max C.hrm0 C.hfour unaMax
      have hle := limitedSent_le_sentNew inc.agreed (entries inc.log)
      have hend := C.hcur.end_val
      have hendB : end1.val ≤ U64.max := by scalar_tac
      have hendGe : s'.built.plan.seq.val + s'.built.plan.text.val ≤ end1.val := by
        rw [hend]; split <;> split <;> omega
      have hsq : s'.built.plan.seq.val = row.incarnation.send.max.val := by rw [hseqMax]
      change limitedSent inc.agreed (entries inc.log) +
          newOctets inc.agreed (proj (entries inc.log)) tx.seg ≤
        row'.incarnation.send_cold.limited_sent.val
      omega
  · exact Nat.le_trans old mono

/-- **`RowRecovery.limited_sync` across the emit.** `emit_limited_sync_of` with its `idle` input
from the old row's `dup_idle`: with nothing outstanding no duplicate ACK is counted. -/
theorem emit_limited_sync (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state →
    established (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (Inc.appendOwn inc [.entry (.sent tx more)]).proto = true →
    (lossEpisode (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)).1 = none →
    dupAcks (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) < 3 →
    limitedSent (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) ≤
        row'.send_cold.limited_sent.val :=
  emit_limited_sync_of C h (fun hi hd => by
    have z := h.dup_idle C.hfour hi
    omega)

end Emit

#print axioms emit_newreno_sync
#print axioms emit_flight_cover
#print axioms emit_limited_sync_of
#print axioms emit_limited_sync

end TcpLayerTopRowEmitRecords
