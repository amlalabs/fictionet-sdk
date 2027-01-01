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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitLimitedSync
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.GoBack.Emit
import TcpLayer.Lemmas.Stream.GoBack.EmitRetryOwed
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_agreed)
open TcpLayerTopRowRecovery (RowRecovery GoBackCover GoBackPending)
open TcpLayerTopRowEmitRecords
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopStreamGoBack

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **An occupying send starts at SND.NXT or at SND.UNA, or is a path repair** after a timeout
with no SACK since: at SND.NXT, or the first segment again at SND.UNA, or a repair of a packet
the path-MTU reduction cut, whose first position is outstanding and meets the path-MTU arm
(`row_seq_origin`). -/
theorem emit_seq_origin
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (nosack : NoSackSinceRto inc.agreed (entries inc.log))
    (occ : ¬ end1 = s'.built.plan.seq)
    (retry : TcpLayerPathRetry.RowPathRetry (runsLaw laws) row inc.agreed (entries inc.log))
    (flightWf : RowFlightWf (runsLaw laws) row) :
    s'.built.plan.seq.val = row.send.next.val ∨ s'.built.plan.seq.val = row.send.una.val ∨
      (row.send.una.val ≤ s'.built.plan.seq.val ∧
        s'.built.plan.seq.val < row.send.next.val ∧
        TcpLayerPathRetry.PathRetryArm inc.agreed (entries inc.log)
          (UInt32.ofNat s'.built.plan.seq.val)) :=
  row_seq_origin C.hRowsP.1 C.hslot C.hfour (C.hRowsP.sack C.hslot (by rw [C.hcs_nm]; simp))
    C.ready C.hcur nosack occ retry flightWf

/-- **An occupying send starts at or below SND.NXT** after a timeout with no SACK since: a path
repair starts below it. -/
theorem emit_seq_le_next
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (nosack : NoSackSinceRto inc.agreed (entries inc.log))
    (occ : ¬ end1 = s'.built.plan.seq) :
    s'.built.plan.seq.val ≤ row.send.next.val := by
  obtain ⟨_, hun, _, _, _⟩ := emit_send_wf C
  rcases row_seq_plan C.hRowsP.1 C.hslot C.hfour (C.hRowsP.sack C.hslot (by rw [C.hcs_nm]; simp))
      C.ready C.hcur nosack occ with e | e | ⟨src, source⟩
  · exact Nat.le_of_eq e
  · rw [e]; exact hun
  · exact source.span.2.1.le

/-- **`RowRecovery.go_back` across the emit.** -/
theorem emit_go_back
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    GoBackCover row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.send.una = row.send.una := C.hcur.una
  obtain ⟨_, hun, hnm, _, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  have hend := emit_end_val C
  have hseglen := emit_segLen C
  have hmax := C.hcur.max_val
  refine h.go_back.of_sent (fun _ => C.hfour) (Nat.le_of_eq (congrArg UScalar.val hu.symm)) ?_
    (appendOwn_agreed _ _) hent ?_
  · intro hlt
    show row.incarnation.send.next.val < row.incarnation.send.max.val
    change row'.incarnation.send.next.val < row'.incarnation.send.max.val at hlt
    rw [hmax] at hlt
    have hnext := C.hcur.next_sent.from_
    by_cases hocc : end1 = s'.built.plan.seq
    · have : end1.val = s'.built.plan.seq.val := congrArg UScalar.val hocc
      dsimp only [conn.Conn.send] at *
      omega
    · have past := C.hcur.next_sent.past hocc
      dsimp only [conn.Conn.send] at *
      omega
  · intro nosack z hz1 hz2
    change row.incarnation.send.next.val ≤ z at hz1
    change z < row'.incarnation.send.next.val at hz2
    by_cases hocc : end1 = s'.built.plan.seq
    · rw [C.hcur.next_sent.stays hocc] at hz2
      omega
    · rw [C.hcur.next_sent.unreported (row_board_empty C.hRowsP.1 C.hslot C.hfour
        (C.hRowsP.sack C.hslot (by rw [C.hcs_nm]; simp)) nosack) hocc] at hz2
      have hle := emit_seq_le_next C nosack hocc
      refine ⟨emit_stream C hocc, ?_⟩
      apply occupies_lift (σ := s'.built.plan.seq.val) (by rw [htxseg]; exact C.hseq)
      · dsimp only [conn.Conn.send] at *; omega
      · dsimp only [conn.Conn.send] at *; omega

/-- **`RowRecovery.go_back_pending` across the emit.** -/
theorem emit_go_back_pending
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    GoBackPending row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  obtain ⟨issUna, hun, hnm, _, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  have hend := emit_end_val C
  have hseglen := emit_segLen C
  have hmax := C.hcur.max_val
  refine h.go_back_pending.of_sent (fun hf z hz1 hzu hz2 => ?_) (appendOwn_agreed _ _) hent
    C.hcore.send_iss_eq (emit_retry_owed_kept C)
  change row'.incarnation.send.next.val ≤ z at hz1
  change row'.incarnation.send.una.val ≤ z at hzu
  change z < row'.incarnation.send.max.val at hz2
  rw [hmax] at hz2
  have hu' : row'.incarnation.send.una.val = row.incarnation.send.una.val := congrArg UScalar.val hu
  rw [hu'] at hzu
  by_cases hocc : end1 = s'.built.plan.seq
  · rw [C.hcur.next_sent.stays hocc] at hz1
    have hev : end1.val = s'.built.plan.seq.val := congrArg UScalar.val hocc
    refine ⟨C.hfour, hz1, hzu, by dsimp only [conn.Conn.send] at *; omega, Or.inl ?_,
      fun hz hs => ⟨by rw [hiss]; exact hz, ?_⟩⟩
    · unfold occupies
      have hl0 : tx.seg.segLen = 0 := by omega
      rw [hl0, TcpLayerAcceptable.inRange32_eq]
      simp
    · -- no sequence space: no SYN, so our SYNs are unchanged by this segment
      have hsyn0 : tx.seg.isSyn = false := by
        rw [htxseg]
        unfold Segment.isSyn
        rw [C.hsyn]
        cases hb : s'.built.plan.flags.val.testBit 1
        · rfl
        · rw [hb] at hend; simp only [↓reduceIte] at hend; omega
      change (ourSyns (proj (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log))).any
        (·.isSynAck) = false
      rw [hent, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
        TcpLayerTopInv.ourSyns_snoc_sent_keep _ _ hsyn0]
      exact hs
  · have past := C.hcur.next_sent.past hocc
    have from_ := C.hcur.next_sent.from_
    have occ' : 0 < s'.built.plan.text.val ∨
        (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := C.hcur.end_ne.mp hocc
    have una_next := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).una_le_next
    have next_max := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).next_le_max
    have seqGe : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
      C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max occ'
    have hev : end1.val ≠ s'.built.plan.seq.val := fun e => hocc (UScalar.eq_of_val_eq e)
    refine ⟨C.hfour, by dsimp only [conn.Conn.send] at *; omega, hzu,
      by dsimp only [conn.Conn.send] at *; omega, Or.inl ?_, fun hz _ => ?_⟩
    · exact occupies_lift_false (by rw [htxseg]; exact C.hseq)
        (by dsimp only [conn.Conn.send] at *; omega)
        (by dsimp only [conn.Conn.send] at *; omega)
    · exfalso
      have hz' : z = row.incarnation.send.iss.val := hz
      dsimp only [conn.Conn.send] at *
      omega

#print axioms emit_go_back
#print axioms emit_go_back_pending
end TcpLayerTopStreamGoBack
