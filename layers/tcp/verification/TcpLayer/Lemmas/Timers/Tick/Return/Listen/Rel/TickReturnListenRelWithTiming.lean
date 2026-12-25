import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Lemmas.Timers.Tick.Close.Records
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopTimersTickCloseRecords
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept idleKept_fields)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickRto (clearLimitedTransmit)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickReturnListenStep (listenOf retListenEvs SynRetryMatches)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickReturnListenRel

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # Phase 4 (`TcpLayerTopTimersTickReturnListenRel`): the arrival tick of an R2 return to LISTEN

RFC 9293 section 3.10.7.4 and section 3.8.3: the arrival tick (`Tcp.tick_row_for_take`) of a
passively opened SYN-RECEIVED row whose SYN,ACK went unacknowledged until R2
(`ReturnListen`). `Conn::tick` takes the R1 marks and puts the row back in LISTEN
(`TcpLayerTopTimersTickReturnRun.tick_return_listen_run`); `tick_row_for_take` writes it back,
beside any other LISTEN row on the port.

`tick_return_listen_rel`: `TcpTopRel` holds of the host `tick_row_for_take` returns, the log
grown by the return's events (the R1 negative advice, the R1 report when fresh, the expiry, the
deletion `toListenTimeout`), all at the host clock and all the host's own; the slot holds the
LISTEN row (`closed = false`).

The unanswered-probe premise is `hsyn_pa`; the public row-output wrapper derives it from
the row invariant. SYN transmission chronology is derived by the RFC threshold proof.
-/

/-- The LISTEN row is cold for sending only where the row it came from was (`listen_again`
keeps the fields `coldTx` reads, and LISTEN and an empty reassembly queue add nothing). -/
theorem coldTx_listen {Bf Rn : Type} {row row1 : conn.Conn Bf Rn}
    (h : coldTx row1 = true) (hst : row1.state = .Listen)
    (e1 : row1.tos = row.tos) (e2 : row1.hop_limit = row.hop_limit) (e3 : row1.ecn = row.ecn)
    (e4 : row1.agreed = row.agreed) (e5 : row1.send_cold = row.send_cold)
    (e6 : row1.congestion = row.congestion)
    (e7 : row1.early.len.val ≤ row.early.len.val) (e8 : row1.settings.algorithm = row.settings.algorithm) :
    coldTx row = true := by
  unfold coldTx at h ⊢
  rw [e1, e2, e3, e4, e5, e6, e8, hst] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true, false_and, or_false,
    decide_eq_true_eq] at h ⊢
  have : 0 < row1.early.len.val → 0 < row.early.len.val := fun h0 => by omega
  tauto

/-- **The arrival tick of an R2 return to LISTEN.** -/
theorem tick_return_listen_rel_with_timing {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdueBefore : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnListen row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Listen ∧
      ∃ row', SlotSome mem s' at_ row' ∧ (closed = true ↔ row'.state = .Closed) ∧
        (closed = false → row' = row1) ∧
        es = retListenEvs at_ row now (r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
          RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
          NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
          ClosedRecords laws s' at_ row cs cs' ∧
          OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val := by
  have due := hdue.1
  have hop := hdue.2
  have hst := due.syn_received
  have hwake := due.wake_due
  have hno := due.idle_kept
  have hrt := due.retransmit_due
  have hmax := due.outstanding
  have hr2 := due.r2_hit
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdueBefore hslot
  have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hS.row_now_le
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises hS hft
  -- the run of `Conn::tick`
  have hbump : (if now > row.now then now else row.now).val ≤ now.val := by split <;> omega
  obtain ⟨rowI, rowR1, hk, hmark, hla⟩ := tick_return_listen_run _ _ _ _
    { row with now := if now > row.now then now else row.now } row1 now hbump
    ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
    ⟨{ syn_received := hst, wake_due := hwake, idle_kept := hno,
        retransmit_due := hrt, outstanding := hmax, r2_hit := hr2 }, hop⟩ hrun
  obtain ⟨kao, kaf, ackOwed, ackAt, idleDeadlines, -, rfl⟩ := idleKept_eq hk
  rcases idleDeadlines with ⟨ka, ut, it, wt⟩
  set rowI : conn.Conn Bf Rn := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn) with
    incarnation.keep_alive_owed := kao, incarnation.keep_alive_from := kaf,
    incarnation.ack_owed := ackOwed,
    incarnation.timers := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn).timers with ack := ackAt, idle := it, wake := wt },
    incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } with hrowI_def
  have hr1hit : R1Hit rowI now := r1Hit_of_r2Hit (row := row) hr2
  have hR1 := hmark.1 hr1hit
  subst hR1
  obtain ⟨rs, hla', hrs1, _⟩ := TcpLayerTopHandshakeSynRecvClassifyAck.passive_back_to_listen_row_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
  rw [hla] at hla'
  obtain rfl := ok_inj hla'
  set opened := clearLimitedTransmit rowI
  set cm : U8 := if rowI.retrans.r1_advised then opened.cold_mask else opened.cold_mask ||| conn.COLD_RX
    with hcm_def
  -- the LISTEN row's cold mask
  have before : ColdMaskSound rowI := hS.cold_mask_sound
  have sound := TcpLayerTopTimersTickCloseR2Row.coldMaskSound_clearLimitedTransmit rowI before
  have hcold : ColdMaskSound (listenOf rowI rs cm) :=
    TcpLayerTopTimersTickCloseR2Row.coldMaskSound_r2_cleared (row := opened) sound
      (~~~conn.COLD_DEFERRED)
      (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_TX_eq]; decide)
      (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_RX_eq]; decide) rfl
      (fun ht => coldTx_listen (row := opened) ht rfl rfl rfl rfl rfl rfl rfl (Nat.zero_le _) rfl)
      (fun ha hr => TcpLayerTopTimersTickCloseRow.coldRx_close_row (row := opened) hr rfl rfl
        (Nat.le_refl _) hrs1 (by rw [ha]; rfl) rfl rfl rfl rfl)
  have hk' : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI
      now := hk
  -- `tick_row_for_take` writes the LISTEN row back
  have hTR : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now (listenOf rowI rs cm) := by
    unfold TickRun
    dsimp only
    have hc : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (now = seq.FAR ∧ row.incarnation.tw_at_far = true) := Or.inl hwake
    simp only [hc, ↓reduceIte]
    exact hrun
  rw [tick_row_for_take_spec mem s at_ now row _ back hmut hTR] at htick
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
  have hup0 := slotUpdate_raise (laws := laws) (row1 := listenOf rowI rs cm) hmut
  obtain ⟨⟨hrel, hat, hown, post⟩, timing⟩ :=
    TcpLayerTopTimersTickReturnListenStep.return_listen_keep_step_onTime hRel hR hRows hnb hdueBefore
      hnow hslot hmut hst hop hmax retry hr2 hno hk' hrs1 hcold hrt hsyn_pa
  obtain ⟨postCs, postReads, postRows, postNb, postDue, sameOther⟩ := post
  exact ⟨_, hrel, hat, hown, rfl, rfl, rfl, listenOf rowI rs cm,
    (slot_cases hup0 hslot at_ _).2 (Or.inl ⟨rfl, rfl⟩), ⟨fun h0 => (by cases h0),
      fun h0 => (by cases h0)⟩, fun _ => rfl, rfl, postCs, postReads, postRows, postNb, postDue,
    ⟨sameOther, fun r present => by
      rcases (slot_cases hup0 hslot at_ r).1 present with ⟨_, same⟩ | ⟨moved, _⟩
      · exact RowEnd.of_listen (by rw [same]; rfl)
      · exact (moved rfl).elim⟩, timing⟩

#print axioms tick_return_listen_rel_with_timing

end
end TcpLayerTopTimersTickReturnListenRel
