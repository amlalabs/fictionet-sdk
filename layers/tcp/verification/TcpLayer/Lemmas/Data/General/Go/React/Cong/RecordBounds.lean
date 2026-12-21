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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Step.SameAckCongestionStep
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has

/-! # TcpLayerTopDataGeneralGoReactCong: the record's bounds from the actual ACK check -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
  TcpLayerTopDataRfcLossHost
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

section SameAckBounds
open TcpProtoSpec.HostForm
open TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralRxBridge (SegRel)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A processed arrival without text, SYN or FIN that acknowledges SND.UNA with
data in flight and carries the last window heard is a duplicate ACK of RFC 5681
section 2. -/
theorem same_ack_isDuplicateAck (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hiu : c.send.iss.val < c.send.una.val)
    (hflight : c.send.una.val < c.send.max.val)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hempty : x.seg.data.isEmpty = true)
    (huna : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hseen : c.has_rx_ack_window = true)
    (hwindow : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val) :
    isDuplicateAck inc.agreed inc.proto x = true := by
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    have hlt : c.send.iss.val < c.send.max.val :=
      Nat.lt_of_le_of_lt env.iss_le_una hflight
    rw [(hm.snd_sync hft hlt).1]; rfl
  have hwindow' := (hm.rx_ack_window_sync hft).symm
  simp only [hseen, ite_true, ← hwindow] at hwindow'
  have hdiff : (UInt32.ofNat c.send.max.val - UInt32.ofNat c.send.una.val).toNat =
      c.send.max.val - c.send.una.val :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max
      (by have := env.flight_le; omega)
  have hne : (sndState inc.agreed inc.proto).una ≠ (sndState inc.agreed inc.proto).nxt := by
    intro he
    rw [env.snd_una, env.snd_nxt] at he
    rw [he, UInt32.sub_self] at hdiff
    simp at hdiff
    omega
  have hsa : (sndState inc.agreed inc.proto).synAcked = true := by
    rw [(hm.snd_sync hft (Nat.lt_trans hiu hflight)).2.2.2.1]
    exact decide_eq_true hiu
  have hack_una := huna.trans env.snd_una.symm
  rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss hsa hsyn hfin]
  simp only [hempty, hack_una, hwindow', beq_self_eq_true, Bool.and_true, bne_iff_ne]
  exact hne

/-- The SACK entry's congestion values against the row the ACK check started
from and the last congestion record `pc` of the log (`pc` holds the row's
values): the row was outside recovery with `recover` covered and data in
flight, the scoreboard after the ACK has its lost edge above SND.UNA, and the
new values are those of a loss detection (RFC 6675 section 5; RFC 5681
equation (4)): fast recovery up to SND.MAX, ssthresh at most the loss
threshold of the flight, cwnd at most ssthresh or at most the old cwnd, and
the successive-loss cap (RFC 5681 section 4.3) when SND.UNA lies in the
previous loss window. -/
def SameAckSackEntry (c : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (sacked : assemble.Runs E) (next : congestion.Congestion)
    (pc : CongestionVars) : Prop :=
  c.congestion.recovery = .None ∧ c.congestion.recover.val ≤ c.send.una.val - 1 ∧
  c.send.una.val < c.send.max.val ∧
  ((c.agreed.sack = .On ∧
      (3 ≤ c.send_cold.sack_dups.val ∨
        (3 ≤ c.send_cold.sack_dups.val + 1 ∧
          ∃ (mw : U64) (inspect : Bool) (c1 : conn.Conn B E),
            arrive.Conn.ingest_sack_blocks iR iM eR eM
              ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
              sack sack_len inspect c.send.una = ok (true, c1)))) ∨
    ∃ edge, assemble.Runs.lost_edge eR eM sacked c.congestion.mss = ok edge ∧
      c.send.una.val < edge.val) ∧
  next.recovery = .Fast ∧ next.recover.val = c.send.max.val - 1 ∧
  next.ssthresh.val ≤ lossThresholdFor (TcpLayerTopCloseArriveUnaSpec.isCubic c.settings.algorithm)
    (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
  next.cwnd.val ≤ next.ssthresh.val ∧
  (TcpLayerTopCloseArriveUnaSpec.PrevLossCap c = true →
    next.ssthresh.val ≤ max (pc.ssthresh - 1) (2 * c.congestion.mss.val) ∧
    next.cwnd.val ≤ (match c.settings.algorithm with
      | .Reno => max (pc.cwnd / 2) c.congestion.mss.val
      | .Cubic => if pc.cwnd > c.congestion.mss.val then pc.cwnd - 1 else pc.cwnd))

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveUnaSpec in
/-- The congestion values a same-ACK arrival leaves in the row that `arrive_ack_with`
returns, against the last congestion record of the log, when the arrival starts no
fast retransmit on its third duplicate ACK (`hquiet`). The SMSS is kept. Either the
arrival is quiet: the recovery state is kept, ssthresh does not grow, and cwnd does
not grow, or grows by at most one SMSS on a duplicate ACK in fast recovery or a loss
episode; or the SACK check enters fast recovery (RFC 6675 section 5), a loss
reaction with the values `SameAckSackEntry` names. Read from `same_ack_congestion`
and the row's `cong_sync`. -/
theorem same_ack_record_bounds (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg x.seg)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val → x.seg.header.flags.fin = false →
      ¬ (seg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c seg.window)) :
    ∃ pc, congestionNow (entries inc.log) = some pc ∧
      pc.cwnd = c.congestion.cwnd.val ∧ pc.ssthresh = c.congestion.ssthresh.val ∧
      pc.smss = c.congestion.mss.val ∧
      c2.congestion.mss = c.congestion.mss ∧
      ((c2.congestion.recovery = c.congestion.recovery ∧
        c2.congestion.ssthresh.val ≤ pc.ssthresh ∧
        c2.congestion.cwnd.val ≤ pc.cwnd + c2.congestion.mss.val ∧
        (c2.congestion.cwnd.val ≤ pc.cwnd ∨
          (isDuplicateAck inc.agreed inc.proto x = true ∧
            (inRecovery inc.agreed (entries inc.log) = true ∨
              (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
            c2.congestion.cwnd.val ≤ pc.cwnd + c2.congestion.mss.val))) ∨
       SameAckSackEntry (iR := iR) (iM := iM) (eR := eR) (eM := eM) c sack sack_len c2.sacked c2.congestion pc) := by
  have hft : HasFourTuple c.state := by rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, -, -, -, -, hfast, -⟩ := hm.cong_sync hft hestL
  obtain ⟨position, lifted, unadvanced, same⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  obtain ⟨cg, c3, hframe, -, hdupq, hnodup, hentry, _⟩ := same_ack_congestion lwE env.sacked hlim env.cong
    env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim) env.state hgo
    lifted unadvanced
  have fmss := hframe.mss_kept
  have frec := hframe.recover_kept
  have frecov := hframe.recovery_kept
  have fdup := hframe.duplicate_acks_kept
  have fcw := hframe.cwnd_le
  have fss := hframe.ssthresh_le
  -- the duplicate stage's values against the row's
  have hstage : c3.mss = c.congestion.mss ∧ c3.recovery = c.congestion.recovery ∧
      c3.recover = c.congestion.recover ∧ c3.ssthresh.val ≤ c.congestion.ssthresh.val ∧
      c3.cwnd.val ≤ c.congestion.cwnd.val + c3.mss.val ∧
      (c3.cwnd.val ≤ c.congestion.cwnd.val ∨
        (isDuplicateAck inc.agreed inc.proto x = true ∧ cg.recovery = .Fast)) ∧
      (c3.recovery ≠ .Fast → c3.cwnd.val ≤ c.congestion.cwnd.val) := by
    by_cases hA : position = c.send.una ∧ seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window
    · obtain ⟨positionEq, hA⟩ := hA
      -- `duplicate` handles no `<FIN>`
      have hfin : x.seg.header.flags.fin = false := by
        have readFin := TcpLayerArrive.has_fin seg.flags
        rw [TcpLayerHas.has_eq, ← hseg.flags] at readFin
        exact (TcpLayerArrive.ok_inj readFin).symm.trans hA.2.1
      have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        rintro ⟨g1, g2, g3⟩
        apply hquiet (same.mpr positionEq) hfin
        refine ⟨hA.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, ?_, ?_, ?_⟩
        · rw [← frecov]; exact g1
        · rw [← fdup]; exact g2
        · rw [← frec]; exact g3
      obtain ⟨heq, -, hle, hnf, -⟩ := hdupq positionEq hiu hA hng
      have hm3 : c3.mss = c.congestion.mss := by rw [heq, fmss]
      have hr3 : c3.recovery = c.congestion.recovery := by rw [heq, frecov]
      have hv3 : c3.recover = c.congestion.recover := by rw [heq, frec]
      have hs3 : c3.ssthresh = cg.ssthresh := by rw [heq]
      refine ⟨hm3, hr3, hv3, by rw [hs3]; exact fss, by rw [hm3]; rw [fmss] at hle; omega, ?_,
        fun hn => by rw [hnf (by rw [frecov, ← hr3]; exact hn)]; exact fcw⟩
      by_cases hcf : cg.recovery = .Fast
      · right
        have hempty : x.seg.data.isEmpty = true := by
          have h := hseg.text
          rw [hA.1] at h
          simp only [List.isEmpty_iff]
          exact List.eq_nil_of_length_eq_zero h.symm
        have hwin : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val := by
          rw [hseg.window, hA.2.2.2.2]
        exact ⟨same_ack_isDuplicateAck lwB lwE env hm hft hiu hA.2.2.1 hact hack hsyn hfin hempty (same.mpr positionEq)
          hA.2.2.2.1 hwin, hcf⟩
      · left
        rw [hnf hcf]; exact fcw
    · obtain ⟨heq, hle⟩ := hnodup (fun ack _ tests => hA ⟨ack, tests⟩)
      have hm3 : c3.mss = c.congestion.mss := (congrArg (·.mss) heq).trans fmss
      have hr3 : c3.recovery = c.congestion.recovery := (congrArg (·.recovery) heq).trans frecov
      have hv3 : c3.recover = c.congestion.recover := (congrArg (·.recover) heq).trans frec
      have hs3 : c3.ssthresh = cg.ssthresh := congrArg (·.ssthresh) heq
      exact ⟨hm3, hr3, hv3, by rw [hs3]; exact fss, by omega, Or.inl (hle.trans fcw),
        fun _ => hle.trans fcw⟩
  obtain ⟨hm3, hr3, hv3, hs3, hg3, hcw3, hnf3⟩ := hstage
  rcases hentry with ⟨same, -⟩ | ⟨r3, haeq, ⟨pu, pm, pset, pcong, ppls, pple, -⟩, entered,
      r3_pre, d, ece, adv, ns, dupStep, -, -, -, hsackOn, hdupsLe, hnsLearned⟩
  · -- quiet: the duplicate stage's values are the row's
    have hmss2 : c2.congestion.mss = c.congestion.mss := by rw [same, hm3]
    refine ⟨pc, hpc, hpcw, hpss, hpsm, hmss2, Or.inl ⟨by rw [same, hr3], ?_, ?_, ?_⟩⟩
    · rw [same, hpss]; exact hs3
    · rw [same, hpcw]; exact hg3
    · rcases hcw3 with hle | ⟨hdup, hcf⟩
      · left; rw [same, hpcw]; exact hle
      · right
        refine ⟨hdup, hfast.mp (by rw [← frecov]; exact hcf), ?_⟩
        rw [same, hpcw]; exact hg3
  · -- the SACK entry: a loss reaction
    obtain ⟨enone, ecover, eflight, eedge, efast, emss, erecover, ess, ecw, ecap⟩ := entered
    rw [pcong] at enone ecover eedge emss ess ecap
    rw [pu] at ecover eflight eedge ess
    rw [pm] at eflight erecover ess
    rw [pset] at ess ecap
    have hnone : c.congestion.recovery = .None := hr3 ▸ enone
    have hmss2 : c2.congestion.mss = c.congestion.mss := emss.trans hm3
    have hcap : TcpLayerTopCloseArriveUnaSpec.PrevLossCap r3 =
        TcpLayerTopCloseArriveUnaSpec.PrevLossCap c := by
      unfold TcpLayerTopCloseArriveUnaSpec.PrevLossCap
      rw [ppls, pple, pu]
    have hevidence : (c.agreed.sack = .On ∧
        (3 ≤ c.send_cold.sack_dups.val ∨
          (3 ≤ c.send_cold.sack_dups.val + 1 ∧
            ∃ (mw : U64) (inspect : Bool) (c1 : conn.Conn B E),
              arrive.Conn.ingest_sack_blocks iR iM eR eM
                ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
                sack sack_len inspect c.send.una = ok (true, c1)))) ∨
        ∃ edge, assemble.Runs.lost_edge eR eM c2.sacked c.congestion.mss = ok edge ∧
          c.send.una.val < edge.val := by
      rcases eedge with hdups3 | hedge
      · left
        refine ⟨hsackOn, ?_⟩
        cases dupStep with
        | keep _ => exact Or.inl (Nat.le_trans hdups3 hdupsLe)
        | bump_inc _ _ _ hns hlt hadd href =>
          obtain ⟨_, rfl, -⟩ := TcpLayerTopAckStageGate.refresh_gate iR iM eR eM _ _ href
          have hltv : r3_pre.send_cold.sack_dups.val < 3 := hlt
          obtain ⟨nd, hnd, hndv⟩ := TcpLayerAcceptable.ok_of_spec
            (UScalar.add_spec (x := r3_pre.incarnation.send_cold.sack_dups) (y := 1#u8)
              (by scalar_tac))
          rw [hnd] at hadd
          have hndEq := TcpLayerArrive.ok_inj hadd
          have h3 : 3 ≤ c.send_cold.sack_dups.val + 1 := by
            rw [← hndEq] at hdups3
            change 3 ≤ nd.val at hdups3
            rw [hndv] at hdups3
            change 3 ≤ r3_pre.send_cold.sack_dups.val + 1 at hdups3
            omega
          have hl := hnsLearned hns
          rw [haeq] at hl
          exact Or.inr ⟨h3, hl⟩
        | bump_cap _ _ _ _ hge href =>
          obtain ⟨_, rfl, -⟩ := TcpLayerTopAckStageGate.refresh_gate iR iM eR eM _ _ href
          exact Or.inl (Nat.le_trans hge hdupsLe)
      · right; rw [← hm3]; exact hedge
    refine ⟨pc, hpc, hpcw, hpss, hpsm, hmss2, Or.inr ⟨hnone, by rw [← hv3]; exact ecover, eflight,
      hevidence, efast, erecover, ?_, ?_, fun capOn => ?_⟩⟩
    · rw [← hm3]
      exact ess.trans (TcpLayerTopDataProcBurst.loss_threshold_flight_mono _ _ (Nat.sub_le _ _))
    · exact ecw
    · obtain ⟨cs, cw⟩ := ecap (hcap.trans capOn)
      have hcw3' : c3.cwnd.val ≤ c.congestion.cwnd.val := hnf3 (by rw [enone]; intro h; cases h)
      refine ⟨?_, ?_⟩
      · rw [hpss, ← hm3]
        exact cs.trans (max_le_max_right _ (Nat.sub_le_sub_right hs3 _))
      · rw [hpcw, ← hm3]
        refine cw.trans ?_
        cases c.settings.algorithm
        · exact max_le_max_right _ (Nat.div_le_div_right hcw3')
        · show (if c3.cwnd.val > c3.mss.val then c3.cwnd.val - 1 else c3.cwnd.val) ≤
            (if c.congestion.cwnd.val > c3.mss.val then c.congestion.cwnd.val - 1
              else c.congestion.cwnd.val)
          split <;> split <;> omega

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveUnaSpec in
open TcpLayerTopDataGeneralGoReact (ReactionStep) in
/-- The reaction of a same-ACK arrival that starts no fast retransmit, keeps
the recovery state (the quiet branch of `same_ack_record_bounds`; the SACK
entry is the loss reaction `same_ack_sack_entry_step`) and changes the
congestion values: the record `.congestion x.t cv` of the values
the ACK check left (and `cwndReduced` when `reduced`) keeps the endpoint
rules after the receive and its optional urgent report. Composed from
`same_ack_record_bounds`, `congestionStepOk_same_ack` and
`same_ack_congestion_step`. Two premises remain: `hthird`, the RFC 5681
section 3.2 step 2 bound on a third duplicate ACK outside fast recovery and
a loss episode, and `hcwr`, the cause of `cwndReduced`. -/
theorem same_ack_record_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {optUrg : Option Nat} {reduced : Bool}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg x.seg)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val → x.seg.header.flags.fin = false →
      ¬ (seg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c seg.window))
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hthird : isDuplicateAck inc.agreed inc.proto x = true →
      entersFastRecovery inc.agreed (entries inc.log) x = true →
      dupAcks inc.agreed (entries inc.log ++ [Entry.received x m]) = 3 →
      inRecovery inc.agreed (entries inc.log) = false →
      (lossEpisode inc.agreed (entries inc.log)).1 = none →
      c2.congestion.ssthresh.val ≤ lossThresholdFor (cubicOn (entries inc.log))
          (flightSize inc.agreed inc.proto - limitedSent inc.agreed (entries inc.log))
          c2.congestion.mss.val ∧
        c2.congestion.cwnd.val ≤ c2.congestion.ssthresh.val + 3 * c2.congestion.mss.val)
    (hcwr : reduced = true →
      let tr := entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      let cv : CongestionVars :=
        ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩
      ended (proj tr) = false ∧ awaitingRstClose (proj tr) = false ∧
      pendingAbort inc.agreed (proj tr) = false ∧
      (lastAck inc.agreed (proj tr) = true → ourFinAcked inc.agreed (proj tr) = false) ∧
      (timeWait inc.agreed (proj tr) = false ∨ ∃ p x', proj tr = p ++ [.received x'] ∧ x.t = x'.t) ∧
      let tr1 := tr ++ [Entry.congestion x.t cv]
      ∃ j < tr1.length,
        (∀ k, j < k → k < tr1.length → ∀ t', tr1[k]? ≠ some (.wire (.cwndReduced t'))) ∧
        ((∃ t' c pc, tr1[j]? = some (.congestion t' c) ∧ congestionNow (tr1.take j) = some pc ∧
            c.cwnd < pc.cwnd ∧ isRecoveryDeflation inc.agreed (tr1.take j) = false) ∨
         (∃ t', tr1[j]? = some (.timerExpired t')) ∨
         (∃ t' y, tr1[j]? = some (.lossDetected t' y)) ∨
         (∃ x m, tr1[j]? = some (.received x m) ∧
            x.d.action = .process ∧ x.seg.header.flags.ece = true ∧
            ecnMayMark (proj (tr1.take j)) = true ∧
            reducedThisWindow inc.agreed (tr1.take j) = false)))
    (hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log ++ [Entry.received x m])) :
    ReactionStep deviceMtu rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (Entry.congestion x.t
          ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩ ::
        TcpLayerTopDataProcBurst.optCwnd reduced x.t) := by
  obtain ⟨pc, hpc, hpcw, hpss, hpsm, hmss2, hcase⟩ :=
    same_ack_record_bounds lwB lwE env hm hiu hgo hseg hact hack hsyn hnoadv
      (fun h hf => hquiet h hf)
  obtain ⟨-, hss, hgrow, hcw⟩ := hcase.resolve_right (fun entry => by
    obtain ⟨hnone, -, -, -, hfast, -⟩ := entry
    rw [hkept, hnone] at hfast; cases hfast)
  have hproj : proj (entries inc.log) = inc.proto := rfl
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x
    (by rw [env.snd_una]; exact hnoadv)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro _
    rw [env.snd_una, env.snd_nxt, TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max
      (by have := env.flight_le; omega)]
    have := env.flight_le; omega
  have hmss : c2.congestion.mss.val ≤ smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed
      (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) := by
    rw [hmss2]
    cases optUrg with
    | none => exact hsmssCap
    | some n =>
      rw [show entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry (some n) (fun n => Entry.report x.t (.urgent n)) =
          (entries inc.log ++ [Entry.received x m]) ++ [Entry.report x.t (.urgent n)] by simp,
        TcpLayerTopDataGeneralGo.smssCap_snoc_report]
      exact hsmssCap
  have hstep := congestionStepOk_same_ack (a := inc.agreed) (trB := entries inc.log) (x := x) (m := m)
    (optUrg := optUrg)
    (c := ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩)
    hpc (by rw [hproj]; exact hnew) hss (by rw [hproj]; exact hcw) (by rw [hproj]; exact hthird)
  intro offer handed cookie
  refine same_ack_congestion_step rb key net htime (by rw [hproj]; exact hun) (by rw [hproj]; exact hflt)
    hstep hmss (fun pc' hpc' => ?_) (fun pc' hpc' => ?_) hcwr
  · rw [hpc] at hpc'
    obtain rfl := Option.some.inj hpc'
    show c2.congestion.mss.val ≤ pc.smss
    exact Nat.le_of_eq (by rw [hpsm, hmss2])
  rw [hpc] at hpc'
  obtain rfl := Option.some.inj hpc'
  exact hgrow

end SameAckBounds

#print axioms same_ack_isDuplicateAck

#print axioms same_ack_record_bounds

#print axioms same_ack_record_step

end TcpLayerTopDataGeneralGoReactCong
