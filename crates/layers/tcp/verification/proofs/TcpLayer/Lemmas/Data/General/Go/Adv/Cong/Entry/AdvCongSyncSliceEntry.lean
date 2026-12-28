import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvFastCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvPrevLossFull
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Host.SameAckFields
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckCongSyncSliceThird
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCongCc

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGoAdvCong

section EntryRow

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The SACK entry check after `advance_una_inner`, from the row `x` it ran
on (outside recovery, the duplicate count cleared, SND.UNA at `ack`, SND.MAX
the row `c`'s) to the final row `c2` (the tail keeps the congestion and cold
send state): when `c2` is in fast recovery, the entry fired, and the new
episode's budget is bounded by the data flight SND.MAX - `ack` without the
FIN octet of `c` (`x` keeps `c`'s FIN, `hfinX`) in units of `c2`'s largest
flight segment (the entry keeps it). -/
theorem entry_core {c x d c2 : conn.Conn B E} {ece : Bool} {ack : U64}
    (hmssX : x.congestion.mss.val ≤ 65535)
    (hrecX : x.congestion.recovery = .None)
    (hdupX : x.congestion.duplicate_acks = 0#u64)
    (huna : x.send.una = ack) (hmax : x.send.max = c.send.max)
    (hadv : c.send.una.val < ack.val)
    (tail : CcKeep d c2) (hentered : c2.congestion.recovery = .Fast)
    {adv : Bool}
    (branch : d.congestion = x.congestion ∨ (∃ ns, arrive.Conn.enter_sack_recovery iR iM eR eM x ece adv ns = ok d ∧
      TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
        x x.sacked d.congestion))
    (hfinX : x.send.fin = c.send.fin) :
    c2.congestion.mss = x.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
      c2.congestion.round_end = x.congestion.round_end ∧
      c2.congestion.recover.val = c.send.max.val - 1 ∧
      x.congestion.recover.val + 1 ≤ ack.val ∧ ack.val < c.send.max.val ∧
      c2.send_cold.loss_flight.val = c.send.max.val - ack.val ∧
      c2.send_cold.ep_seg_sent.val = 0 ∧
      c2.send_cold.prev_loss_start = x.send_cold.prev_loss_start ∧
      c2.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧
      (1 < c2.send_cold.ep_seg_budget.val →
        0 < c2.send_cold.largest_flight_segment.val ∧
        c2.send_cold.ep_seg_budget.val ≤ max ((((c.send.max.val - ack.val) -
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen c ack c.send.max + c2.send_cold.largest_flight_segment.val - 1) /
            c2.send_cold.largest_flight_segment.val) / 2) 1) ∧
      (adv = true → c2.recovery_exit = some ⟨x.congestion.cwnd, x.congestion.ssthresh,
        x.congestion.mss⟩) ∧
      c2.settings = x.settings := by
  obtain ⟨tcong, tcold, -, texit, tset⟩ := tail
  rcases branch with same | ⟨ns, run, sec⟩
  · rw [tcong, same, hrecX] at hentered
    cases hentered
  have hne : d.congestion.recovery ≠ x.congestion.recovery := by
    intro same
    have h1 := sec.2.2.2.2.1
    rw [same, hrecX] at h1
    cases h1
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := enter_sack_recovery_entered hmssX run hne
  obtain ⟨-, s2, s3, -, -, s6, s7, -⟩ := sec
  rw [huna, hmax] at s3
  rw [hmax] at s7
  refine ⟨by rw [tcong]; exact s6, by rw [tcong, k1, hdupX], by rw [tcong, k2], by rw [tcong]; exact s7,
    ?_, s3, ?_, by rw [tcold]; exact k4, by rw [tcold]; exact k5, by rw [tcold]; exact k6, ?_,
    fun hadv' => by rw [texit]; exact k9 hadv',
    by
      obtain ⟨_, _, _, _, hset, _⟩ :=
        TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong_with_epoch hmssX run
      exact tset.trans hset⟩
  · rw [huna] at s2
    omega
  · rw [tcold, k3, huna, hmax]
  · intro hgt
    rw [tcold] at hgt ⊢
    rw [k8]
    obtain ⟨hpos, hb⟩ := k7 hgt
    rw [huna, hmax, TcpLayerTopCloseArriveCcSpec.recoveryFinLen_congr hfinX] at hb
    exact ⟨hpos, budget_drop_syn hb⟩

#print axioms entry_core

/-- The row the ACK check leaves when the advancing ACK to `ack` takes the
SACK entry (`advEntered`), from fast recovery after a full ACK or from
outside it, ECN-Echo taken or not, for either controller: fast recovery at
SND.MAX, the duplicate count cleared, SMSS kept, `round_end` kept or at
SND.MAX, `recover` covered by `ack` before the entry, the loss flight
SND.MAX - `ack`, no segment of the new round sent, and the previous loss
window the advance left (`finish_fast_recovery`'s after a full ACK,
`prevAfter` outside fast recovery); and the row `x` the SACK check ran on (SND.UNA
at `ack`, SND.MAX and SMSS of `c`, the scoreboard `c2` keeps) with the entry's
`SackEntryCong` facts against it (`entry_sec`). -/
theorem adv_entry_row (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    {step : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hcms : ColdMaskSound c)
    (hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64)
    (hent : advEntered c c2 ack) :
    c2.congestion.recovery = .Fast ∧
      c2.congestion.mss = c.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
      (c2.congestion.round_end.val = c.congestion.round_end.val ∨
        c2.congestion.round_end.val = c.send.max.val) ∧
      c2.congestion.recover.val = c.send.max.val - 1 ∧
      c.congestion.recover.val + 1 ≤ ack.val ∧ ack.val < c.send.max.val ∧
      c2.send_cold.loss_flight.val = c.send.max.val - ack.val ∧
      c2.send_cold.ep_seg_sent.val = 0 ∧
      (c.congestion.recovery = .Fast →
        c2.send_cold.prev_loss_start = ack ∧
        c2.send_cold.prev_loss_end.val =
          (if ack.val < c.send.max.val then
            max (ack.val + max c.send_cold.loss_flight.val 1) c.send.max.val else 0)) ∧
      (c.congestion.recovery ≠ .Fast →
        c2.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
        c2.send_cold.prev_loss_end = prevAfter c.send_cold.prev_loss_end ack c.send.max) ∧
      (1 < c2.send_cold.ep_seg_budget.val →
        0 < c2.send_cold.largest_flight_segment.val ∧
        c2.send_cold.ep_seg_budget.val ≤ max ((((c.send.max.val - ack.val) -
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen c ack c.send.max + c2.send_cold.largest_flight_segment.val - 1) /
            c2.send_cold.largest_flight_segment.val) / 2) 1) ∧
      (∃ x : conn.Conn B E, x.send.una = ack ∧ x.send.max = c.send.max ∧
        c2.sacked = x.sacked ∧ x.congestion.mss = c.congestion.mss ∧
        TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
          x x.sacked c2.congestion ∧
        c2.send_cold.prev_loss_start = x.send_cold.prev_loss_start ∧
        c2.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧
        c2.recovery_exit = some ⟨x.congestion.cwnd, x.congestion.ssthresh, x.congestion.mss⟩ ∧
        c2.settings = x.settings) := by
  obtain ⟨hentered, hnp⟩ := hent
  have hmss : c.congestion.mss.val ≤ 65535 := hwfc.1
  by_cases hf : c.congestion.recovery = .Fast
  · have hgt : c.congestion.recover.val < ack.val := by
      by_contra h
      exact hnp ⟨hf, by omega⟩
    obtain ⟨ece, x, d, -, full, -, xuna, xmax, -, xsk, tail, branch, -, xfin, _⟩ :=
      adv_ack_fast_cases lwE hsacked hlim hwfc notSynReceived notTimeWait
        hiu hgo hlift hadv hle hf hcms (hsum hf)
    obtain ⟨f1, f2, f3, f4, f5, -, -, f8, f9, -⟩ := full hgt
    have branch' : d.congestion = x.congestion ∨ _ := branch.imp (fun ⟨_, _, h⟩ => by rw [h]) id
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ :=
      entry_core (by rw [f3]; exact hmss) f1 f4 xuna xmax hadv tail hentered branch' xfin
    refine ⟨hentered, r1.trans f3, r2, Or.inr (by rw [r3, f5]), r4, by rw [← f2]; exact r5, r6, r7,
      r8, fun _ => ⟨r9.trans f8, by rw [r10]; exact f9⟩, fun h => absurd hf h, r11,
      x, xuna, xmax, xsk, f3, entry_sec f1 tail hentered branch', r9, r10, r12 rfl, r13⟩
  by_cases hE : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true
  · obtain ⟨ce, x, d, frame, -, round, xcong, xcold, xuna, xmax, -, xsk, tail, branch, -, xfin, -⟩ :=
      TcpEffect.ackCongestion_of_past_iss (ack := ack) hiu ▸ adv_ack_congestion_cases_ece lwE (Nat.le_of_lt hiu) hsacked hlim hwfc
        notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hf hE.1 hE.2
    obtain ⟨m1, m2, -⟩ := frame
    have branch' : d.congestion = x.congestion ∨ _ := branch.imp (fun ⟨_, _, h⟩ => by rw [h]) id
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ :=
      entry_core (by rw [xcong]; show ce.mss.val ≤ 65535; rw [m1]; exact hmss)
        (by rw [xcong]) (by rw [xcong]) xuna xmax hadv tail hentered branch' xfin
    refine ⟨hentered, by rw [r1, xcong]; exact m1, r2, ?_, r4,
      by rw [xcong] at r5; rw [← m2]; exact r5, r6, r7, r8, fun h => absurd h hf,
      fun _ => ⟨r9.trans xcold.2.2.2.1, r10.trans xcold.2.2.2.2⟩, r11,
      x, xuna, xmax, xsk, by rw [xcong]; exact m1,
      entry_sec (by rw [xcong]) tail hentered branch', r9, r10, r12 rfl, r13⟩
    rw [r3, xcong]
    rcases round with h | h
    · exact Or.inl (congrArg UScalar.val h)
    · exact Or.inr (congrArg UScalar.val h)
  · have hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false := by
      cases hk : c.agreed.ecn
      · exact Or.inl rfl
      · right
        cases h2 : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece
        · rfl
        · exact absurd ⟨hk, h2⟩ hE
    obtain ⟨_, _, r, cg, x, d, step, xcong, xcold, -, xuna, xmax, -, xsk, tail, branch, -, -, -, -, xfin⟩ :=
      TcpEffect.ackCongestion_of_past_iss (ack := ack) hiu ▸ adv_ack_congestion_cases_cc lwE (Nat.le_of_lt hiu) hsacked hlim hmss
        notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hf hnoece hcms
    have shape : cg.mss = c.congestion.mss ∧ cg.recover = c.congestion.recover ∧
        cg.recovery = .None ∧ cg.duplicate_acks = 0#u64 ∧
        (cg.round_end.val = c.congestion.round_end.val ∨ cg.round_end.val = c.send.max.val) := by
      rcases step with hopen | ⟨-, hshape⟩
      · obtain ⟨heq, -, -, -, hround⟩ := open_ack_hyAcked_step hopen
        refine ⟨by rw [heq], by rw [heq], by rw [heq], by rw [heq], ?_⟩
        rcases hround with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl (congrArg UScalar.val h)
        · exact Or.inr h
      · have hs := hshape.of_hyAcked
        exact ⟨by rw [hs.1], by rw [hs.1], by rw [hs.1], by rw [hs.1],
          Or.inl (by rw [hs.1])⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := shape
    have branch' := branch.imp And.left id
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ :=
      entry_core (by rw [xcong, g1]; exact hmss)
        (by rw [xcong]; exact g3) (by rw [xcong]; exact g4) xuna xmax hadv tail hentered branch' xfin
    refine ⟨hentered, by rw [r1, xcong]; exact g1, r2, by rw [r3, xcong]; exact g5, r4,
      by rw [xcong, g2] at r5; exact r5, r6, r7, r8, fun h => absurd h hf,
      fun _ => ⟨r9.trans xcold.2.2.2.1, r10.trans xcold.2.2.2.2⟩, r11,
      x, xuna, xmax, xsk, by rw [xcong]; exact g1,
      entry_sec (by rw [xcong]; exact g3) tail hentered branch', r9, r10, r12 rfl, r13⟩

#print axioms adv_entry_row

/-- **No CUBIC epoch after an advancing SACK entry**: the ACK check that takes the SACK entry on
an advancing ACK (`advEntered`) leaves no active CUBIC epoch, given the row's own `cubic_sync`
(an active epoch only under CUBIC, outside fast recovery). From fast recovery the epoch was not
active before; with ECN-Echo an active epoch keeps the row outside fast recovery; otherwise an
active epoch means the entry did not run. -/
theorem adv_entry_epoch_off (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    {step : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hcms : ColdMaskSound c)
    (hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64)
    (hepo : c.cc.cubic.epoch_active = true →
      c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast)
    (hent : advEntered c c2 ack) :
    c2.cc.cubic.epoch_active = false := by
  cases hact : c2.cc.cubic.epoch_active with
  | false => rfl
  | true =>
  exfalso
  obtain ⟨hentered, hnp⟩ := hent
  have hmss : c.congestion.mss.val ≤ 65535 := hwfc.1
  by_cases hf : c.congestion.recovery = .Fast
  · obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, epoch, -⟩ :=
      adv_ack_fast_cases lwE hsacked hlim hwfc notSynReceived notTimeWait
        hiu hgo hlift hadv hle hf hcms (hsum hf)
    exact (hepo (epoch hact)).2 hf
  by_cases hE : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true
  · obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, epoch, -⟩ :=
      adv_ack_congestion_cases_ece lwE (Nat.le_of_lt hiu) hsacked hlim hwfc
        notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hf hE.1 hE.2
    exact (epoch (fun e => (hepo e).1) hact).2.2 hentered
  · have hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false := by
      cases hk : c.agreed.ecn
      · exact Or.inl rfl
      · right
        cases h2 : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece
        · rfl
        · exact absurd ⟨hk, h2⟩ hE
    obtain ⟨_, _, _, cg, x, d, step, xcong, -, -, -, -, -, -, tail, -, -, -, -, epoch, -⟩ :=
      adv_ack_congestion_cases_cc lwE (Nat.le_of_lt hiu) hsacked hlim hmss
        notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hf hnoece hcms
    have hdx : d.congestion = x.congestion := (epoch (fun e => (hepo e).1) hact).1
    have hcg : cg.recovery = .None := by
      rcases step with hopen | ⟨-, hshape⟩
      · obtain ⟨heq, -, -, -, -⟩ := open_ack_step hopen
        rw [heq]
      · rw [hshape.1]
    have h1 : c2.congestion.recovery = cg.recovery := by
      rw [tail.1, hdx, xcong]
    rw [h1, hcg] at hentered
    cases hentered

#print axioms adv_entry_epoch_off

end EntryRow

section EntryCongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoSameAckCong (CongCwnd congCwnd_isReaction congCwnd_of_quiet_rs
  dupAcks_append_congCwnd lossEpisode_append_congCwnd rtoRecoveryPoint_append_congCwnd
  dupAcks_snoc_lossDetected rtoRecoveryPoint_snoc_lossDetected lossEpisode_snoc_lossDetected
  caGrowth_after_loss sent_index_before avoid_step sum_range_add foldl_max_range_add
  get_at_arrival get_after_arrival take_after_arrival index_split)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopDataGeneralClassify (OpenEnv)

variable {B E : Type}

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `RowMatchesInc.cong_sync` of the processed row after an advancing ACK that
takes the SACK entry (RFC 6675 section 5), for the record's new log
`inc.log ++ .received x m :: headEs ++ entryReaction`. The log: the receive
ends any loss episode (it covers `recover`), and the loss detection starts
one at SND.NXT with the flight SND.NXT - SND.UNA. The row facts are
`adv_entry_row`'s. One premise about the new episode, as
`same_ack_cong_sync_third`'s: `hbudget`, the segment budget
`init_recovery_budget` sets against the log's outstanding segments. `hprevL`: the
previous loss window the receive leaves (`adv_prev_loss` or
`adv_prev_loss_finish`). -/
theorem adv_cong_sync_entry
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    {reduced : Bool}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true) (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hadv : c.send.una.val < c'.send.una.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hguard : c.congestion.recover.val + 1 ≤ c'.send.una.val)
    (hlt : c'.send.una.val < c.send.max.val)
    (hmax : c'.send.max = c.send.max) (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hmss : c'.congestion.mss = c.congestion.mss)
    (hdup : c'.congestion.duplicate_acks = 0#u64)
    (hrecovery : c'.congestion.recovery = .Fast)
    (hrecover : c'.congestion.recover.val = c.send.max.val - 1)
    (hround : c'.congestion.round_end.val = c.congestion.round_end.val ∨
      c'.congestion.round_end.val = c.send.max.val)
    (hlf : c'.send_cold.loss_flight.val = c.send.max.val - c'.send.una.val)
    (hsent : c'.send_cold.ep_seg_sent.val = 0)
    (hprevL : rowPreviousLoss c' (procInc inc (Entry.received x m :: headEs t optRtt optUrg)))
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed
        (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) / 2) 1) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        entryReaction c' t reduced))) := by
  dsimp only [Fld.holds]
  intro _ _
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg
  set cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  set ld : Entry Msg := Entry.lossDetected t (UInt32.ofNat c'.send.una.val) with hldd
  set q : List (Entry Msg) :=
    Entry.congestion t cv :: TcpLayerTopDataProcBurst.optCwnd reduced t with hqd
  set rx : Entry Msg := Entry.received x m with hrxd
  have hreact : entryReaction c' t reduced = ld :: q := rfl
  rw [hreact]
  have hqC : ∀ e ∈ q, CongCwnd e := congCwnd_of_quiet_rs (Or.inr ⟨t, reduced, rfl⟩)
  have hqR : ∀ e ∈ q, e.isReaction = true := fun e he => congCwnd_isReaction (hqC e he)
  have hq3H : ∀ e ∈ hs, Quiet3 e ∧ ∀ t c, e ≠ .congestion t c := headEs_quiet3 t optRtt optUrg
  have hneuH : ∀ e ∈ hs, Neutral e := fun e he => (hq3H e he).1.neutral
  -- the log and its projection
  set pre : List (Entry Msg) := tr ++ rx :: hs with hpred
  have hent : entries (procInc inc (rx :: (hs ++ ld :: q))).log = tr ++ rx :: (hs ++ ld :: q) :=
    procInc_entries _ _
  have hagr : (procInc inc (rx :: (hs ++ ld :: q))).agreed = inc.agreed := rfl
  have hRE : ∀ e ∈ hs ++ ld :: q, TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact headEs_reactEntry t optRtt optUrg e he
    · rcases List.mem_cons.mp he with he | he
      · rw [hldd] at he
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, he⟩)))
      · rcases hqC e he with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
        · exact Or.inr (Or.inr (Or.inl ⟨_, _, h⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩)))
        · exact Or.inr (Or.inl ⟨_, _, h⟩)
  have hproto : (procInc inc (rx :: (hs ++ ld :: q))).proto =
      inc.proto ++ [.received x] ++ proj (hs ++ ld :: q) :=
    TcpLayerTopDataGeneralGoAckObs.proto_procInc _ _ _ _
  rw [hent, hproto, hagr]
  have hproj : proj tr = inc.proto := rfl
  have hprojH : proj hs = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases (hq3H e he).1 with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hprojPre : proj pre = inc.proto ++ [.received x] := by
    rw [hpred, show tr ++ rx :: hs = (tr ++ [rx]) ++ hs by simp,
      TcpLayerTopDataRfc.proj_append, TcpLayerTopDataRfc.proj_append, hprojH, List.append_nil,
      hproj]
    rfl
  have hRS : ∀ e ∈ hs ++ ld :: q, ∀ s n, e ≠ .sent s n := by
    intro e he s n h
    rcases hRE e he with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
      (rw [h] at h'; cases h')
  have hRR : ∀ e ∈ hs ++ ld :: q, ∀ x' m', e ≠ .received x' m' := by
    intro e he x' m' h
    rcases hRE e he with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
      (rw [h] at h'; cases h')
  have hsplit : tr ++ rx :: (hs ++ ld :: q) = (pre ++ [ld]) ++ q := by simp [hpred]
  have hpreSplit : pre = (tr ++ [rx]) ++ hs := by simp [hpred]
  -- the old row's field
  obtain ⟨-, o2, o3, -, -, o6, o7, -, -, -, -, o12⟩ := hm.cong_sync hft hestL
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    rw [(hm.snd_sync hft (by have := env.una_le_max; have := env.iss_le_una; omega)).1]; rfl
  have hflt := env.flight_le
  -- the receive ends any loss episode: it covers `recover`
  have hloss1 : (lossEpisode inc.agreed (tr ++ [rx])).1 = none :=
    lossEpisode_none_after_ack_cover env hm hft hestL hnew huna' hguard (Nat.le_of_lt hlt)
  have hlossPre : lossEpisode inc.agreed pre = lossEpisode inc.agreed (tr ++ [rx]) := by
    rw [hpreSplit, lossEpisode_append_neutral _ _ _ hneuH]
  have hnxtP : (sndState inc.agreed (proj pre)).nxt = UInt32.ofNat c.send.max.val := by
    rw [hprojPre, (TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).2]
    exact env.snd_nxt
  have hissP : (sndState inc.agreed (proj pre)).iss.isSome = true := by
    rw [hprojPre, (TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).1]
    exact hiss
  have hunaP : (sndState inc.agreed (proj pre)).una = UInt32.ofNat c'.send.una.val := by
    rw [hprojPre]; exact huna'
  set ep0 : LossEpisode :=
    { recover := (sndState inc.agreed (proj pre)).nxt,
      segments := outstandingSegments inc.agreed pre,
      flight := if (sndState inc.agreed (proj pre)).iss.isSome then
        ((sndState inc.agreed (proj pre)).nxt - (sndState inc.agreed (proj pre)).una).toNat
        else 0 }
  have hl2 : lossEpisode inc.agreed (pre ++ [ld]) = (some ep0, (lossEpisode inc.agreed pre).2) := by
    rw [hldd]
    exact lossEpisode_snoc_lossDetected _ _ _ _ (by rw [hlossPre]; exact hloss1)
  have hlossE : lossEpisode inc.agreed (tr ++ rx :: (hs ++ ld :: q)) =
      (some ep0, (lossEpisode inc.agreed pre).2) := by
    rw [hsplit, lossEpisode_append_congCwnd _ _ _ hqC, hl2]
  -- the other log observers
  have hdupE : dupAcks inc.agreed (tr ++ rx :: (hs ++ ld :: q)) = 0 := by
    rw [hsplit, dupAcks_append_congCwnd _ _ _ hqC, hldd, dupAcks_snoc_lossDetected, hpreSplit,
      dupAcks_append_neutral _ _ _ hneuH, TcpLayerTopDataProcSnd.dupAcks_snoc_rx, hproj, hnew]
    rfl
  have hrtoE : rtoRecoveryPoint inc.agreed (tr ++ rx :: (hs ++ ld :: q)) = none := by
    rw [hsplit, rtoRecoveryPoint_append_congCwnd _ _ _ hqC, hldd, rtoRecoveryPoint_snoc_lossDetected,
      hpreSplit, rtoRecoveryPoint_append_neutral _ _ _ hneuH]
    exact rtoRecoveryPoint_none_after_ack_cover env hm hft hestL hnew huna' hguard
      (Nat.le_of_lt hlt)
  have hsplit2 : tr ++ rx :: (hs ++ ld :: q) =
      ((pre ++ [ld]) ++ [Entry.congestion t cv]) ++ TcpLayerTopDataProcBurst.optCwnd reduced t := by
    simp [hpred, hqd]
  have hcn : congestionNow (tr ++ rx :: (hs ++ ld :: q)) = some cv := by
    rw [hsplit2]
    cases reduced
    · rw [TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil,
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
    · rw [TcpLayerTopDataProcBurst.optCwnd_true,
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
          (fun _ _ h => by cases h)
          (fun _ _ h => by cases h),
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
  have hrxs : (rxs (inc.proto ++ [.received x] ++ proj (hs ++ ld :: q))).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _
        (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hRE),
      TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  refine ⟨⟨cv, hcn, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hagreed, hmss]; exact o2
  · rw [hagreed, hmss, hends]; exact o3
  · rw [hdupE, hdup]; exact Iff.rfl
  · intro _; rw [hdupE, hdup]; rfl
  · rw [hrecovery, hlossE]; simp
  · rw [hlossE]; intro _; rfl
  · -- the new loss episode
    rw [hlossE]
    intro ep hep
    obtain rfl := Option.some.inj hep
    refine ⟨?_, ?_, ?_, ?_, hbudget, ?_, ?_⟩
    · show (sndState inc.agreed (proj pre)).nxt = _
      rw [hnxtP, hrecover]
      congr 1
      omega
    · show (if _ then _ else _) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hissP), hnxtP, hunaP, hlf]
      exact TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hlt) (by omega)
    · rw [hrecover]; omega
    · rw [hrecover, hmax]; omega
    · intro hpos; omega
    · -- an earlier send is in no running episode at the ACK itself, which ends any
      intro i s n _ hget _ _ hcont _ _
      exfalso
      obtain ⟨hi', -⟩ := sent_index_before hRS (fun _ _ h => by rw [hrxd] at h; cases h) hget
      have hk : (lossEpisode inc.agreed ((tr ++ rx :: (hs ++ ld :: q)).take
          (tr.length + 1))).1.isSome = true :=
        hcont _ (by omega) (by simp [hent])
      have htake : (tr ++ rx :: (hs ++ ld :: q)).take (tr.length + 1) = tr ++ [rx] := by
        simp [List.take_append]
      rw [htake, hloss1] at hk
      cases hk
  · rw [hrtoE]
    exact ⟨fun h => absurd rfl h, fun _ h => by cases h⟩
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast
  · -- the congestion history
    obtain ⟨-, avoid, -⟩ := o12
    refine ⟨?_, ?_, ?_⟩
    · refine rowPreviousLoss_in_episode hprevL ?_ ?_
      · rw [hent, hagr, hlossE, procInc_entries]
        all_goals rfl
      · rw [hent, hagr, hlossE]
        all_goals rfl
    · unfold rowAvoidanceHistory at avoid ⊢
      rw [hent, hagr]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      obtain ⟨hi', hget'⟩ := sent_index_before hRS (fun _ _ h => by rw [hrxd] at h; cases h) hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hss
      rw [hmax] at hy2
      have hlen : (tr ++ rx :: (hs ++ ld :: q)).length =
          tr.length + ((hs ++ ld :: q).length + 1) := by
        rw [List.length_append, List.length_cons]
      rw [hlen]
      refine avoid_step hy2 hround ?_ ?_ (avoid i s n hi' hget' hss y (by omega) hy2 hocc (stay_of_prefix ⟨_, rfl⟩ hstay))
      · refine sum_range_add _ _ _ _ _ _
          (fun k hk => by simp only [decide_eq_decide, htr] at hk ⊢; omega)
          (fun k hk => ?_) (fun k hk1 hk2 => ?_)
        · rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
        · rcases index_split hk1 with rfl | ⟨j, rfl⟩
          · rw [get_at_arrival]
          · rw [get_after_arrival, take_after_arrival]
            cases hj : (hs ++ ld :: q)[j]? with
            | none => cases congestionNow _ <;> rfl
            | some e =>
              by_cases hce : ∃ t' cv', e = .congestion t' cv'
              · obtain ⟨t', cv', rfl⟩ := hce
                have hcg : caGrowth inc.agreed (tr ++ rx :: (hs ++ ld :: q).take j) = false := by
                  rw [hldd] at hj ⊢
                  exact caGrowth_entry_take inc.agreed tr hs q rx t _ (fun e he => (hq3H e he).2)
                    hqR hj
                cases congestionNow _ <;> simp [hcg]
              · cases e
                all_goals first
                  | exact absurd ⟨_, _, rfl⟩ hce
                  | (cases congestionNow _ <;> rfl)
      · unfold maxSmssInRange
        rw [hlen]
        exact foldl_max_range_add _ _ _ _ _ _
          (fun k hk => by simp only [decide_eq_decide, htr] at hk ⊢; omega)
          (fun k hk => by rw [List.getElem?_append_left hk])
    · -- the repair history: the loss detection ends the premise of every earlier repair
      refine rowRepairHistory_of_kill (tr.length + 1 + hs.length) ld ?_ (Or.inl ⟨_, _, hldd⟩) ?_
      · rw [hent, get_after_arrival, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero]
      · intro i x' m' hi hget
        rw [hent] at hget
        exfalso
        obtain ⟨j, rfl⟩ : ∃ j, i = tr.length + 1 + j := ⟨i - tr.length - 1, by omega⟩
        rw [get_after_arrival] at hget
        exact hRR _ (List.mem_of_getElem? hget) x' m' rfl

#print axioms adv_cong_sync_entry

end EntryCongSync

section EntryCongSlice

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## `cong_sync` on the advancing slice, from the run -/

/-- The advancing ACK that takes the SACK entry (`advEntered`), using fields
kept by its receive tail: `cong_sync` of the processed row for the log with
`entryReaction` (`adv_entry_row`, `adv_cong_sync_entry`), for either
controller, from fast recovery after a full ACK or from outside it, ECN-Echo
taken or not. Named inputs: `hsaved` (the saved loss flight's bound, in
fast recovery) and `hbudget` (`adv_cong_sync_entry`'s). -/
theorem adv_cong_sync_of_ack_view_entry (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {t : Nat} {optRtt optUrg : Option Nat} {reduced : Bool}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg) (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hft : HasFourTuple c.state)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (view : ackView c' = ackView c2) (cold : c'.send_cold = c2.send_cold)
    (vagr : c'.agreed = c2.agreed)
    (vhas : c'.has_rx_ack_window = c2.has_rx_ack_window)
    (vlast : c'.last_rx_ack_window = c2.last_rx_ack_window)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hent : advEntered c c2 ack)
    (hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed
        (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) / 2) 1) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        entryReaction c' t reduced))) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
  -- the ACK check's row
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have rangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    rangeInside.window_range
  have inRangeFacts := inside rangeInside
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have ends2 := inRangeFacts.ends_kept
  have agr2 := inRangeFacts.agreed_kept
  have has2 := inRangeFacts.has_rx_ack_window
  have last2 := inRangeFacts.last_rx_ack_window
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  have hua : c'.send.una = ack := by rw [vsend, una2']
  have hmx : c'.send.max = c.send.max := by rw [vsend, max2]
  -- the row the SACK entry leaves
  have hLv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    intro hF
    have := env.max_lim
    have := hsaved hF
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, rFast, rOpen, -⟩ :=
    adv_entry_row (iR := iR) (iM := iM) lwE env.sacked hlim env.cong
      notSynReceived notTimeWait hiu env.next_lim
      env.send_shift hgo hlift hadv range.2 env.cold hsum hent
  -- the log
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna']
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
    rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
    have hb : sg.window.val < 65536 := sg.window.hBounds
    exact (Nat.mod_eq_of_lt hb).symm
  have hwin : c'.has_rx_ack_window = true := by rw [vhas, has2]
  have huna'' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by rw [hua]; exact huna'
  -- the previous loss window the receive leaves
  have hneu : ∀ e ∈ (headEs t optRtt optUrg : List (Entry Msg)), Neutral e :=
    fun e he => (headEs_quiet3 t optRtt optUrg e he).1.neutral
  have hents : entries (procInc inc (Entry.received x m :: headEs t optRtt optUrg)).log =
      (entries inc.log ++ [Entry.received x m]) ++ headEs t optRtt optUrg := by
    rw [procInc_entries]; simp
  obtain ⟨-, -, -, -, -, o6, o7, o8, -, -, -, o12⟩ := hm.cong_sync hft hestL
  have hprevL : rowPreviousLoss c'
      (procInc inc (Entry.received x m :: headEs t optRtt optUrg)) := by
    by_cases hF : c.congestion.recovery = .Fast
    · have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
        rcases o6.mp hF with h | h
        · exact o7 h
        · exact h
      obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
      obtain ⟨e1, e2, e3, -⟩ := o8 ep hep
      obtain ⟨p1, p2⟩ := rFast hF
      exact adv_prev_loss_finish (m := m) hep e1 e2 (hsaved hF) e3 (by rw [hua]; omega) hnew
        env.snd_nxt (by rw [hua]; exact range.2) huna'' env.flight_le
        (by rw [cold, hua]; exact p1) (by rw [cold, hua]; exact p2) hneu hents rfl
    · have hep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
        cases h : (lossEpisode inc.agreed (entries inc.log)).1
        · rfl
        · exact absurd (o6.mpr (Or.inr (by rw [h]; rfl))) hF
      obtain ⟨p1, p2⟩ := rOpen hF
      exact adv_prev_loss (m := m) o12.1 hep hnew env.snd_nxt (by rw [hua]; exact hadv)
        (by rw [hua]; exact range.2) huna'' (by have := env.flight_le; omega)
        (by rw [cold]; exact p1) (by rw [cold, hua]; exact p2) hneu hents rfl
  exact adv_cong_sync_entry env hm hft hestL hiu hact hack hnew (by rw [hua]; exact hadv) huna''
    (by rw [hua]; exact r5) (by rw [hua]; exact r6) hmx (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong]; exact r1) (by rw [vcong]; exact r2) (by rw [vcong]; exact r0)
    (by rw [vcong]; exact r4) (by rw [vcong]; exact r3) (by rw [cold, hua]; exact r7)
    (by rw [cold]; exact r8) hprevL hwin hlastw hbudget

#print axioms adv_cong_sync_of_ack_view_entry

/-- `cong_sync` of the processed row on the ESTABLISHED, accepted, pre-FIN
slice whose ACK advances SND.UNA to `ack` and takes the SACK entry
(`advEntered`; RFC 6675 section 5), for the record's log with
`entryReaction`. Named inputs as `adv_cong_sync_of_ack_view_entry`'s. -/
theorem adv_cong_sync_slice_entry (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat} {reduced : Bool}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hent : advEntered c c2 ack)
    (hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed
        (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) / 2) 1) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        entryReaction c' t reduced))) := by
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  obtain ⟨cold, agreed, hasAckWindow, lastAckWindow⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  exact adv_cong_sync_of_ack_view_entry lwB lwE env hm hseg hack hgo hest.hasFourTuple
    (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) view cold
    agreed hasAckWindow lastAckWindow hiu hact hlift hadv huna' hent hsaved hbudget

#print axioms adv_cong_sync_slice_entry

end EntryCongSlice
end TcpLayerTopDataGeneralGoAdvCongCc
