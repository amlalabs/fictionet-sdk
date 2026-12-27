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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Arm
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # The SYN-RECEIVED crossing SYN,ACK keeps the ECN-Echo bit

RFC 3168 section 6.1.3: ECN-Echo is set by a CE mark taken on an acceptable
segment that is processed. The run of `arrive_open_general_with` marks the
crossing SYN,ACK `Arrived` only where it answers it with an ACK and returns:
outside the window (the acceptability check) or at the SYN check (RFC 9293
section 3.10.7.4, RFC 5961 sections 4.2 and 7). Both return before the CE
mark, so the row's ECN state is the one it had (`crossing_run_ecn`).

`synRecvCrossing_procRowOk_of_run`: `synRecvCrossing_procRowOk` with that
fact read from the run, so the ECN-Echo premise is gone.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome crossingMarked)
open TcpLayerTopHandshakeSynRecvClassifyEnv (SynRecvEnv)
open TcpLayerTopHandshakeSynRecvCrossingArm (crossingDecision)
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopHandshakeSynRecvFront (SynRecvFront arrOf)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvCrossingRowEce

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section native

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A run of `arrive_open_general_with` on an awaited SYN-RECEIVED row of an
active open that marks a non-RST SYN `Arrived` keeps the row's ECN state. -/
theorem crossing_run_ecn (c c1 : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply)
    (hst : c.incarnation.state = .SynReceived) (hsent : c.incarnation.send.iss.val < c.incarnation.send.max.val)
    (hmax : c.incarnation.send.max.val < seq.LIMIT.val)
    (hrxlim : c.incarnation.recv.next.val < seq.LIMIT.val) (htext : sg.text.val ≤ 65535)
    (_hft : c.reopen.from_tw = false) (hop : c.incarnation.opened = .Active)
    (hrst : (Flags.ofNat sg.flags.val).rst = false) (hsyn : (Flags.ofNat sg.flags.val).syn = true)
    (hawait : c.incarnation.send_cold.crossing = .Awaited)
    (harr : c1.incarnation.send_cold.crossing = .Arrived)
    (hgen : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c1)) :
    c1.incarnation.ecn = c.incarnation.ecn := by
  have hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false :=
    TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inr (fun e =>
      Nat.ne_of_gt hsent (congrArg UScalar.val e)))
  have hiss : c.incarnation.send.iss.val < 2 ^ 62 := by
    have : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    omega
  have noRetry : ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r →
      arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent ≠
        ok (some reply, c1) := fun _ _ retry => by
    have passive := (TcpEffect.retry_passive_syn_guard iR iM eR eM retry).listener
    rw [TcpLayerReturnsToListen.returns_to_listen_eq] at passive
    have opened := (TcpLayerReturnsToListen.returnsToListen_iff c).mp (ok_inj passive)
    rw [hop] at opened
    exact conn.Opened.noConfusion opened.1
  obtain ⟨L, W, isAcc, ls, hL, hW, hacc, hls, hpaws, hnot⟩ :=
    aogw_checks iR iM eR eM c sg bytes sack sack_len ce reply c1 hgen hrst hunsent noRetry
  cases hp : pawsRejects c sg
  case true =>
    obtain ⟨-, rfl⟩ := hpaws hp
    rw [TcpEffect.oowAckRow_frame] at harr
    have h := harr.symm.trans hawait
    cases h
  by_cases hz : isAcc = false ∧ zeroWindowAllow c sg W ls = false
  · -- Outside the window: the ACK owed, the crossing mark, the TIME-WAIT test.
    obtain ⟨-, crossed, hcr, htw⟩ := hnot hp hz.1 hz.2
    let oow := TcpEffect.oowAckRow c
      (if (Flags.ofNat sg.flags.val).syn && TcpEffect.isSyncedNonTw c.incarnation.state then 0#u64 else L)
    have hoow_f := TcpEffect.oowAckRow_frame c
      (if (Flags.ofNat sg.flags.val).syn && TcpEffect.isSyncedNonTw c.incarnation.state then 0#u64 else L)
    change oow = _ at hoow_f
    have hcr' : crossed = oow ∨
        crossed = { oow with incarnation.send_cold := { oow.incarnation.send_cold with crossing := .Arrived } } := by
      split at hcr
      · have hiss_oow : oow.incarnation.send.iss.val < 2 ^ 62 := by rw [hoow_f]; exact hiss
        obtain ⟨out, hout, hor⟩ := TcpLayerArrive.crossing_arrived_run iR iM eR eM oow sg hiss_oow
        rw [hout] at hcr
        obtain rfl := ok_inj hcr
        rcases hor with h | ⟨-, -, -, -, -, -, -, h⟩
        · exact Or.inl h
        · exact Or.inr h
      · exact Or.inl (ok_inj hcr).symm
    have hrx : crossed.incarnation.recv.next.val < seq.LIMIT.val := by
      rcases hcr' with rfl | rfl <;> (rw [hoow_f]; exact hrxlim)
    have hst' : crossed.incarnation.state = .SynReceived := by
      rcases hcr' with rfl | rfl <;> (rw [hoow_f]; exact hst)
    obtain ⟨c', htw', -, hnf⟩ := TcpLayerTopCloseArriveSpec.time_wait_again_spec iR iM eR eM crossed
      sg.flags sg.seq sg.text hrx htext
    rw [htw'] at htw
    obtain rfl := ok_inj htw
    have e := hnf (fun h => absurd (show crossed.incarnation.state = .TimeWait from h.1)
      (by rw [hst']; intro h; cases h))
    rw [e]
    rcases hcr' with rfl | rfl <;> (change oow.incarnation.ecn = _; rw [hoow_f])
  · -- The checks pass: the SYN check challenges it.
    have hpass : ChecksPass iR iM eR eM c sg := by
      refine ⟨hp, fun L' W' isAcc' ls' h1 h2 h3 h4 => ?_⟩
      rw [hL] at h1
      obtain rfl := ok_inj h1
      rw [hW] at h2
      obtain rfl := ok_inj h2
      rw [hacc] at h3
      obtain rfl := ok_inj h3
      rw [hls] at h4
      obtain rfl := ok_inj h4
      cases hA : isAcc
      · cases hZ : zeroWindowAllow c sg W ls
        · exact absurd ⟨hA, hZ⟩ hz
        · exact Or.inr rfl
      · exact Or.inl rfl
    obtain ⟨-, hos⟩ := aogw_syn_handled iR iM eR eM c sg bytes sack sack_len ce reply c1 hgen hrst
      hpass (fun _ checks => TcpEffect.OpenReads.synEnds_of_syn
        ((TcpLayerTopDataGeneralOpenBranch.checks_syn checks).trans hsyn) (Or.inr
          (by unfold TcpLayerReturnsToListen.returnsToListen TcpLayerReturnsToListen.openedPassive
              rw [hop]; rfl))) noRetry
    obtain ⟨c2, hc2, hor⟩ := TcpLayerTopHandshakeSynRecvClassifyAck.arrive_open_syn_active_run
      (iR := iR) (iM := iM) (eR := eR) (eM := eM) c sg hst
      (by unfold TcpLayerReturnsToListen.returnsToListen TcpLayerReturnsToListen.openedPassive; rw [hop]; rfl)
      hiss
    obtain ⟨c2', hc2', sent, ch, he2, -⟩ := TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec
      iR iM eR eM c
    rw [hc2] at hc2'
    obtain rfl := ok_inj hc2'
    have hc2e : c2.incarnation.ecn = c.incarnation.ecn := by simp only [he2]
    rcases hor with hrun | ⟨-, -, -, -, -, hrun⟩
    · rw [hrun] at hos
      obtain rfl := ok_inj hos
      split
      · exact hc2e
      · exact hc2e
    · rw [hrun] at hos
      obtain rfl := ok_inj hos
      exact hc2e

#print axioms crossing_run_ecn

end native

variable {M Bf Rn Rw Ow : Type}

/-- `TcpLayerTopHandshakeSynRecvCrossingRowStep.synRecvCrossing_procRowOk`
with its ECN-Echo premise read from the arm's run of
`arrive_open_general_with` (`crossing_run_ecn`). -/
theorem synRecvCrossing_procRowOk_of_run {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c1 c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    {a' : Agreed}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hseg : SegRel sg seg)
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c1))
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg (arrOf srcA dstA segIn seg).arrival reply)
    (hfin : arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg = ok c')
    (ha_mss : a'.sendMss = inc.agreed.sendMss) (ha_r : a'.rcvShift = c'.agreed.receive_shift.val)
    (ha_s : a'.sndShift = c'.agreed.send_shift.val)
    (ha_ts : a'.tsOk = (match c'.agreed.stamps with | .On => true | .Off => false))
    (ha_paws : a'.pawsEnabled = true)
    (hsame : TcpLayerTopAgreedSameBase.Same inc.agreed a' inc.proto)
    (hcross : crossingSynAck inc.proto
      (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        rs.queued) = true)
    (hpass : passiveOpen inc.proto = false)
    (hmay : ecnMayMark (inc.proto ++ [.received
      (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        rs.queued)]) = true → ecnMayMark inc.proto = true)
    (hquiet : row.ecn.ece_owed = false ∧ ectEver inc.proto = false) :
    ProcRowOk mem laws config key cookieKey deviceMtu
      { ({ s2 with rows := back2 (some (TcpEffect.waitedRow c')) } : Tcp M Bf Rn Rw Ow) with
        reports_owed := c'.reports.pending || s2.reports_owed }
      (l ++ [procEv (slotRecordId at_ row) inc.pair
        (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          rs.queued) segIn.ip])
      at_ c'
      (crossingInc inc a'
        (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          rs.queued) segIn.ip) := by
  obtain ⟨hsa, hrst⟩ := TcpLayerTopHandshakeSynRecvCrossingRowStep.crossing_spec_facts hcross
  have hflags : seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hrst' : (Flags.ofNat sg.flags.val).rst = false := by
    rw [← hflags]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = true := by
    rw [← hflags]
    have h : seg.isSynAck = true := hsa
    simp only [Segment.isSynAck, Bool.and_eq_true] at h
    exact h.1
  have hft : row.reopen.from_tw = false := by
    cases hf : row.reopen.from_tw
    · rfl
    · have hcl : row.state ≠ .Closed := by
        intro h0
        rw [hsr] at h0
        cases h0
      have hact : ActiveRowInc deviceMtu mem laws s cs l at_ row inc :=
        ⟨hslot, hcl, by rw [hcs_nm]; simp, hm⟩
      have hp := env.passive.mpr (hRows.reopen_saved_sync at_ row inc hact hf).2.1
      rw [hpass] at hp
      cases hp
  have hop : row.incarnation.opened = .Active := by
    cases ho : row.incarnation.opened
    case Active => rfl
    case Passive =>
      have hp := env.passive.mpr ho
      rw [hpass] at hp
      cases hp
  have hsent : row.send.iss.val < row.send.max.val := by
    obtain ⟨ack, -, hlt, hle⟩ := crossing.covers
    have hlt' : row.send.iss.val < ack.val := hlt
    have hle' : ack.val ≤ row.send.max.val := hle
    omega
  have harr : c1.incarnation.send_cold.crossing = .Arrived := by
    rw [crossing.row.eq]; rfl
  have hecn := crossing_run_ecn { row with now := eff } c1 sg bytes sack sack_len ce' reply
    env.state hsent env.send_max_lim env.recv_nxt_lim F.text_limit hft hop hrst' hsyn' crossing.awaited
    harr hgen
  exact TcpLayerTopHandshakeSynRecvCrossingRowStep.synRecvCrossing_procRowOk (hnoCong := hnoCong) F hRel hRows hNB hDue hslot hsr
    hcs_nm hm env hseg crossing hfin ha_mss ha_r ha_s ha_ts ha_paws hsame hcross hpass
    (congrArg (fun e : conn.EcnState => e.ece_owed) hecn) hmay hquiet

#print axioms synRecvCrossing_procRowOk_of_run

end TcpLayerTopHandshakeSynRecvCrossingRowEce
