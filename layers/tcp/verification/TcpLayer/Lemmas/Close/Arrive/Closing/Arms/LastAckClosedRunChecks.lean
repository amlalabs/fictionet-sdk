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
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed step_now)

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingArms

/-! ## Facts about the native run -/

/-- Every decoding of `b` is the same one. -/
theorem decodedArrival_unique {b : Bl}
    {dg dg' : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst src' dst' : fictionet_core.addresses.Address}
    {net net' : fictionet_proto_tcp.segment.Network} {bytes bytes' : Slice U8}
    {decoded decoded' : fictionet_proto_tcp.segment.Decoded} {sg sg' : arrive.Seg}
    (h1 : DecodedArrival b dg src dst net bytes decoded sg)
    (h2 : DecodedArrival b dg' src' dst' net' bytes' decoded' sg') :
    dg = dg' ∧ src = src' ∧ dst = dst' ∧ net = net' ∧ bytes = bytes' ∧ decoded = decoded' ∧
      sg = sg' := by
  obtain ⟨⟨p1, hb1⟩, ha1, hn1, hby1, hd1, hs1⟩ := h1
  obtain ⟨⟨p2, hb2⟩, ha2, hn2, hby2, hd2, hs2⟩ := h2
  rw [hb1] at hb2
  injection hb2 with hu
  injection hu with _ hdg
  subst hdg
  rw [ha1] at ha2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha2)
  rw [hn1] at hn2
  obtain rfl := Option.some.inj (Result.ok_injective hn2)
  rw [hby1] at hby2
  obtain rfl := Result.ok_injective hby2
  rw [hd1] at hd2
  have hdd := Result.ok_injective hd2
  injection hdd with hdd
  subst hdd
  rw [hs1] at hs2
  obtain rfl := Result.ok_injective hs2
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms decodedArrival_unique

/-- Marking a crossed SYN,ACK leaves a LAST-ACK row unchanged. -/
theorem crossing_syn_ack_arrived_lastAck {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c d : conn.Conn B E) (sg : arrive.Seg) (hst : c.incarnation.state = .LastAck)
    (h : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c sg = ok d) :
    d = c := by
  have inactive : c.incarnation.state ≠ .SynReceived := by
    rw [hst]
    exact conn.State.noConfusion
  rw [TcpLayerArrive.crossing_arrived_inactive iR iM eR eM c sg (.inl inactive)] at h
  exact (Result.ok_injective h).symm

#print axioms crossing_syn_ack_arrived_lastAck

/-- A native open-row run on a LAST-ACK row that leaves the row CLOSED passed
the timestamp check and the first check: every early drop leaves the row in
LAST-ACK. -/
theorem lastAck_closed_run_checks {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (hst : c.state = .LastAck)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hclosed : c'.state = .Closed)
    (hlim : c.recv.next.val < seq.LIMIT.val) (htext : sg.text.val ≤ 65535) :
    TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg := by
  have inactive : c.state ≠ .SynReceived := by
    rw [hst]
    exact conn.State.noConfusion
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl inactive)
  have hne : c'.state ≠ c.state := by rw [hclosed, hst]; intro h0; cases h0
  obtain ⟨L, W, isAcc, ls, hL, hW, hacc, hls, hpaws, hfail⟩ :=
    TcpLayerTopDataGeneralOpenBranch.aogw_checks iR iM eR eM c sg bytes sack sack_len ce reply c' h hr hunsent (fun _ _ retry =>
      inactive (TcpEffect.retry_passive_syn_guard iR iM eR eM retry).2.2.2.2.1)
  have hp : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg = false := by
    cases hp : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg
    · rfl
    · have e := (hpaws hp).2
      have e2 : c'.state = c.state := by
        rw [e]; change (TcpEffect.oowAckRow c _).incarnation.state = _; rw [TcpEffect.oowAckRow_frame]
      exact (hne e2).elim
  refine ⟨hp, fun L' W' isAcc' ls' hL' hW' hacc' hls' => ?_⟩
  rw [hL] at hL'
  obtain rfl := Result.ok_injective hL'
  rw [hW] at hW'
  obtain rfl := Result.ok_injective hW'
  rw [hacc] at hacc'
  obtain rfl := Result.ok_injective hacc'
  rw [hls] at hls'
  obtain rfl := Result.ok_injective hls'
  cases hia : isAcc
  · cases hz : TcpLayerTopDataGeneralOpenBranch.zeroWindowAllow c sg W ls
    · exfalso
      obtain ⟨-, crossed, hcrossed, htwa⟩ := hfail hp hia hz
      have hcr : crossed.incarnation.state = c.incarnation.state ∧
          crossed.incarnation.recv.next = c.incarnation.recv.next := by
        let oow := TcpEffect.oowAckRow c
          (if (Flags.ofNat sg.flags.val).syn && TcpEffect.isSyncedNonTw c.incarnation.state then 0#u64 else L)
        have hoow_f := TcpEffect.oowAckRow_frame c
          (if (Flags.ofNat sg.flags.val).syn && TcpEffect.isSyncedNonTw c.incarnation.state then 0#u64 else L)
        change oow = _ at hoow_f
        have hoow_st : oow.state = .LastAck := by
          change oow.incarnation.state = _; rw [hoow_f]; exact hst
        split at hcrossed
        · have e := crossing_syn_ack_arrived_lastAck iR iM eR eM oow crossed sg hoow_st hcrossed
          rw [e, hoow_f]
          exact ⟨rfl, rfl⟩
        · rw [← Result.ok_injective hcrossed]
          change oow.incarnation.state = _ ∧ oow.incarnation.recv.next = _
          rw [hoow_f]
          exact ⟨rfl, rfl⟩
      obtain ⟨c'', htw', -, hnf⟩ := TcpLayerTopCloseArriveSpec.time_wait_again_spec iR iM eR eM crossed
        sg.flags sg.seq sg.text (by rw [hcr.2]; exact hlim) htext
      rw [htwa] at htw'
      obtain rfl := Result.ok_injective htw'
      have e := hnf (fun hf => by
        have h1 := hf.1
        rw [hcr.1] at h1
        have h2 : c.state = .TimeWait := h1
        rw [hst] at h2
        cases h2)
      exact hne (by rw [e]; exact hcr.1)
    · exact Or.inr rfl
  · exact Or.inl rfl

#print axioms lastAck_closed_run_checks

end TcpLayerTopCloseArriveClosingArms
