import TcpLayer.Effect.Arrive.ReopenFromTimeWait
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.User.AcceptSyn

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusClose

section TwReopen
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## 4. TIME-WAIT reopen -> `SYN-RECEIVED` (`TcpLayerTopCloseArriveReopen`) -/

private theorem reopen_first_handoff_and_syn_window {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (hrun : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.retrans.first_handoff = conn.FirstHandoff.None ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 65535 := by
  obtain ⟨actual, actualRun, native⟩ :=
    reopen_from_time_wait_spec iR iM eR eM lwB c decoded seg ends now
  rw [hrun] at actualRun
  obtain rfl := TcpLayerArrive.ok_inj actualRun
  rw [TcpEffect.reopen_from_time_wait_eq, TcpEffect.reopen_from_time_wait_with_mtu_eq] at hrun
  obtain ⟨_, _, hrun⟩ := TcpLayerArrive.bind_ok_inv hrun
  obtain ⟨accepted, hAcc, hRest⟩ := TcpLayerArrive.bind_ok_inv hrun
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ c' hRest
  change user.Conn.accept_syn iR iM eR eM _ _ _ _ _ _ _ = ok accepted at hAcc
  have firstHandoff := TcpLayerTopHandshakeConnOps.accept_syn_first_handoff_none hAcc
  simp only [TcpEffect.accept_syn_eq, TcpEffect.synRow, TcpEffect.irsRowMtu, TcpEffect.synReceivedRow] at hAcc
  obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  simp only [lift, bind_ok] at hAcc
  obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  iterate 10 (obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc)
  obtain ⟨s3, hs3, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  obtain ⟨s4, hs4, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  obtain ⟨edge, rfl⟩ := TcpLayerArrive.offer_syn_window_result iR iM eR eM _ s4 hs4
  obtain rfl := Result.ok_injective hAcc.symm
  have bufferEmpty : s3.recv_buffer.len = 0#usize := by
    exact congrArg ring.Ring.len native.recv_buffer
  have next := native.recv_next
  change s3.recv.next.val = _ at next
  have nextFits : s3.recv.next.val + 65535 ≤ U64.max := by
    have segFits : seg.seq.val < 2 ^ 32 := by scalar_tac
    have cycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    rw [U64.max_eq, next, cycle]
    omega
  obtain ⟨edge', offered, _, edgeLimit⟩ := TcpLayerTopHandshakeConnOps.offer_syn_window_spec
    iR iM eR eM lwB s3 (by rw [bufferEmpty]; exact Nat.zero_le _) nextFits
  rw [hs4] at offered
  have edgeEq : edge = edge' := congrArg (fun r : conn.Conn B E => r.recv.edge)
    (TcpLayerArrive.ok_inj offered)
  refine ⟨firstHandoff, ?_⟩
  change edge.val - s3.recv.next.val ≤ 65535
  rw [edgeEq]
  omega

/-- A reopened SYN-RECEIVED row starts without a deferred first handoff. -/
theorem reopen_from_time_wait_first_handoff {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.retrans.first_handoff = conn.FirstHandoff.None :=
  (reopen_first_handoff_and_syn_window iR iM eR eM lwB c c' decoded seg ends now run).1

/-- The reopened SYN-RECEIVED row offers the unscaled SYN window. -/
theorem reopen_from_time_wait_syn_window {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.recv.edge.val - c'.recv.next.val ≤ 65535 :=
  (reopen_first_handoff_and_syn_window iR iM eR eM lwB c c' decoded seg ends now run).2

end TwReopen
end TcpLayerTopRowsInvPlusClose
