import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.SendColdEmpty

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopCloseSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveSpec

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The incarnation saved on reopen retains the live row's probe state. -/
theorem ReopenNativeFacts.saved_probe_clear
    {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful read write}
    {c c' : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64} {saved : conn.Incarnation}
    (frame : ReopenNativeFacts lwB c c' decoded seg ends now)
    (stored : c'.reopen.saved = some saved)
    (clear : c.incarnation.keep_alive_owed = .No) : saved.keep_alive_owed = .No := by
  rw [frame.reopen] at stored
  cases Option.some.inj stored
  exact clear

theorem ReopenNativeFacts.timestamp_observation
    {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful read write}
    {c c' : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (opened : ReopenNativeFacts lwB c c' decoded seg ends now)
    (negotiated : c'.agreed.stamps = .On) :
    ∃ value echo, seg.stamps = some (value, echo) ∧
      c'.ts_recent = value ∧ c'.recv_cold.ts_recent_at = now ∧
      c'.send_cold.ts_bytes = 0#u32 ∧ c'.send_cold.ts_bytes_at = 0#u64 ∧
      c'.last_ack_sent = c'.recv.next ∧
      c'.recv.edge.val - c'.last_ack_sent.val ≤ 1073741824 := by
  have enabled : c.settings.offer_timestamps && seg.stamps.isSome = true := by
    rw [opened.agreed_stamps] at negotiated
    split at negotiated
    · assumption
    · cases negotiated
  obtain ⟨offer, present⟩ := Bool.and_eq_true_iff.mp enabled
  cases readStamps : seg.stamps with
  | none => simp [readStamps] at present
  | some pair =>
    obtain ⟨value, echo⟩ := pair
    refine ⟨value, echo, rfl, ?_, ?_, ?_, ?_, opened.last_ack_sent, ?_⟩
    · rw [opened.ts_recent]
      simp [negotiatedStamp, offer, readStamps]
    · rw [opened.recv_cold]
      simp [offer, readStamps]
    · rw [opened.send_cold]
      simp [conn.SendCold.EMPTY_eq]
    · rw [opened.send_cold]
      simp [conn.SendCold.EMPTY_eq]
    · rw [opened.last_ack_sent]
      exact Nat.le_trans opened.edge_diff (by decide)

theorem reopen_from_time_wait_spec (lwB : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    ∃ c', arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c' ∧
      ReopenNativeFacts lwB c c' decoded seg ends now :=
  reopen_from_time_wait_frame_spec iR iM eR eM lwB c decoded seg ends now

end conn

#print axioms TcpLayerTopCloseArriveSpec.reopen_from_time_wait_spec
#print axioms TcpLayerTopCloseArriveSpec.ReopenNativeFacts.timestamp_observation

end TcpLayerTopCloseArriveSpec
