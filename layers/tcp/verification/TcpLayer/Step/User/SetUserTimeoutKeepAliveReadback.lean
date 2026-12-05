import FictionetLayerTcp
import TcpProtoSpec.Endpoint
import Sockets.Spec.Core
import TcpProtoSpec.SackRecovery
import Pool
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Alive.SettleIdle

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerUser

/-! ## The calls against `rfc/sockets` -/

/-- RFC 9293 section 3.10.2 and 3.10.4 as `rfc/sockets` states them
(`Sockets.afterCommand`): for a connection the user holds, SEND and CLOSE
are refused, with "error: connection closing", exactly when `afterCommand`
answers `none` (a SEND or CLOSE after CLOSE), and ABORT never. The row's
side of writing is its FIN: none queued is `Writing.open`, queued or sent
is `Writing.finished` (CLOSE was called). -/
theorem calls_sockets {B E : Type} (c : conn.Conn B E) (n : Nat)
    (held : c.incarnation.state ≠ conn.State.Closed ∧ c.incarnation.state ≠ conn.State.Listen)
    (afterFin : c.incarnation.state = conn.State.FinWait1 ∨ c.incarnation.state = conn.State.FinWait2 ∨
      c.incarnation.state = conn.State.Closing ∨ c.incarnation.state = conn.State.LastAck ∨
      c.incarnation.state = conn.State.TimeWait → c.incarnation.send.fin ≠ conn.Fin.None) :
    user.Conn.send_refusal c =
        ok (match Sockets.afterCommand (match c.incarnation.send.fin with
              | conn.Fin.None => Sockets.Writing.«open»
              | _ => Sockets.Writing.finished) (ByteStream.Many.Call.send n ()) with
          | some _ => none
          | none => some user.CallError.ConnectionClosing) ∧
    user.Conn.close_refusal c =
        ok (match Sockets.afterCommand (match c.incarnation.send.fin with
              | conn.Fin.None => Sockets.Writing.«open»
              | _ => Sockets.Writing.finished) (ByteStream.Many.Call.close : ByteStream.Many.Call Unit) with
          | some _ => none
          | none => some user.CallError.ConnectionClosing) ∧
    user.Conn.abort_refusal c =
        ok (match Sockets.afterCommand (match c.incarnation.send.fin with
              | conn.Fin.None => Sockets.Writing.«open»
              | _ => Sockets.Writing.finished) (ByteStream.Many.Call.abort : ByteStream.Many.Call Unit) with
          | some _ => none
          | none => some user.CallError.ConnectionDoesNotExist) := by
  obtain ⟨h1, h2⟩ := held
  cases hs : c.state <;> cases hf : c.send.fin <;>
    simp_all [user.Conn.send_refusal, user.Conn.close_refusal, user.Conn.abort_refusal,
      Sockets.afterCommand]

/-- The live connection of an endpoint log: OPENed (or reopened from
TIME-WAIT) and not ended (`TcpProtoSpec.connectionLive`). -/
local notation "LIVE " a:max tr:max =>
  (TcpProtoSpec.connectionLive a tr = true)

/-- The RFC's error for the row's. -/
local notation "RFCERR " e:max =>
  (match e with
    | user.CallError.ConnectionDoesNotExist => TcpProtoSpec.CallError.connectionDoesNotExist
    | user.CallError.ConnectionClosing => TcpProtoSpec.CallError.connectionClosing
    | user.CallError.ConnectionAlreadyExists => TcpProtoSpec.CallError.connectionAlreadyExists
    | user.CallError.RemoteSocketUnspecified => TcpProtoSpec.CallError.remoteSocketUnspecified
    | user.CallError.InvalidRemote => TcpProtoSpec.CallError.invalidRemote
    | user.CallError.InsufficientResources => TcpProtoSpec.CallError.insufficientResources
    | user.CallError.PortInUse => TcpProtoSpec.CallError.connectionAlreadyExists :
      TcpProtoSpec.CallError)

/-- A setting made after the active SYN was physically sent cannot change
the Timestamp option of its retry or the offer read by negotiation. -/
theorem set_timestamps_preserves_sent_syn_offer {B E : Type}
    (br : core.convert.AsRef B (Slice U8)) (bm : core.convert.AsMut B (Slice U8))
    (er : core.convert.AsRef E (Slice assemble.Run)) (em : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (on : Bool)
    (hState : row.state = .SynSent) (hSent : row.send.iss < row.send.max)
    (hSet : conn.Conn.set_timestamps br bm er em row on = ok row') :
    conn.Conn.syn_timestamp_offer br bm er em row' =
      conn.Conn.syn_timestamp_offer br bm er em row := by
  exact set_timestamps_preserves_unsettled_syn_offer br bm er em row row' on
    ((connSynOfferUnsettled_iff row).mpr (.inl ⟨hState, hSent⟩)) hSet

/-- An unsettled crossing also retains the Timestamp offer read by negotiation. -/
theorem set_timestamps_preserves_crossing_syn_offer {B E : Type}
    (br : core.convert.AsRef B (Slice U8)) (bm : core.convert.AsMut B (Slice U8))
    (er : core.convert.AsRef E (Slice assemble.Run)) (em : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (on : Bool)
    (hState : row.state = .SynReceived) (hCross : row.send_cold.crossing ≠ .Settled)
    (hSet : conn.Conn.set_timestamps br bm er em row on = ok row') :
    conn.Conn.syn_timestamp_offer br bm er em row' =
      conn.Conn.syn_timestamp_offer br bm er em row := by
  exact set_timestamps_preserves_unsettled_syn_offer br bm er em row row' on
    ((connSynOfferUnsettled_iff row).mpr (.inr ⟨hState, hCross⟩)) hSet

#print axioms set_timestamps_preserves_crossing_syn_offer
#print axioms set_timestamps_preserves_sent_syn_offer
#print axioms calls_sockets
section KeepAlive

open TcpLayerScoreboard (bind_ok_inv)

variable {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## Keep-alive control -/

private theorem arm_idle_keep_alive_fields {row final : conn.Conn B E}
    (h : alive.Conn.arm_idle bR bM eR eM row = ok final) :
    final.keep_alive_ms = row.keep_alive_ms ∧ final.probes_unanswered = row.probes_unanswered ∧
      final.keep_alive_owed = row.keep_alive_owed := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← Result.ok_injective h]
  exact ⟨rfl, rfl, rfl⟩

/-- Disabling keep-alive discards its unanswered probes and cancels pending sends. -/
theorem set_keep_alive_off_readback {row final : conn.Conn B E}
    (h : alive.Conn.set_keep_alive bR bM eR eM row seq.FAR = ok final) :
    final.keep_alive_ms = seq.FAR ∧ final.probes_unanswered = 0#u8 ∧ final.keep_alive_owed = .No := by
  unfold alive.Conn.set_keep_alive at h
  obtain ⟨prepared, _, h⟩ := bind_ok_inv h
  obtain ⟨inc, _, h⟩ := bind_ok_inv h
  have resetCount : (if prepared.settings.keep_alive_ms = seq.FAR then
      ok { inc with probes_unanswered := 0#u8 }
      else if seq.FAR = seq.FAR then ok { inc with probes_unanswered := 0#u8 } else ok inc) =
      ok { inc with probes_unanswered := 0#u8 } := by
    simp
  have disabled : alive.clamp_idle_ms seq.FAR = ok seq.FAR := by
    unfold alive.clamp_idle_ms
    rw [ite_eq_left rfl]
  rw [resetCount, bind_ok, disabled, bind_ok] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨settled, settledRun, h⟩ := bind_ok_inv h
  obtain ⟨hms, hcount, howed⟩ := arm_idle_keep_alive_fields h
  rw [hms, hcount, howed]
  rw [TcpLayerSettleIdle.settle_idle_eq] at settledRun
  rw [← Result.ok_injective settledRun]
  exact ⟨rfl, rfl, rfl⟩

#print axioms set_keep_alive_off_readback

/-- A user timeout change keeps the keep-alive interval and can only clear its counter. -/
theorem set_user_timeout_keep_alive_readback {row final : conn.Conn B E} {delay : U64}
    (h : alive.Conn.set_user_timeout bR bM eR eM row delay = ok final) :
    final.keep_alive_ms = row.keep_alive_ms ∧
      final.probes_unanswered.val ≤ row.probes_unanswered.val := by
  unfold alive.Conn.set_user_timeout at h
  obtain ⟨prepared, keep, h⟩ := bind_ok_inv h
  have before : prepared.keep_alive_ms = row.keep_alive_ms ∧
      prepared.probes_unanswered.val ≤ row.probes_unanswered.val := by
    unfold alive.Conn.start_keeping at keep
    simp only [TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idleOn] at keep
    cases idle : row.incarnation.idle with
    | Off =>
      simp only [idle, bind_ok, Bool.false_eq_true, ↓reduceIte] at keep
      split at keep <;> (rw [← Result.ok_injective keep]; exact ⟨rfl, Nat.zero_le _⟩)
    | On =>
      simp only [idle, bind_ok, ↓reduceIte] at keep
      rw [← Result.ok_injective keep]
      exact ⟨rfl, le_rfl⟩
  obtain ⟨inc, hinc, h⟩ := bind_ok_inv h
  have hprobes : inc.probes_unanswered = prepared.incarnation.probes_unanswered := by
    split at hinc
    · obtain ⟨⟨_, _⟩, _, hResult⟩ := bind_ok_inv hinc
      simp only [uncurry_apply_pair] at hResult
      rw [← Result.ok_injective hResult]
    · rw [← Result.ok_injective hinc]
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨settled, settledRun, h⟩ := bind_ok_inv h
  obtain ⟨hms, hcount, _⟩ := arm_idle_keep_alive_fields h
  rw [hms, hcount]
  rw [TcpLayerSettleIdle.settle_idle_eq] at settledRun
  rw [← Result.ok_injective settledRun]
  exact ⟨before.1, hprobes.le.trans before.2⟩

#print axioms set_user_timeout_keep_alive_readback

end KeepAlive
end TcpLayerUser
