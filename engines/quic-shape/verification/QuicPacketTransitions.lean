module

public import FictionetEngineQuicShape
import QuicRttProofs
import Table
import all Aeneas.Std.Scalar.SaturatingOps

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape

namespace QuicPacketTransitions

/-- A fatal receive error records the reason and enters closing while
preserving every other field of the connection. -/
theorem close_spec {A : Type} (crypto : Aead A) (s : Connection A)
    (error : fictionet_engine_quic_shape.Error) :
    Connection.close crypto s error =
      ok (.Close error, { s with phase := .Closing, close_error := some error }) := by
  rfl

/-- RFC 9001 section 6.6. The limit is the last tolerated failure count.
The comparison uses the old count, including at the machine integer ceiling. -/
theorem authentication_failure_spec {A : Type} (crypto : Aead A) (s : Connection A) :
    let counted := { s with auth_failures := core.num.U64.saturating_add s.auth_failures 1#u64 }
    Connection.discard crypto s .Authentication =
      if s.auth_failures.val < s.integrity_limit.val then ok (.Discard .Authentication, counted)
      else ok (.Close .AeadLimitReached,
        { counted with phase := .Closing, close_error := some .AeadLimitReached }) := by
  by_cases within : s.auth_failures.val < s.integrity_limit.val
  · have under : ¬ s.integrity_limit ≤ s.auth_failures := by
      simpa only [UScalar.le_equiv] using Nat.not_le_of_lt within
    simp [Connection.discard, lift, within, under]
  · have over : s.integrity_limit ≤ s.auth_failures := by
      simpa only [UScalar.le_equiv] using Nat.le_of_not_gt within
    simp [Connection.discard, lift, within, over, close_spec]

/-- Once closing has started, the ordinary receive operation leaves the
connection and the caller's packet unchanged, before consulting keys. -/
theorem closing_receive_spec {A : Type} (crypto : Aead A) (s : Connection A)
    (closed : s.phase = .Closing) (packet : Slice U8) (now : fictionet_core.Time) :
    Connection.receive crypto s packet now = ok (.Err (.Discard .Closed), s, packet) := by
  simp [Connection.receive, Connection.receive_with_ecn, Connection.live, closed]

/-- A decoded frame error, or a packet discarded for owing too many
PATH_RESPONSE frames, discards the entire packet draft, including ACK,
stream and connection-level operations from preceding frames. -/
theorem frame_error_rollback (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize)
    (recovery : Recovery) (payload : Slice U8) (context : AckContext)
    (err : ReceiveError)
    (s' : PacketSpace) (st' : Streams) (p' : PeerIds) (l' : Link) (c' : Array U8 4096#usize)
    (r' : Recovery)
    (run : read_frames space streams peer link crypto recovery payload context =
      ok (.Err err, s', st', p', l', c', r')) :
    s' = space ∧ st' = streams ∧ p' = peer ∧ l' = link ∧ r' = recovery := by
  unfold read_frames at run
  simp only [Summary.new, bind_ok] at run
  generalize read_frames_in_order space streams peer link crypto
    { recovery, summary := ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩,
      responses := Responses.Fit }
    payload context = draft at run
  have rollbackDraft (h :
      (do
        let (result, nextSpace, nextStreams, nextPeer, nextLink, nextCrypto, walk) ← draft
        match result with
        | .Ok _ =>
          match walk.responses with
          | .Fit => ok (core.result.Result.Ok walk.summary, nextSpace, nextStreams, nextPeer,
              nextLink, nextCrypto, walk.recovery)
          | .Overflow => ok (core.result.Result.Err (ReceiveError.Discard Discard.Responses),
              space, streams, peer, link, nextCrypto, recovery)
        | .Err error => ok (core.result.Result.Err (ReceiveError.Close error), space, streams,
            peer, link, nextCrypto, recovery)) =
          ok (core.result.Result.Err err, s', st', p', l', c', r')) :
      s' = space ∧ st' = streams ∧ p' = peer ∧ l' = link ∧ r' = recovery := by
    cases draft <;> simp at h
    rename_i result
    rcases result with ⟨outcome, _, _, _, _, _, walk⟩
    cases outcome
    · rcases walk with ⟨_, _, responses⟩
      cases responses <;> simp_all
    · simp_all
  simp at run
  split at run
  · exact rollbackDraft run
  · generalize Slice.index_usize payload 0#usize = kindResult at run
    cases kindResult <;> simp at run
    rename_i kind
    split at run
    · split at run
      · generalize read_stream streams payload 1#usize kind
          ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩ = decoded at run
        cases decoded <;> simp at run
        rename_i result
        rcases result with ⟨outcome, _, _⟩
        cases outcome with
        | Err _ =>
          clear rollbackDraft
          simp_all
        | Ok _ =>
          simp at run
          split at run
          · simp at run
          · exact rollbackDraft run
      · exact rollbackDraft run
    · exact rollbackDraft run

/-- Before sealing, a FIN requires the entire supplied range and cannot end
below data already sent. Once sealed, only a pending repair can carry a FIN,
at precisely the same final offset. Zero-length ranges use the same rule. -/
theorem carries_fin_spec (s : Streams) (row : Usize) (take supplied : U64) (finish : Bool)
    (inside : row.val < 16)
    (fits : (s.send_next.val[row.val]'(by simpa using inside)).val + take.val ≤ U64.max) :
    s.carries_fin row take supplied finish ⦃ fin =>
      let last := (s.send_next.val[row.val]'(by simpa using inside)).val + take.val
      let high := (s.send_high.val[row.val]'(by simpa using inside)).val
      let known := s.send_fin_known.val[row.val]'(by simpa using inside)
      let pending := s.send_fin_pending.val[row.val]'(by simpa using inside)
      fin = if known then pending && decide (last = high)
        else finish && decide (take = supplied) && decide (high ≤ last) ⦄ := by
  unfold Streams.carries_fin
  step*

def writeKeyRefusal {A : Type} (s : Connection A) : Option SendRefusal :=
  match s.application_write with
  | none => some .NoKeys
  | some keys => if keys.limit.val ≤ keys.packets.val then some .KeysSpent else none

/-- The translated guard distinguishes missing keys, exhausted keys, and
a usable key with confidentiality allowance for the next packet. -/
theorem write_key_refusal_spec {A : Type} (crypto : Aead A) (s : Connection A) :
    s.write_key_refusal crypto = ok (writeKeyRefusal s) := by
  unfold Connection.write_key_refusal writeKeyRefusal
  cases installed : s.application_write with
  | none => rfl
  | some keys =>
    simp only [UScalar.le_equiv]
    split <;> rfl

/-- A key refusal takes place before writing any octet, on both the fresh
and repair paths that use this writer. -/
theorem protected_write_key_refuses {A : Type} (crypto : Aead A) (s : Connection A)
    (packet data : Slice U8) (layout : ShortPacket) (stream : SentStream)
    (now : fictionet_core.Time) (reason : SendRefusal)
    (flight : s.stream_fits_flight crypto layout stream packet.len = ok true)
    (keys : writeKeyRefusal s = some reason) :
    s.transmit_stream crypto packet layout stream data now = ok (.Err reason, s, packet) := by
  simp [Connection.transmit_stream, flight, write_key_refusal_spec, keys]

def crypto := testing.Mask.Insts.Fictionet_engine_quic_shapeAead
def key : testing.Mask := ⟨Array.repeat 16#usize 3#u8⟩
def iv : Array U8 12#usize := Array.repeat 12#usize 7#u8

def config : Config where
  role := .Client
  local_cid := Array.repeat 20#usize 1#u8
  local_cid_len := 8#usize
  peer_cid := Array.repeat 20#usize 2#u8
  peer_cid_len := 8#usize
  local_max_ack_delay := 25#u64
  peer_max_ack_delay := 25#u64
  ack_delay_exponent := 3#u8
  idle_timeout := 30000#u64
  active_cid_limit := 2#usize
  peer_bidi_limit := 0#u64
  peer_uni_limit := 0#u64
  local_bidi_limit := 0#u64
  local_uni_limit := 0#u64
  max_data_local := 0#u64
  max_data_peer := 0#u64
  max_stream_data_local := 0#u64
  max_stream_data_peer := 0#u64
  send_limits := ⟨16#usize, 65536#usize, 16384#usize, 65536#usize⟩
  key_limit := 8388608#u64
  integrity_limit := 1#u64

set_option maxHeartbeats 1000000 in
/-- The translated RTT constructor initializes the default estimates exactly. -/
theorem initial_rtt_run :
    fictionet_core.rtt.quic.Quic.new ⟨333#u64, 1#u64⟩ =
      ok ⟨false, 0#u64, 0#u64, 333#u64, 167#u64, 0#u8⟩ := by
  obtain ⟨estimates, rtt, initialized⟩ := TableProofs.ok_of_spec
    (QuicRttProofs.initial_spec ⟨333#u64, 1#u64⟩)
  have exactEstimates : estimates = ⟨false, 0#u64, 0#u64, 333#u64, 167#u64, 0#u8⟩ := by
    have sampled := congrArg RttSpec.Quic.State.sampled initialized
    have latest := congrArg RttSpec.Quic.State.latest initialized
    have minimum := congrArg RttSpec.Quic.State.minimum initialized
    have smoothed := congrArg RttSpec.Quic.State.smoothed initialized
    have variation := congrArg RttSpec.Quic.State.variation initialized
    have count := congrArg RttSpec.Quic.State.count initialized
    cases estimates
    congr
    all_goals apply UScalar.eq_of_val_eq
    · exact latest
    · exact minimum
    · exact smoothed
    · exact variation
    · exact count
  exact exactEstimates ▸ rtt

set_option maxHeartbeats 1000000 in
/-- The configuration's transport parameters are valid and its send
limits well formed, so its stream control starts. -/
theorem config_control_run : ∃ control, stream_control config = ok (some control) := by
  simp (config := { decide := true }) [stream_control, config, stream.control.Control.new,
    stream.control.Parameters.valid, stream.control.Parameters.fits,
    stream.control.SendLimits.valid, stream.control.Lane.initial, stream.ID_LIMIT,
    BLOCKED_PERIOD_MS, STREAMS, lift, Array.index_usize, Array.repeat]

set_option maxHeartbeats 1000000 in
/-- The constructor starts a confirmed connection with an empty application space and FIN ledger. -/
theorem confirmed_constructor_run :
    ∃ initial, Connection.new crypto config key iv key iv = ok (some initial) ∧
      initial.auth_failures = 0#u64 ∧ initial.phase = .Confirmed ∧ initial.integrity_limit = 1#u64 ∧
      PacketSpace.new = ok initial.application ∧
      initial.streams.send_fin_acknowledged.val.getD 0 false = false ∧
      initial.recovery = ⟨⟨false, 0#u64, 0#u64, 333#u64, 167#u64, 0#u8⟩, 0#u64⟩ := by
  unfold Connection.new
  obtain ⟨control, started⟩ := config_control_run
  rw [started]
  simp only [config, CID, CIDS, STREAMS]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide)]
  have sum : core.num.U64.saturating_add 0#u64 0#u64 = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [core.num.U64.saturating_add_val_eq]
    simp
  simp only [sum, bind_ok, lift]
  rw [ite_eq_right (by decide)]
  have rtt := initial_rtt_run
  have configuredIds :
      PeerIds.with_initial 2#usize (Array.repeat 20#usize 2#u8) 8#usize ⦃ fun _ => True ⦄ := by
    simp only [PeerIds.with_initial, PeerIds.new, CIDS, bind_ok]
    step*
  obtain ⟨_, ids, _⟩ := TableProofs.ok_of_spec configuredIds
  simp [PacketSpace.new, keys, ids, rtt, fictionet_core.timers.TimerTable.new,
    fictionet_core.rtt.quic.Config.Insts.CoreDefaultDefault.default, Link.new,
    CryptoReceive.new]

set_option maxHeartbeats 1000000 in
/-- Exercise the translated constructor and the failure path at the last
permitted attempt and the first excess attempt. An ordinary receive after
closing refuses before touching the packet, even with application keys. -/
theorem authentication_failure_run :
    ∃ initial tolerated closed,
      Connection.new crypto config key iv key iv = ok (some initial) ∧
      Connection.discard crypto initial .Authentication =
        ok (.Discard .Authentication, tolerated) ∧
      tolerated.auth_failures = 1#u64 ∧ tolerated.phase = .Confirmed ∧
      Connection.discard crypto tolerated .Authentication =
        ok (.Close .AeadLimitReached, closed) ∧
      closed.auth_failures = 2#u64 ∧ closed.phase = .Closing ∧
      closed.close_error = some .AeadLimitReached ∧
      ∀ packet, Connection.receive crypto closed packet ⟨0#u64⟩ =
        ok (.Err (.Discard .Closed), closed, packet) := by
  obtain ⟨initial, created, count, phase, limit, _, _⟩ := confirmed_constructor_run
  let tolerated := { initial with auth_failures := 1#u64 }
  let closed := { tolerated with phase := State.Closing, auth_failures := 2#u64,
                                  close_error := some fictionet_engine_quic_shape.Error.AeadLimitReached }
  have within : (0#u64 : U64).val < (1#u64 : U64).val := by decide
  have atLimit : ¬ (1#u64 : U64).val < (1#u64 : U64).val := by decide
  have one : core.num.U64.saturating_add 0#u64 1#u64 = 1#u64 := by
    apply UScalar.eq_of_val_eq
    rw [core.num.U64.saturating_add_val_eq]
    simp
    scalar_tac
  have two : core.num.U64.saturating_add 1#u64 1#u64 = 2#u64 := by
    apply UScalar.eq_of_val_eq
    rw [core.num.U64.saturating_add_val_eq]
    simp
    scalar_tac
  have first : Connection.discard crypto initial .Authentication =
      ok (.Discard .Authentication, tolerated) := by
    simp only [authentication_failure_spec, count, limit, within, ↓reduceIte, tolerated, one]
  have excess : Connection.discard crypto tolerated .Authentication =
      ok (.Close .AeadLimitReached, closed) := by
    simp only [authentication_failure_spec, tolerated, limit, atLimit, ↓reduceIte, closed, two]
  exact ⟨initial, tolerated, closed, created, first, rfl, phase, excess,
    rfl, rfl, rfl, fun packet => closing_receive_spec crypto closed rfl packet _⟩

end QuicPacketTransitions

#print axioms QuicPacketTransitions.authentication_failure_spec
#print axioms QuicPacketTransitions.closing_receive_spec
#print axioms QuicPacketTransitions.frame_error_rollback
#print axioms QuicPacketTransitions.carries_fin_spec
#print axioms QuicPacketTransitions.write_key_refusal_spec
#print axioms QuicPacketTransitions.protected_write_key_refuses
#print axioms QuicPacketTransitions.authentication_failure_run
#print axioms QuicPacketTransitions.config_control_run
#print axioms QuicPacketTransitions.confirmed_constructor_run
