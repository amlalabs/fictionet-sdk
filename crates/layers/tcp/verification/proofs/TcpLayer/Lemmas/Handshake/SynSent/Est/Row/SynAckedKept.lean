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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Arrive.ObserveRtt
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Arrive.SynAcked
import TcpLayer.Effect.Arrive.OfferWindow
import TcpLayer.Effect.Arrive.Agree

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines (callTime)
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstRow

theorem ite_ecn_fields (p : Prop) [Decidable p] (a : conn.Agreed) :
    (if p then { a with ecn := conn.Ecn.On } else a).send_mss = a.send_mss ∧
    (if p then { a with ecn := conn.Ecn.On } else a).send_shift = a.send_shift ∧
    (if p then { a with ecn := conn.Ecn.On } else a).receive_shift = a.receive_shift := by
  split <;> exact ⟨rfl, rfl, rfl⟩

/-! ## The row after the steps -/

/-- The fields the timer, RTT and idle bookkeeping of the steps leave as they were. -/
structure Kept {B E : Type} (x d : conn.Conn B E) : Prop where
  send : d.incarnation.send = x.incarnation.send
  state : d.incarnation.state = x.incarnation.state
  ack_owed : d.incarnation.ack_owed = x.incarnation.ack_owed
  recv : d.incarnation.recv = x.incarnation.recv
  agreed : d.incarnation.agreed = x.incarnation.agreed
  ends : d.incarnation.ends = x.incarnation.ends
  has_rx_ack_window : d.incarnation.has_rx_ack_window = x.incarnation.has_rx_ack_window
  last_rx_ack_window : d.incarnation.last_rx_ack_window = x.incarnation.last_rx_ack_window
  early : d.early = x.early
  recv_buffer : d.recv_buffer = x.recv_buffer
  send_buffer : d.send_buffer = x.send_buffer
  generation : d.generation = x.generation
  bound : d.bound = x.bound
  reset : d.reset = x.reset
  reports : d.reports = x.reports
  owes : d.owes = x.owes
  changed : d.changed = x.changed

theorem Kept.trans {B E : Type} {x y z : conn.Conn B E} (h1 : Kept x y) (h2 : Kept y z) :
    Kept x z :=
  ⟨h2.send.trans h1.send, h2.state.trans h1.state, h2.ack_owed.trans h1.ack_owed,
    h2.recv.trans h1.recv, h2.agreed.trans h1.agreed, h2.ends.trans h1.ends,
    h2.has_rx_ack_window.trans h1.has_rx_ack_window,
    h2.last_rx_ack_window.trans h1.last_rx_ack_window, h2.early.trans h1.early,
    h2.recv_buffer.trans h1.recv_buffer, h2.send_buffer.trans h1.send_buffer,
    h2.generation.trans h1.generation, h2.bound.trans h1.bound, h2.reset.trans h1.reset,
    h2.reports.trans h1.reports, h2.owes.trans h1.owes, h2.changed.trans h1.changed⟩

/-- Every row is `Kept` from itself; record updates of other fields close the
same way. -/
macro "kept_rfl" : tactic =>
  `(tactic| exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩)

private theorem refresh_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') : Kept c c' := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c c' h
  kept_rfl

private theorem sample_from_ack_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (stamps : Option (U32 × U32)) (una ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM c stamps una ack = ok c') : Kept c c' := by
  obtain ⟨_, _, _, e⟩ := TcpEffect.sample_from_ack_changes iR iM eR eM c c' stamps _ ack h
  rw [e]
  kept_rfl

private theorem set_retransmit_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM c t = ok c') : Kept c c' := by
  rewrite [conn.Conn.set_retransmit_eq] at h
  rw [← ok_inj h]
  kept_rfl

private theorem arm_idle_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM c = ok c') : Kept c c' := by
  rw [TcpEffect.arm_idle_eq] at h
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- `alive.Conn.heard` keeps the fields of `Kept`. -/
theorem heard_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM c now = ok c') : Kept c c' := by
  cases (TcpLayerHeard.heard_effect _ _ _ _ _ _ _).mp h with
  | on _ h =>
    refine Kept.trans ?_ (arm_idle_kept iR iM eR eM _ c' h)
    kept_rfl
  | off => kept_rfl

/-- `arrive.Conn.syn_acked` keeps the fields of `Kept`. -/
theorem syn_acked_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.syn_acked iR iM eR eM c sg = ok c') : Kept c c' := by
  have idleKept {s3 : conn.Conn B E} (hidle : TcpEffect.SynAckedIdle iR iM eR eM s3 c') :
      Kept s3 c' := by
    match hidle with
    | .on (arm_ok := harm) .. => exact arm_idle_kept iR iM eR eM s3 c' harm
    | .off .. => kept_rfl
  rw [TcpEffect.syn_acked_effect] at h
  match h with
  | .drained (self1 := s1) (self2 := s1b) (self3 := s2)
      (sample_ok := hs1) (refresh_ok := hs1b) (retransmit_ok := hs2) (idle := hidle) .. =>
    have p1 : Kept c s1 :=
      Kept.trans (by kept_rfl) (sample_from_ack_kept iR iM eR eM _ s1 sg.stamps _ _ hs1)
    have p1b : Kept s1 s1b :=
      Kept.trans (by kept_rfl) (refresh_kept iR iM eR eM _ s1b hs1b)
    have p2 : Kept s1b s2 := set_retransmit_kept iR iM eR eM s1b s2 _ hs2
    exact p1.trans (p1b.trans (p2.trans (idleKept hidle)))
  | .armed (self1 := s1) (self2 := s1b) (self3 := s2)
      (sample_ok := hs1) (refresh_ok := hs1b) (retransmit_ok := hs2) (idle := hidle) .. =>
    have p1 : Kept c s1 :=
      Kept.trans (by kept_rfl) (sample_from_ack_kept iR iM eR eM _ s1 sg.stamps _ _ hs1)
    have p1b : Kept s1 s1b :=
      Kept.trans (by kept_rfl) (refresh_kept iR iM eR eM _ s1b hs1b)
    have p2 : Kept s1b s2 :=
      Kept.trans (by kept_rfl) (set_retransmit_kept iR iM eR eM _ s2 _ hs2)
    exact p1.trans (p1b.trans (p2.trans (idleKept hidle)))

/-- `arrive.Conn.offer_window` sets only the receive edge. -/
theorem offer_window_shape {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : arrive.Conn.offer_window iR iM eR eM c = ok c') :
    ∃ edge : U64, c' = { c with incarnation :=
      { c.incarnation with recv := { c.incarnation.recv with edge := edge } } } := by
  rw [TcpEffect.offer_window_effect] at h
  cases h
  exact ⟨_, rfl⟩

/-! ## The run exists -/

private theorem arm_idle_rtt {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM c = ok c') :
    c'.incarnation.rtt = c.incarnation.rtt ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config := by
  rw [TcpEffect.arm_idle_eq] at h
  rw [← ok_inj h]
  exact ⟨rfl, rfl⟩

/-- `alive.Conn.heard` keeps the RTT estimator and its configuration. -/
theorem heard_rtt {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM c now = ok c') :
    c'.incarnation.rtt = c.incarnation.rtt ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config := by
  cases (TcpLayerHeard.heard_effect _ _ _ _ _ _ _).mp h with
  | on _ h =>
    have k := arm_idle_rtt iR iM eR eM _ c' h
    exact k
  | off => exact ⟨rfl, rfl⟩

/-- `arrive.Conn.agree` keeps the RTT estimator and its configuration. -/
theorem agree_rtt {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (mss : Option U16) (ws : Option U8) (stamps : Option (U32 × U32))
    (sack_perm : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree iR iM eR eM c mss ws stamps sack_perm shift = ok c') :
    c'.incarnation.rtt = c.incarnation.rtt ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config := by
  rw [TcpEffect.agree_effect] at h
  match h with
  | .agreed (refresh_ok := href) .. =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ c' href
    exact ⟨rfl, rfl⟩

/-- `alive.Conn.heard` keeps the packet table. -/
theorem heard_flight {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM c now = ok c') : c'.flight = c.flight := by
  cases (TcpLayerHeard.heard_effect _ _ _ _ _ _ _).mp h with
  | on _ h =>
    rw [TcpEffect.arm_idle_eq] at h
    rw [← ok_inj h]
  | off => rfl

/-- `arrive.Conn.agree` keeps the packet table. -/
theorem agree_flight {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (mss : Option U16) (ws : Option U8) (stamps : Option (U32 × U32))
    (sack_perm : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree iR iM eR eM c mss ws stamps sack_perm shift = ok c') :
    c'.flight = c.flight := by
  rw [TcpEffect.agree_effect] at h
  match h with
  | .agreed (refresh_ok := href) .. =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ c' href
    rfl

end TcpLayerTopHandshakeSynSentEstRow
