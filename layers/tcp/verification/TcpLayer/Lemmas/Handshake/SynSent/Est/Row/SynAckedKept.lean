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
import TcpLayer.Lemmas.Alive.HeardOff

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

private theorem sample_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM c echo = ok c') : Kept c c' := by
  unfold arrive.Conn.sample at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · rw [← ok_inj h]; kept_rfl
  · obtain ⟨_, _, rfl⟩ := TcpLayerArrive.observe_rtt_result iR iM eR eM _ _ _ h
    kept_rfl

private theorem sample_from_ack_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM c stamps ack = ok c') : Kept c c' := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, hp, h⟩ := bind_ok_inv h
  have hs : s = c.incarnation.agreed.stamps := by
    cases hst : c.incarnation.agreed.stamps <;> rw [hst] at hp <;>
      simp only [ok.injEq, Prod.mk.injEq] at hp <;> exact hp.1.symm
  subst hs
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · unfold arrive.Conn.sample_karn at h
      split at h
      · rw [← ok_inj h]; kept_rfl
      · obtain ⟨_, _, rfl⟩ := TcpLayerArrive.observe_rtt_result iR iM eR eM _ _ _ h
        kept_rfl
    · rw [← ok_inj h]; kept_rfl
  · simp only [↓reduceIte] at h
    cases hsg : stamps with
    | none => rw [hsg] at h; dsimp only at h; rw [← ok_inj h]; kept_rfl
    | some p =>
      rcases p with ⟨_, echo⟩
      rw [hsg] at h; simp only at h
      refine Kept.trans ?_ (sample_kept iR iM eR eM _ c' echo h)
      kept_rfl

private theorem set_retransmit_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM c t = ok c') : Kept c c' := by
  unfold conn.Conn.set_retransmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  kept_rfl

private theorem arm_idle_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM c = ok c') : Kept c c' := by
  unfold alive.Conn.arm_idle at h
  cases hst : c.incarnation.state <;> rw [hst] at h <;> dsimp only at h <;>
  · obtain ⟨w, hw, h⟩ := bind_ok_inv h
    rw [← ok_inj hw] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact ⟨rfl, hst.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩

/-- `alive.Conn.heard` keeps the fields of `Kept`. -/
theorem heard_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM c now = ok c') : Kept c c' := by
  unfold alive.Conn.heard at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [TcpLayerAliveHeardOff.off_branch] at h; rw [← ok_inj h]; kept_rfl
  · simp only [↓reduceIte] at h
    refine Kept.trans ?_ (arm_idle_kept iR iM eR eM _ c' h)
    kept_rfl

/-- `arrive.Conn.syn_acked` keeps the fields of `Kept`. -/
theorem syn_acked_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.syn_acked iR iM eR eM c sg = ok c') : Kept c c' := by
  unfold arrive.Conn.syn_acked at h
  obtain ⟨t, _, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨s1b, hs1b, h⟩ := bind_ok_inv h
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  have p1 : Kept c s1 := by
    refine Kept.trans ?_ (sample_from_ack_kept iR iM eR eM _ s1 sg.stamps c.incarnation.send.una hs1)
    kept_rfl
  have p1b : Kept s1 s1b := by
    refine Kept.trans ?_ (refresh_kept iR iM eR eM _ s1b hs1b)
    kept_rfl
  have p2 : Kept s1b s2 := by
    split at hs2
    · exact set_retransmit_kept iR iM eR eM _ s2 _ hs2
    · obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
      obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
      refine Kept.trans ?_ (set_retransmit_kept iR iM eR eM _ s2 _ hs2)
      kept_rfl
  have p3 : Kept s2 c' := by
    split at h
    · exact arm_idle_kept iR iM eR eM s2 c' h
    · rw [← ok_inj h]; kept_rfl
  exact p1.trans (p1b.trans (p2.trans p3))

/-- `arrive.Conn.offer_window` sets only the receive edge. -/
theorem offer_window_shape {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : arrive.Conn.offer_window iR iM eR eM c = ok c') :
    ∃ edge : U64, c' = { c with incarnation :=
      { c.incarnation with recv := { c.incarnation.recv with edge := edge } } } := by
  unfold arrive.Conn.offer_window at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  exact ⟨_, (ok_inj h).symm⟩

/-! ## The run exists -/

private theorem arm_idle_rtt {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM c = ok c') :
    c'.incarnation.rtt = c.incarnation.rtt ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config := by
  unfold alive.Conn.arm_idle at h
  cases hst : c.incarnation.state <;> rw [hst] at h <;> dsimp only at h <;>
  · obtain ⟨w, hw, h⟩ := bind_ok_inv h
    rw [← ok_inj hw] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact ⟨rfl, rfl⟩

/-- `alive.Conn.heard` keeps the RTT estimator and its configuration. -/
theorem heard_rtt {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM c now = ok c') :
    c'.incarnation.rtt = c.incarnation.rtt ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config := by
  unfold alive.Conn.heard at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [TcpLayerAliveHeardOff.off_branch] at h; rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · simp only [↓reduceIte] at h
    have k := arm_idle_rtt iR iM eR eM _ c' h
    exact k

/-- `arrive.Conn.agree` keeps the RTT estimator and its configuration. -/
theorem agree_rtt {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (mss : Option U16) (ws : Option U8) (stamps : Option (U32 × U32))
    (sack_perm : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree iR iM eR eM c mss ws stamps sack_perm shift = ok c') :
    c'.incarnation.rtt = c.incarnation.rtt ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config := by
  unfold arrive.Conn.agree at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ c' h
  exact ⟨rfl, rfl⟩

end TcpLayerTopHandshakeSynSentEstRow
