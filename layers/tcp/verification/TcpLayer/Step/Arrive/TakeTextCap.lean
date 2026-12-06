import TcpSegment
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerArrive

/-- The SYN arrival reads whether the row was in timeout recovery and keeps
the original recovery value for negotiation. -/
theorem syn_recovery_readback (r : congestion.Recovery) :
    (match r with
    | .None => ok (.None, false)
    | .Fast => ok (.Fast, false)
    | .Timeout => ok (.Timeout, true)) =
      ok (r, decide (r = .Timeout)) := by
  cases r <;> rfl

/-- A crossing SYN retains timeout recovery and otherwise keeps the recovery
chosen during negotiation. -/
theorem crossing_recovery_readback {B E : Type} (r : congestion.Recovery)
    (c : conn.Conn B E) :
    (if decide (r = .Timeout) && (¬ false) then
        ok { c with incarnation.congestion.recovery := .Timeout } else ok c) =
      ok { c with incarnation.congestion.recovery :=
        if r = .Timeout then .Timeout else c.incarnation.congestion.recovery } := by
  cases r <;> rfl

open TcpLayerAcceptable (lifted dist at_next in_win layerOk layerOk_eq and_low sub0_spec
  lift_seq_spec acceptable_spec ok_of_spec)

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- RFC 7323 section 5.3 as `rfc/tcp` states it, with TS.Recent valid:
the verdict accepts exactly a segment in the window that R1 does not
reject. -/
theorem paws_accept (st : TcpProtoSpec.TsState) (hv : st.tsRecentValid = true)
    (s : TcpProtoSpec.Segment) (tsVal : Option UInt32) (inW : Bool) :
    (TcpProtoSpec.paws st s tsVal inW).1 = .accept ↔
      (inW = true ∧ ¬ (s.header.flags.rst = false ∧
        ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v st.tsRecent = true)) := by
  unfold TcpProtoSpec.paws
  cases hr : s.header.flags.rst
  · cases tsVal with
    | none => cases inW <;> simp
    | some v =>
      simp only [hv, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      cases hl : TcpProtoSpec.lt32 v st.tsRecent
      · cases inW
        · simp
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
          split <;> simp [hl]
      · simp [hl]
  · cases inW <;> simp

section frames

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

theorem advance_una_frame (x d : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (h : arrive.Conn.advance_una iR iM eR eM x ack stamps = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = ack :=
  advance_una_inner_frame iR iM eR eM { x with recovery_exit := none } d ack stamps false h

theorem note_timestamp_frame (x d : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.note_timestamp iR iM eR eM x sg = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una := by
  unfold arrive.Conn.note_timestamp at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩)
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem note_timestamp_reopen (x d : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.note_timestamp iR iM eR eM x sg = ok d) :
    d.reopen = x.reopen := by
  unfold arrive.Conn.note_timestamp at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h <;> rw [← ok_inj h]
    · rw [← ok_inj h]

end frames

section text
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- RFC 5681 section 4.2: "A TCP receiver SHOULD send an immediate ACK when
the incoming segment fills in all or part of a gap in the sequence space."
`join_early_held` runs when text is taken at RCV.NXT while early text is
held past it (a gap is open), and it owes an ACK at once (`ack_owed`),
whether or not the text reaches the first early run. -/
theorem join_early_held_ack_owed (y d : conn.Conn B E)
    (h : arrive.Conn.join_early_held iR iM eR eM y = ok d) : d.incarnation.ack_owed = true := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨en, e⟩, he, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have hs1a : s1.ack_owed = true := by
    split at hs1
    · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      obtain ⟨_, rfl⟩ := refresh_cold_mask_only_mask iR iM eR eM _ s1 hs1
      rfl
    · rw [← ok_inj hs1]
  split at h
  · exact arrive_fin_ack_owed iR iM eR eM _ d h
  · rw [← ok_inj h]; exact hs1a

end text

section resets
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem restore_time_wait_state (y d : conn.Conn B E)
    (present : y.reopen.saved.isSome = true)
    (h : arrive.Conn.restore_time_wait iR iM eR eM y = ok d) : d.incarnation.state = .TimeWait := by
  exact (TcpLayerTier1.restore_time_wait_fields iR iM eR eM y d h present).1

end resets

section keptfin

/-- The receive count is capped at the stored FIN before it is written. -/
theorem take_text_cap {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {α : Type} (c : conn.Conn B E) (cnt : Usize) (K : Usize → Result α) :
    ∃ actual : Usize,
      actual.val = min cnt.val
        (if c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val
          then c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val else seq.FAR.val) ∧
      (do
        let i5 ← lift (UScalar.cast .U64 cnt)
        let i6 ← arrive.Conn.fin_room iR iM eR eM c
        let i7 ← seq.min64 i5 i6
        let count1 ← lift (UScalar.cast .Usize i7)
        K count1) = K actual := by
  obtain ⟨fr, hfr, hfrv⟩ := fin_room_spec iR iM eR eM c
  obtain ⟨m, hm⟩ : ∃ m, seq.min64 (UScalar.cast .U64 cnt) fr = ok m := by
    exact ⟨_, TcpEffect.min64_eq _ _⟩
  have hmv := TcpEffect.min64_val hm
  rw [cast_usize_u64] at hmv
  refine ⟨UScalar.cast .Usize m, ?_, by simp only [lift, bind_ok, hfr, hm]⟩
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  rw [UScalar.cast_val_eq, hmv, hfrv, hfar]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) cnt.hBounds)

end keptfin
end TcpLayerArrive
