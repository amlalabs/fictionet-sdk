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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

/-! # TcpLayerTopDataGeneralGoReactCong: RowFrame, RoundKeep, SackRoundRead, RoundRepair and ColdFrame -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

section DuplicateQuiet
open TcpLayerArrive (bind_ok_inv ok_inj)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The send sequence variables, the settings, the SACK scoreboard, the
previous loss window, the episode's flight, budget and round segments, and
Limited Transmit's octets (`limited_sent`: only `clear_limited_transmit` on a
fast retransmit or a SACK loss entry, and a send, write it), which the
duplicate ACK steps that start no fast retransmit keep. -/
def RowFrame (c d : conn.Conn B E) : Prop :=
  d.send = c.send ∧ d.settings = c.settings ∧ d.sacked = c.sacked ∧
  d.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
  d.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
  d.send_cold.loss_flight = c.send_cold.loss_flight ∧
  d.send_cold.ep_seg_budget = c.send_cold.ep_seg_budget ∧
  d.send_cold.ep_last_seq = c.send_cold.ep_last_seq ∧
  (d.send_cold.ep_min_until, d.send_cold.ep_round_until) =
    (c.send_cold.ep_min_until, c.send_cold.ep_round_until) ∧
  d.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment ∧
  d.send_cold.limited_sent = c.send_cold.limited_sent

theorem RowFrame.refl (c : conn.Conn B E) : RowFrame c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RowFrame.trans {c d e : conn.Conn B E} (h1 : RowFrame c d) (h2 : RowFrame d e) :
    RowFrame c e := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11⟩

/-- The recovery round's send count across an ACK step: kept, or the round
ended there (`ep_round_check` sets it to zero; RFC 5681 section 4.3). -/
def RoundKeep (c d : conn.Conn B E) : Prop :=
  d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨ d.send_cold.ep_seg_sent = 0#u64

theorem RoundKeep.of_eq {c d : conn.Conn B E}
    (h : d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent) : RoundKeep c d := Or.inl h

theorem RoundKeep.trans {c d e : conn.Conn B E} (h1 : RoundKeep c d) (h2 : RoundKeep d e) :
    RoundKeep c e := by
  rcases h2 with h2 | h2
  · show _ ∨ _
    rw [h2]; exact h1
  · exact Or.inr h2

private theorem ep_round_check_count {x d : conn.Conn B E} {covered : Bool}
    (h : arrive.Conn.ep_round_check iR iM eR eM x covered = ok d) :
    d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∨
      (d.send_cold.ep_seg_sent = 0#u64 ∧ (covered = true ∨ x.congestion.repair = .Sack)) := by
  unfold arrive.Conn.ep_round_check at h
  cases repair : x.incarnation.congestion.repair <;>
    rw [repair, bind_ok] at h <;> simp only [uncurry_apply_pair] at h <;>
    split at h <;> rw [← ok_inj h]
  · rename_i reset
    simp only [Bool.false_and, Bool.or_false, Bool.and_eq_true] at reset
    exact Or.inr ⟨rfl, Or.inl reset.1⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, Or.inr rfl⟩
  · exact Or.inl rfl

/-- `ep_round_check` keeps the round's send count or ends the round. -/
theorem ep_round_check_round {x d : conn.Conn B E} {covered : Bool}
    (h : arrive.Conn.ep_round_check iR iM eR eM x covered = ok d) : RoundKeep x d := by
  rcases ep_round_check_count h with kept | ⟨reset, _⟩
  · exact Or.inl kept
  · exact Or.inr reset

/-- `ep_round_ack` keeps the round's send count or ends the round. -/
theorem ep_round_ack_round {x d : conn.Conn B E} {ack : U64}
    (h : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) : RoundKeep x d := by
  unfold arrive.Conn.ep_round_ack at h
  exact ep_round_check_round h

/-- The SACK blocks keep the round's send count or end the round. -/
theorem ingest_sack_blocks_round {x d : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {insp l : Bool}
    {newUna : U64}
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM x sack sack_len insp newUna = ok (l, d)) :
    RoundKeep x d := by
  unfold arrive.Conn.ingest_sack_blocks at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨s1, r1, cv, lr⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨rc, b⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨self2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM self1 _ hs2
  split at hs1
  · have h1 := ep_round_check_round hs1
    exact h1
  · rw [← ok_inj hs1]; exact Or.inl rfl

/-- A non-advancing ACK can reset the send count by ingesting a SACK. -/
def SackRoundRead (c d : conn.Conn B E) : Prop :=
  d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
    (d.send_cold.ep_seg_sent = 0#u64 ∧ c.agreed.sack = .On)

theorem SackRoundRead.keep {c d e : conn.Conn B E} (h : SackRoundRead c d)
    (same : e.send_cold.ep_seg_sent = d.send_cold.ep_seg_sent) :
    SackRoundRead c e := by
  unfold SackRoundRead at h ⊢
  rwa [same]

/-- The round's send count across a step that ends the round only on time: kept, or zero on a
row whose loss repair is SACK (`ep_round_check` with nothing covered: its timed reset reads
`Repair::Sack`). -/
def RoundRepair (c d : conn.Conn B E) : Prop :=
  d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
    (d.send_cold.ep_seg_sent = 0#u64 ∧ c.congestion.repair = .Sack)

/-- `ep_round_check` with no covered run ends the round only by time, which needs SACK repair. -/
theorem ep_round_check_false_repair {x d : conn.Conn B E}
    (h : arrive.Conn.ep_round_check iR iM eR eM x false = ok d) : RoundRepair x d := by
  rcases ep_round_check_count h with kept | ⟨reset, covered | sack⟩
  · exact Or.inl kept
  · cases covered
  · exact Or.inr ⟨reset, sack⟩

/-- The cold send fields `cong_sync` reads apart from the round's segment
count: the previous loss window, the episode's flight and budget, and the
round's last segment; and Limited Transmit's octets (`limited_sent`). -/
def ColdFrame (c d : conn.Conn B E) : Prop :=
  d.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
  d.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
  d.send_cold.loss_flight = c.send_cold.loss_flight ∧
  d.send_cold.ep_seg_budget = c.send_cold.ep_seg_budget ∧
  d.send_cold.ep_last_seq = c.send_cold.ep_last_seq ∧
  (d.send_cold.ep_min_until, d.send_cold.ep_round_until) =
    (c.send_cold.ep_min_until, c.send_cold.ep_round_until) ∧
  d.send_cold.limited_sent = c.send_cold.limited_sent

theorem ColdFrame.trans {c d e : conn.Conn B E} (h1 : ColdFrame c d) (h2 : ColdFrame d e) :
    ColdFrame c e := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7⟩

theorem ColdFrame.of_eq {c d : conn.Conn B E} (h : d.send_cold = c.send_cold) : ColdFrame c d := by
  unfold ColdFrame; rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RowFrame.cold {c d : conn.Conn B E} (h : RowFrame c d) : ColdFrame c d := by
  obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, -, h11⟩ := h
  exact ⟨h4, h5, h6, h7, h8, h9, h11⟩

end DuplicateQuiet

end TcpLayerTopDataGeneralGoReactCong
