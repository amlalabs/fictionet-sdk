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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Handshake.SynRecv.Specs
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoHost

open TcpLayerArrive (ok_inj)

/-- `arrive_open` on an ESTABLISHED row and a segment without text that
acknowledges exactly SND.UNA: the header-predicted pure ACK needs SND.UNA <
SEG.ACK (arrive.rs, `arrive_open`), so the segment takes
`arrive_open_general` whether or not the header was predicted. -/
theorem arrive_open_same_ack_pure {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8) (hest : c.state = .Established)
    (htext : sg.text.val = 0) (hge : 4294967296 ≤ c.send.una.val)
    (hlim : c.send.una.val < 2 ^ 62) (hak : sg.ack.val = c.send.una.val % 4294967296) :
    arrive.Conn.arrive_open bR bM eR eM c sg bytes =
      arrive.Conn.arrive_open_general bR bM eR eM c sg bytes := by
  obtain ⟨w, hw, -⟩ := TcpLayerArrive.wire_val c.recv.next
  obtain ⟨bp, hbp, -⟩ := TcpLayerTopHandshakeSynRecvSpecs.paws_rejects_fields_spec bR bM eR eM c
    sg.flags sg.stamps
  obtain ⟨a, ha, hav⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.send.una
    sg.ack hlim)
  have haeq : a.val = c.send.una.val := by
    rw [hav]
    exact (TcpLayerAcceptable.at_next _ _ hge (by have := sg.ack.hBounds; scalar_tac)).mpr hak
  have hnlt : ¬ (c.send.una < a) := by
    intro hh; have : c.send.una.val < a.val := hh; omega
  have hnt : ¬ (sg.text > 0#usize) := by
    intro hh; have : (0#usize).val < sg.text.val := hh; simp at this; omega
  have nativeState : c.incarnation.state = .Established := hest
  have he : ({ c with incarnation := { c.incarnation with
      state := conn.State.Established
      idle := c.incarnation.idle
      agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps }
      send := { c.incarnation.send with fin := c.incarnation.send.fin } } } : conn.Conn B E) = c := by
    rw [← nativeState]
  have bind_eq {α β : Type} {m : Result α} {k : α → Result β} {r : Result β} (P : α → Prop)
      (hm : ∃ a, m = ok a ∧ P a) (hk : ∀ a, P a → k a = r) : Std.bind m k = r := by
    obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hk a hpa
  unfold arrive.Conn.arrive_open
  rw [nativeState]
  simp only [bind_ok, uncurry_apply_pair, lift, hw]
  refine bind_eq (fun p : conn.Fin × Bool => p.1 = c.send.fin) ?_ ?_
  · cases c.send.fin <;> exact ⟨_, rfl, rfl⟩
  rintro ⟨f, b1⟩ hf
  dsimp only at hf; subst hf
  refine bind_eq (fun p : conn.Idle × Bool => p.1 = c.incarnation.idle) ?_ ?_
  · cases idle : c.incarnation.idle <;> exact ⟨_, rfl, rfl⟩
  rintro ⟨i8, b2⟩ hi
  dsimp only at hi; subst hi
  refine bind_eq (fun p : conn.Stamps × Bool => p.1 = c.agreed.stamps) ?_ ?_
  · cases c.agreed.stamps <;> exact ⟨_, rfl, rfl⟩
  rintro ⟨s1, b4⟩ hs
  dsimp only at hs; subst hs
  simp only [uncurry_apply_pair, he, hbp, bind_ok]
  split
  · rw [ha, bind_ok]
    simp only [hnlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · rfl

#print axioms arrive_open_same_ack_pure

/-- `arrive_open_with`'s general branch (arrive.rs, `arrive_open_with`): on a
row not in TIME-WAIT, SACK blocks with <ACK> on a SACK row, or CE on an ECN
row, run `arrive_open_general_with` with the decoded SACK blocks and the CE
mark. -/
theorem route_general {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (bytes : Slice U8) (ce : Bool) (_now : U64) (hstw : c.state ≠ .TimeWait)
    (inactive : c.state ≠ .SynReceived ∨ c.incarnation.send_cold.crossing ≠ .Awaited)
    (hsel : (((match c.agreed.sack with | .On => true | .Off => false) &&
            decide (decoded.options.sack_len > 0#u8) &&
            ((sg.flags &&& arrive.ACK) != 0#u8)) ||
          (ce && (match c.agreed.ecn with | .On => true | .Off => false))) = true) :
    ∀ twOffers, arrive.Conn.arrive_open_with bR bM eR eM c decoded sg bytes ce twOffers =
      arrive.Conn.arrive_open_general_with bR bM eR eM c sg bytes decoded.options.sack
        decoded.options.sack_len ce := fun twOffers => by
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec bR bM eR eM c decoded sg bytes
    ce twOffers hstw inactive]
  exact ite_eq_left_of_eq_true _ _ (eq_true hsel)

#print axioms route_general

/-- `arrive_open_with` on an ESTABLISHED row, neither SACK blocks with <ACK>
on a SACK row nor CE on an ECN row, a segment without text acknowledging
exactly SND.UNA: `arrive_open` falls through to `arrive_open_general`
(`arrive_open_same_ack_pure`), which is `arrive_open_general_with` with no
SACK blocks and no CE mark (arrive.rs, `arrive_open_general`). -/
theorem route_same_ack_pure {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (bytes : Slice U8) (ce : Bool) (_now : U64) (hest : c.state = .Established)
    (hsel : (((match c.agreed.sack with | .On => true | .Off => false) &&
            decide (decoded.options.sack_len > 0#u8) &&
            ((sg.flags &&& arrive.ACK) != 0#u8)) ||
          (ce && (match c.agreed.ecn with | .On => true | .Off => false))) = false)
    (htext : sg.text.val = 0) (hge : 4294967296 ≤ c.send.una.val)
    (hlim : c.send.una.val < 2 ^ 62) (hak : sg.ack.val = c.send.una.val % 4294967296) :
    ∀ twOffers, arrive.Conn.arrive_open_with bR bM eR eM c decoded sg bytes ce twOffers =
      arrive.Conn.arrive_open_general_with bR bM eR eM c sg bytes
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false := fun twOffers => by
  have hstw : c.state ≠ .TimeWait := by rw [hest]; intro h; cases h
  have hif {α : Type} {p : Prop} [Decidable p] (a b : α) (h : ¬ p) : (if p then a else b) = b := by
    simp [h]
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec bR bM eR eM c decoded sg bytes
    ce twOffers hstw (.inl (by
      change c.state ≠ .SynReceived
      rw [hest]
      exact conn.State.noConfusion))]
  refine (hif _ _ ?_).trans ?_
  · exact fun hh => Bool.false_ne_true (hsel.symm.trans hh)
  · rw [arrive_open_same_ack_pure bR bM eR eM c sg bytes hest htext hge hlim hak]
    rfl

#print axioms route_same_ack_pure

end TcpLayerTopDataGeneralGoHost
