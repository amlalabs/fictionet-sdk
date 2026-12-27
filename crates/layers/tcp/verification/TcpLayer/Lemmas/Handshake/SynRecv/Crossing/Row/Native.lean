import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Arm
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Ring.Capacity

/-! # The SYN-RECEIVED crossing SYN,ACK: what `crossing_syn_ack` takes

On a row marked `Arrived`, the first crossed SYN,ACK settles the crossing.
It may disable ECN. The row keeps its Window Scale and Timestamp agreement
and MSS: the peer's initial SYN decided them (arrive.rs `crossing_syn_ack`).

`crossing_syn_ack_take` gives the resulting row as an update and states
when ECN changes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpProtoSpec.HostCalls (tcpShiftFor)
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeSynRecvCrossingRowNative

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether `crossing_syn_ack` turns ECN off: the segment is a SYN that is not
an ECN-setup SYN,ACK (RFC 3168 section 6.1.1: ECE set and CWR clear). -/
def EcnTurnsOff (sg : arrive.Seg) : Prop :=
  (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true ∧
    ¬((TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true ∧
      (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr = false)

theorem ring_capacity_val (lw : PoolProofs.Lawful iR iM) (r : ring.Ring B) :
    ∃ cap : Usize, ring.Ring.capacity iR iM r = ok cap ∧ cap.val = (lw.view r.storage).length := by
  exact ⟨_, TcpEffect.capacity_lawful lw r, Slice.len_val _⟩

/-- `crossing_syn_ack` on a row marked `Arrived`. -/
theorem crossing_syn_ack_take (lw : PoolProofs.Lawful iR iM) (c c' : conn.Conn B E)
    (sg : arrive.Seg)
    (arrived : c.incarnation.send_cold.crossing = .Arrived)
    (h : arrive.Conn.crossing_syn_ack iR iM eR eM c sg = ok c') :
    c' = { c with incarnation := { c.incarnation with
      agreed := { c.incarnation.agreed with
        send_shift := c'.incarnation.agreed.send_shift
        receive_shift := c'.incarnation.agreed.receive_shift
        scaling := c'.incarnation.agreed.scaling
        ecn := c'.incarnation.agreed.ecn }
      ecn := { c.incarnation.ecn with ece_owed := c'.incarnation.ecn.ece_owed }
      send_cold := { c.incarnation.send_cold with crossing := .Settled }
      cold_mask := c'.incarnation.cold_mask } } ∧
    (EcnTurnsOff sg → c'.incarnation.agreed.ecn = .Off ∧ c'.incarnation.ecn.ece_owed = false) ∧
    (¬ EcnTurnsOff sg → c'.incarnation.agreed.ecn = c.incarnation.agreed.ecn ∧
      c'.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed) ∧
    (c'.incarnation.agreed.scaling = c.incarnation.agreed.scaling ∧
      c'.incarnation.agreed.send_shift = c.incarnation.agreed.send_shift ∧
      c'.incarnation.agreed.receive_shift = c.incarnation.agreed.receive_shift) ∧
    c'.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
      c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val ∧
    ColdMaskSound c' := by
  -- The ECN part (RFC 3168 section 6.1.1).
  obtain ⟨syn, ece, cwr, hf1, hf2, hf3, refresh⟩ :=
    TcpEffect.crossing_syn_ack_settled iR iM eR eM arrived h
  have hE : arrive.has sg.flags arrive.ECE = ok (TcpProtoSpec.Flags.ofNat sg.flags.val).ece :=
    TcpLayerHas.has_bit sg.flags _ 6 (by simp [arrive.ECE_eq])
  rw [TcpLayerArrive.has_syn] at hf1
  rw [hE] at hf2
  rw [TcpLayerArrive.has_cwr] at hf3
  obtain rfl := ok_inj hf1
  obtain rfl := ok_inj hf2
  obtain rfl := ok_inj hf3
  obtain ⟨ha, -, hoff, hkeep⟩ :=
    TcpLayerTopHandshakeSynRecvCrossingArm.crossingSettled_ecn c
      (TcpProtoSpec.Flags.ofNat sg.flags.val).syn (TcpProtoSpec.Flags.ofNat sg.flags.val).ece
      (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr
  have turns : EcnTurnsOff sg ↔ TcpEffect.crossingEcnOff
      (TcpProtoSpec.Flags.ofNat sg.flags.val).syn (TcpProtoSpec.Flags.ofNat sg.flags.val).ece
      (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr = true := by
    unfold EcnTurnsOff TcpEffect.crossingEcnOff
    cases (TcpProtoSpec.Flags.ofNat sg.flags.val).syn <;>
      cases (TcpProtoSpec.Flags.ofNat sg.flags.val).ece <;>
      cases (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr <;> simp
  obtain ⟨e, sound⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM _ c' refresh
  have limited := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_lim iR iM eR eM _ _ refresh
  have agreed := congrArg (·.incarnation.agreed) e
  have ecn := congrArg (·.incarnation.ecn) e
  dsimp only at agreed ecn
  refine ⟨?_, fun off => ?_, fun on => ?_, ?_, limited, sound⟩
  · rw [agreed, ecn]
    refine e.trans ?_
    unfold TcpEffect.crossingSettled
    cases TcpEffect.crossingEcnOff _ _ _ <;> rfl
  · rw [agreed, ecn]; exact hoff (turns.mp off)
  · obtain ⟨h1, h2⟩ := hkeep (Bool.eq_false_iff.mpr (on ∘ turns.mpr))
    rw [agreed, ecn, h1, h2]; exact ⟨rfl, rfl⟩
  · rw [agreed, ha]; exact ⟨rfl, rfl, rfl⟩

#print axioms crossing_syn_ack_take

end TcpLayerTopHandshakeSynRecvCrossingRowNative
