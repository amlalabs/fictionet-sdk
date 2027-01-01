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
import TcpLayer.Effect.Arrive.AcceptAck
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

/-! # TcpLayerTopDataGeneralGoSameAckFields: the handle_ece block, guard and cut, and SameAckFirst -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields
open TcpLayerArrive (ok_inj bind_ok_inv)

/-! ## The processed row's ECN state on the same-ACK slice -/

section Row

open TcpLayerTopDataGeneralGo


open TcpLayerSackInv (RunsInv)

open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- ECN is on and the segment carries ECN-Echo: the ACK check calls `handle_ece`. -/
def eceBlock (c : conn.Conn B E) (sg : arrive.Seg) : Bool :=
  ecnOn c && ((sg.flags &&& arrive.ECE) != 0#u8)

/-- The ECN step of `accept_ack` calls `handle_ece` on this test. -/
theorem eceBlock_of_step {c d : conn.Conn B E} {sg : arrive.Seg} {ece : Bool}
    (step : TcpEffect.AcceptAckEce iR iM eR eM c sg d ece) : ece = eceBlock c sg := by
  cases step with
  | ece on flag _ => simp [eceBlock, ecnOn, show c.agreed.ecn = .On from on, flag]
  | plain none =>
    rcases none with off | clear
    · simp [eceBlock, ecnOn, show c.agreed.ecn = .Off from off]
    · simp [eceBlock, clear]

/-- `handle_ece`'s guard: our SYN is unacknowledged (SND.UNA = ISS: nothing we sent was
ECN-Capable, RFC 3168 section 6.1.1), or the window of the last reduction is not yet
acknowledged, or nothing new was sent since (RFC 3168 section 6.1.2). -/
def eceGuard (c : conn.Conn B E) : Prop :=
  c.send.una.val = c.send.iss.val ∨ c.send.una.val < c.ecn.reduced_until.val ∨
    (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val

/-- `handle_ece` reduces: ECN-Echo on, the guard fails. -/
def eceCut (c : conn.Conn B E) (sg : arrive.Seg) : Prop := eceBlock c sg = true ∧ ¬ eceGuard c

instance (c : conn.Conn B E) (sg : arrive.Seg) : Decidable (eceCut c sg) := by
  unfold eceCut eceGuard; infer_instance

/-- While our SYN is unacknowledged (SND.UNA = ISS) `handle_ece` returns at its guard: no cut. -/
theorem not_eceCut_of_una_iss {c : conn.Conn B E} {sg : arrive.Seg}
    (h : c.send.una.val = c.send.iss.val) : ¬ eceCut c sg :=
  fun hc => hc.2 (Or.inl h)

/-- A cut happens only past our SYN (SND.UNA ≠ ISS). -/
theorem eceCut_una_ne_iss {c : conn.Conn B E} {sg : arrive.Seg} (hc : eceCut c sg) :
    c.send.una.val ≠ c.send.iss.val :=
  fun h => hc.2 (Or.inl h)

/-- Past our SYN the guard is the reduction window's (RFC 3168 section 6.1.2). -/
theorem eceGuard_iff_of_ne {c : conn.Conn B E} (h : c.send.una.val ≠ c.send.iss.val) :
    eceGuard c ↔ (c.send.una.val < c.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) :=
  ⟨fun g => g.resolve_left h, Or.inr⟩

/-- The arrival starts fast retransmit (`hthird` of the third-duplicate host step). A FIN|ACK
is never a duplicate ACK (RFC 5681 section 2; native `accept_ack` reads `!FIN`). -/
def SameAckFirst (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
    DuplicateFirstGuard c sg.window ∧ c.send.iss.val < c.send.una.val ∧
    ((sg.flags &&& arrive.FIN) != 0#u8) = false

end Row

end TcpLayerTopDataGeneralGoSameAckFields
