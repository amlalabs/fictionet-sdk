import TcpLayerTopDataGeneralGoSameAckReact
import TcpLayerTopHandshakeTickTrace

/-! # TcpLayerTopDataGeneralGoSameAckFields: the handle_ece block, guard and cut, and SameAckFirst -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields
open TcpLayerArrive (ok_inj bind_ok_inv)

/-! ## The processed row's ECN state on the same-ACK slice -/

section Row

open TcpLayerTopDataGeneralGo

open TcpLayerTopDataGeneralGoHost

open TcpLayerSackInv (RunsInv)

open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- ECN is on and the segment carries ECN-Echo: the ACK check calls `handle_ece`. -/
def eceBlock (c : conn.Conn B E) (sg : arrive.Seg) : Bool :=
  ecnOn c && ((sg.flags &&& arrive.ECE) != 0#u8)

/-- `handle_ece`'s guard: our SYN is unacknowledged, so nothing we sent was ECN-Capable
(RFC 3168 section 6.1.1), or the window of the last reduction is not yet acknowledged, or
nothing new was sent since (section 6.1.2). -/
def eceGuard (c : conn.Conn B E) : Prop :=
  c.send.una = c.send.iss ∨ c.send.una.val < c.ecn.reduced_until.val ∨
    (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val

/-- `handle_ece` reduces: ECN-Echo on, the guard fails. -/
def eceCut (c : conn.Conn B E) (sg : arrive.Seg) : Prop := eceBlock c sg = true ∧ ¬ eceGuard c

instance (c : conn.Conn B E) (sg : arrive.Seg) : Decidable (eceCut c sg) := by
  unfold eceCut eceGuard; infer_instance

/-- Past our SYN (ISS < SND.UNA) `handle_ece`'s guard is the reduced-window guard alone. -/
theorem eceGuard_iff_window {c : conn.Conn B E} (hiu : c.send.iss.val < c.send.una.val) :
    eceGuard c ↔ (c.send.una.val < c.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) := by
  unfold eceGuard
  constructor
  · rintro (e | g)
    · rw [e] at hiu; exact absurd hiu (Nat.lt_irrefl _)
    · exact g
  · exact Or.inr

/-- The arrival starts fast retransmit (`hthird` of the third-duplicate host step). -/
def SameAckFirst (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
    DuplicateFirstGuard c sg.window ∧ c.send.iss.val < c.send.una.val

end Row

end TcpLayerTopDataGeneralGoSameAckFields
