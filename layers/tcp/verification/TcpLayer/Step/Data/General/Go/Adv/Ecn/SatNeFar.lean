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
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.EnterSackRecoveryHold
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvEcn

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut tailEcnCe tailEcnCe_cwr
  ece_bit after_ack_established)
open TcpLayerTopCloseArriveAckSpec (handle_ece_hold)
open TcpLayerTopDataGeneralGoAdvEcnRow
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

section Walk

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem sack_recovery_tk {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) : TailKeep x d := by
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cg, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        split at h
        · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem sat_ne_far {a b : U64} (h : a.val + b.val < seq.FAR.val) :
    core.num.U64.saturating_add a b ≠ seq.FAR := by
  intro he
  have := congrArg UScalar.val he
  rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far] at this
  omega

end Walk
end TcpLayerTopDataGeneralGoAdvEcn
