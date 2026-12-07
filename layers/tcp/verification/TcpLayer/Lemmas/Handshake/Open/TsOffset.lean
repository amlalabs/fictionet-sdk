import Endpoints
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Tcp.TsOffset

/-! # TcpLayerTopHandshakeOpen: a connection's Timestamps offset (`ts_offset`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOpen
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

theorem ts_offset_spec (key : Std.Array U8 32#usize) (ends : conn.Ends) :
    ∃ v, ts_offset key ends = ok v ∧
      v.val = (tcpTsOffset key
        (match ends.network with
         | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
         | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv)
        (UInt16.ofNat ends.local_port.val)
        (UInt16.ofNat ends.remote_port.val)) % 4294967296 := by
  simp only [TcpEffect.ts_offset_eq]
  have hu16 : ∀ p : U16, (UScalar.mk (UInt16.ofNat p.val).toBitVec : U16) = p := fun p => by
    apply UScalar.eq_of_val_eq
    have hp : p.val < 65536 := by scalar_tac
    exact Nat.mod_eq_of_lt hp
  cases hnet : ends.network with
  | V4 s d =>
    rw [TcpLayerHost.addresses_of_v4, bind_ok, uncurry_apply_pair]
    obtain ⟨v, hv⟩ := EndpointsProofs.ts_offset_hash_total key
      (.V4 (core.num.U32.to_be_bytes s)) ends.local_port
      (.V4 (core.num.U32.to_be_bytes d)) ends.remote_port
    refine ⟨v, hv, ?_⟩
    unfold tcpTsOffset
    rw [hu16 ends.local_port, hu16 ends.remote_port]
    have hca : tcpCoreAddrOf (.v4 s.bv) = .V4 (core.num.U32.to_be_bytes s) ∧
        tcpCoreAddrOf (.v4 d.bv) = .V4 (core.num.U32.to_be_bytes d) := ⟨rfl, rfl⟩
    dsimp only
    rw [hca.1, hca.2]
    have hex : ∃ v', fictionet_core.endpoints.ts_offset_hash
        key (.V4 (core.num.U32.to_be_bytes s)) ends.local_port
        (.V4 (core.num.U32.to_be_bytes d)) ends.remote_port = ok v' := ⟨v, hv⟩
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = v := ok_inj ((Classical.choose_spec hex).symm.trans hv)
    rw [hch, Nat.mod_eq_of_lt (by scalar_tac)]
  | V6 s d =>
    rw [TcpLayerHost.addresses_of_v6, bind_ok, uncurry_apply_pair]
    obtain ⟨v, hv⟩ := EndpointsProofs.ts_offset_hash_total key
      (.V6 (core.num.U128.to_be_bytes s)) ends.local_port
      (.V6 (core.num.U128.to_be_bytes d)) ends.remote_port
    refine ⟨v, hv, ?_⟩
    unfold tcpTsOffset
    rw [hu16 ends.local_port, hu16 ends.remote_port]
    have hca : tcpCoreAddrOf (.v6 s.bv) = .V6 (core.num.U128.to_be_bytes s) ∧
        tcpCoreAddrOf (.v6 d.bv) = .V6 (core.num.U128.to_be_bytes d) := ⟨rfl, rfl⟩
    dsimp only
    rw [hca.1, hca.2]
    have hex : ∃ v', fictionet_core.endpoints.ts_offset_hash
        key (.V6 (core.num.U128.to_be_bytes s)) ends.local_port
        (.V6 (core.num.U128.to_be_bytes d)) ends.remote_port = ok v' := ⟨v, hv⟩
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = v := ok_inj ((Classical.choose_spec hex).symm.trans hv)
    rw [hch, Nat.mod_eq_of_lt (by scalar_tac)]

end TcpLayerTopHandshakeOpen
