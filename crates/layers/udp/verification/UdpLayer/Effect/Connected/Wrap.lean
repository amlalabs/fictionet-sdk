import FictionetLayerUdp.Groups.connected_ConnectedUdp_Insts_Fictionet_coreLayerLayerIpSendU32TupleIpSendU32TupleSendRefusal_wrap
import Library
import UdpLayer.Effect.Header

/-! # `ConnectedUdp`'s `wrap`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_interface_datagrams
open connected.ConnectedUdp.Insts.Fictionet_coreLayerLayerIpSendU32TupleIpSendU32TupleSendRefusal (wrap)

set_option autoImplicit false

namespace UdpEffect

variable {binding : connected.ConnectedUdp} {now : U64} {request : IpSend U32 Unit}
  {out : Slice U8}

theorem wrap_short (short : out.length < 8) :
    wrap binding now request out = ok (binding, out) := by
  have header := UdpLayerSend.header_val
  unfold wrap
  exact ite_eq_right (by scalar_tac)

/-- `write_header` writes the first eight octets, for the payload behind them. -/
theorem wrap_long (long : 8 ≤ out.length) :
    ∃ header payload : Slice U8, header.length = 8 ∧ header.val ++ payload.val = out.val ∧
      ∀ wrote written, written.length = 8 →
        connected.ConnectedUdp.write_header binding request header payload = ok (wrote, written) →
        ∃ wrapped, wrap binding now request out = ok (binding, wrapped) ∧
          wrapped.val = written.val ++ payload.val := by
  have eight := UdpLayerSend.header_val
  obtain ⟨⟨⟨header, payload⟩, join⟩, split, cut⟩ :=
    Library.ok_of_spec (core.slice.Slice.split_at_mut.spec out HEADER (by omega))
  simp only [WP.uncurry'_pair] at cut
  obtain ⟨header_length, payload_length, front, back, joined⟩ := cut
  refine ⟨header, payload, by omega, by rw [front, back, List.take_append_drop],
    fun wrote written size writes => ⟨join (written, payload), ?_,
      (joined written payload (by omega) payload_length).1⟩⟩
  unfold wrap
  simp only [split, writes, bind_ok, uncurry_apply_pair]
  exact ite_eq_left (by scalar_tac)

end UdpEffect
