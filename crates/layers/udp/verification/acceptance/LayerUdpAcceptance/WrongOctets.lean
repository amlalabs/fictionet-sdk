import LayerUdpAcceptance.Net
import UdpLayer.Top.Tied

/-! # A table of sockets that `wrong_octets_refuted` refuses

The one socket has queues of 1,500 octets, and the run says 9,000. So the premises of the theorem hold together. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerAcceptance

private def payload : Slice U8 := Slice.from (List.replicate 1500 0#u8) (by rw [List.length_replicate]; scalar_tac)
private def queue : Queue (Slice Meta) (Slice U8) :=
  UdpBuild.queue (Slice.from (List.replicate 8 Meta.EMPTY) (by rw [List.length_replicate]; scalar_tac)) payload
private def socket : Sock := UdpBuild.socket 0#u16 queue queue

example : ¬ UdpLayerTop.Tied memOne (some socket) { host := { ports := [] }, sockets := [{ octets := 9000, port := none }] } :=
  UdpLayerTop.wrong_octets_refuted (i := 0#usize) (socket := socket) (list := payload) rfl rfl
    (by rw [payload, Slice.length, Slice.from_val, List.length_replicate]) rfl

end UdpLayerAcceptance
