import LayerUdpAcceptance.Net
import UdpLayer.Top.Tied

/-! # A table of sockets that `wrong_octets_refuted` and `wrong_places_refuted` refuse

The one socket has queues of 8 places and 1,500 octets. One run says 9,000 octets, the other one place. So the premises
of each theorem hold together. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerAcceptance

private def payload : Slice U8 := Slice.from (List.replicate 1500 0#u8) (by rw [List.length_replicate]; scalar_tac)
private def places : Slice Meta := Slice.from (List.replicate 8 Meta.EMPTY) (by rw [List.length_replicate]; scalar_tac)
private def queue : Queue (Slice Meta) (Slice U8) := UdpBuild.queue places payload
private def socket : Sock := UdpBuild.socket 0#u16 queue queue

example : ¬ UdpLayerTop.Tied memOne (some socket) { host := { ports := [] }, sockets := [{ datagrams := 8, octets := 9000, port := none }] } :=
  UdpLayerTop.wrong_octets_refuted (i := 0#usize) (socket := socket) (list := payload) rfl rfl
    (by rw [payload, Slice.length, Slice.from_val, List.length_replicate]) rfl

example : ¬ UdpLayerTop.Tied memOne (some socket) { host := { ports := [] }, sockets := [{ datagrams := 1, octets := 1500, port := none }] } :=
  UdpLayerTop.wrong_places_refuted (i := 0#usize) (socket := socket) (places := places) rfl rfl
    (by rw [places, Slice.length, Slice.from_val, List.length_replicate]) rfl

end UdpLayerAcceptance
