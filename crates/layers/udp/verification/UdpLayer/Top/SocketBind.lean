import UdpLayer.Effect.SocketBind

/-! # Which socket is bound does not matter to the answer

`Socket::bind` judges the request alone, and it leaves the datagrams queued on the socket. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {M P : Type} (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- A request one socket answered, any other answers alike, and keeps what it has queued. -/
theorem socket_bind_any {other bound : Socket M P} (s : Socket M P)
    {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {outcome : fictionet_interface_datagrams_with_ports.BindOutcome}
    (run : Socket.bind refM mutM refP mutP other req = ok (outcome, bound)) :
    ∃ s', Socket.bind refM mutM refP mutP s req = ok (outcome, s') ∧ s'.tx = s.tx ∧ s'.wait_v6 = s.wait_v6 := by
  by_cases zero : req.port = 0#u16
  · obtain ⟨_, s', here⟩ := socket_bind_ok refM mutM refP mutP s req
    obtain ⟨rfl, rfl⟩ := socket_bind_zero zero here
    obtain ⟨rfl, -⟩ := socket_bind_zero zero run
    exact ⟨_, here, rfl, rfl⟩
  · rw [socket_bind_bound _ _ _ _ _ _ zero] at run
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨_, socket_bind_bound _ _ _ _ _ _ zero, rfl, rfl⟩

/-- What the socket has received stays. -/
theorem socket_bind_rx {s bound : Socket M P} {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {outcome : fictionet_interface_datagrams_with_ports.BindOutcome}
    (run : Socket.bind refM mutM refP mutP s req = ok (outcome, bound)) : bound.rx = s.rx := by
  by_cases zero : req.port = 0#u16
  · rw [(socket_bind_zero zero run).2]
  · rw [← (Prod.mk.inj (Library.ok_inj ((socket_bind_bound _ _ _ _ _ _ zero).symm.trans run))).2]

end UdpLayerTop
