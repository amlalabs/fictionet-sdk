import UdpLayer.Effect.QueueClear

/-! # Effect of `Socket::close`

`close` unbinds a socket: no port, address or remote, its sources
unchecked, no bootstrap permission, and its receive queue emptied. The only
proof that unfolds `Socket.close`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

namespace UdpQueue

variable {M P : Type}

/-- The socket `s` closed. -/
def closed (s : Socket M P) : Socket M P :=
  { s with port := 0#u16, address := none, checked4 := .Unchecked, checked6 := .Unchecked,
           remote := none, bootstrap := .Off, rx := cleared s.rx }

section
variable (s : Socket M P)
@[simp] theorem closed_port : (closed s).port = 0#u16 := rfl
@[simp] theorem closed_deferred : (closed s).deferred = s.deferred := rfl
@[simp] theorem closed_address : (closed s).address = none := rfl
@[simp] theorem closed_checked4 : (closed s).checked4 = .Unchecked := rfl
@[simp] theorem closed_checked6 : (closed s).checked6 = .Unchecked := rfl
@[simp] theorem closed_remote : (closed s).remote = none := rfl
@[simp] theorem closed_bootstrap : (closed s).bootstrap = .Off := rfl
@[simp] theorem closed_rx : (closed s).rx = cleared s.rx := rfl
@[simp] theorem closed_tx : (closed s).tx = s.tx := rfl
end

/-- `close` answers `closed`. -/
theorem close_eq (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (s : Socket M P) :
    Socket.close refM mutM refP mutP s = ok (closed s) := by
  unfold Socket.close
  rw [clear_eq, bind_ok]
  rfl

end UdpQueue
