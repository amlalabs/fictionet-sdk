import FictionetLayerUdp
import ReceiveBufferProofs

/-! # Effect of `Udp::first_copy`

`first_copy` answers what `first` answers: the entry of the first datagram
queued on a socket, copied out. The only proof that unfolds `Udp.first_copy`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

namespace UdpLayerSim

/-- `first_copy` answers what `first` answers. -/
theorem first_copy_ok {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (s : Udp X M P R AD) (at_ : Usize) (o : Option Meta) :
    Udp.first_copy mem s at_ = ok o ↔ Udp.first mem s at_ = ok o := by
  constructor
  · intro h
    unfold Udp.first_copy at h
    obtain ⟨x, hx, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    rcases x with _ | v <;> simp at h <;> subst h <;> exact hx
  · intro h
    unfold Udp.first_copy
    rw [h, bind_ok]
    rcases o with _ | v <;> rfl

end UdpLayerSim
