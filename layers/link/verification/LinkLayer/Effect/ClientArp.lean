import LinkLayer.Effect.Arrive

/-! # Link takes every ARP packet itself -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}

/-- Link answers `Done` for an ARP packet: it hands none up and refuses none. -/
theorem client_arp_done {s s' : Link M A N O N6 R6 D6 Ow OU} {source : Std.Array U8 6#usize}
    {cast : fictionet_interface_packets.LinkCast} {data : Slice U8}
    {answer : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device}
    (ran : Link.client mem s source ARP cast data = ok (answer, s')) : answer = .Done := by
  unfold Link.client at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · exact (Library.ok_pair_inj ran).1.symm
  · obtain ⟨o, read, ran⟩ := Library.bind_ok_inv ran
    cases o with
    | none =>
      simp only [↓reduceIte] at ran
      obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      exact (Library.ok_pair_inj ran).1.symm
    | some _ => simp [input_of, ARP, IPV4, IPV6] at read

end LinkEffect
