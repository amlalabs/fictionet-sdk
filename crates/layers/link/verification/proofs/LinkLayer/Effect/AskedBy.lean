import LinkLayer.Inv.State.Memory
import Library

/-! # Effect of `Link::asked_by`, the only proofs that unfold it -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

/-- An ARP request for an address of this host's is asked of it. -/
theorem asked_by_request {s : lm.State} {p : Slice U8} {d : fictionet_proto_link.arp.Decoded}
    {target : U32} (decode : fictionet_proto_link.arp.decode p = ok (.Ok d))
    (request : core.num.U16.from_be_bytes d.header.operation = 1#u16)
    (length : d.header.protocol_len = 4#u8)
    (read : be32 p d.target_protocol.start = ok target)
    (ours : Link.ours lm.mem s target = ok true) : Link.asked_by lm.mem s p = ok true := by
  have operation : fictionet_pz.byteorder.U16.get d.header.operation = ok 1#u16 := congrArg ok request
  unfold Link.asked_by
  simp [decode, operation, length, read, ours]

/-- `asked_by` returns when its parts do. -/
theorem asked_by_returns {s : lm.State} {p : Slice U8}
    (decode : ∃ read, fictionet_proto_link.arp.decode p = ok read)
    (target : ∀ d, fictionet_proto_link.arp.decode p = ok (.Ok d) → d.header.protocol_len = 4#u8 →
      ∃ target, be32 p d.target_protocol.start = ok target)
    (ours : ∀ target, ∃ own, Link.ours lm.mem s target = ok own) :
    ∃ asked, Link.asked_by lm.mem s p = ok asked := by
  obtain ⟨read, decode⟩ := decode
  have operation (d : fictionet_proto_link.arp.Decoded) : fictionet_pz.byteorder.U16.get d.header.operation =
      ok (core.num.U16.from_be_bytes d.header.operation) := rfl
  unfold Link.asked_by
  rw [decode, bind_ok]
  cases read with
  | Err _ => exact ⟨_, rfl⟩
  | Ok d =>
    dsimp only
    rw [operation, bind_ok]
    split
    · split
      · obtain ⟨target, read⟩ := target d decode ‹_›
        rw [read, bind_ok]
        exact ours target
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

end LinkEffect
