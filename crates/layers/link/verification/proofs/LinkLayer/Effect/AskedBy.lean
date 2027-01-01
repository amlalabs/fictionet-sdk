import LinkLayer.Inv.State.Memory
import Library

/-! # Effect of `Link::asked_by`, the only proofs that unfold it -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What is asked of this host is an ARP request for an address of its own. -/
theorem asked_by_iff {s : lm.State} {p : Slice U8} : Link.asked_by lm.mem s p = ok true ↔
    ∃ d target, fictionet_proto_link.arp.decode p = ok (.Ok d) ∧ core.num.U16.from_be_bytes d.header.operation = 1#u16 ∧
      d.header.protocol_len = 4#u8 ∧ be32 p d.target_protocol.start = ok target ∧ Link.ours lm.mem s target = ok true := by
  have operation (d : fictionet_proto_link.arp.Decoded) : fictionet_pz.byteorder.U16.get d.header.operation =
      ok (core.num.U16.from_be_bytes d.header.operation) := rfl
  unfold Link.asked_by
  constructor
  · intro asked
    obtain ⟨read, decode, asked⟩ := Library.bind_ok_inv asked
    cases read with
    | Err _ => cases Library.ok_inj asked
    | Ok d =>
      dsimp only at asked
      rw [operation, bind_ok] at asked
      split at asked
      · split at asked
        · obtain ⟨target, read, ours⟩ := Library.bind_ok_inv asked
          exact ⟨d, target, decode, ‹_›, ‹_›, read, ours⟩
        · cases Library.ok_inj asked
      · cases Library.ok_inj asked
  · rintro ⟨d, target, decode, request, length, read, ours⟩
    simp [decode, operation, request, length, read, ours]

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
