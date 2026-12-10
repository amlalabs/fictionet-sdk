import FictionetLayerLink
import Library
import LinkLayer.Record.SameTactic

/-! # `Link::address4`: the parts it changes

`Link::address4` installs or withdraws an IPv4 address: it changes the
address table, its length and the ARP timer, and keeps every other part
of the link. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- `Link::address4` changes the IPv4 addresses, their count and the ARP
timer alone. -/
theorem address4_keeps_parts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 mem s rq = ok s') :
    LinkRecord.Keeps [.addresses, .addressesLen, .arpDue] s s' := by
  unfold Link.address4 at run
  cases rq with
  | Install _ =>
    obtain ⟨b, -, run⟩ := Library.bind_ok_inv run
    cases b with
    | true =>
      cases Library.ok_inj run
      exact LinkRecord.Keeps.refl _ s
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      split at run
      · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        frame_same
      · cases Library.ok_inj run
        frame_same
  | Withdraw _ =>
    unfold Link.withdraw4 at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · cases Library.ok_inj run
      exact LinkRecord.Keeps.refl _ s
    · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      frame_same

end LinkEffect
