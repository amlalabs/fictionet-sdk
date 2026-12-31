import LinkLayer.Top.LooksUp6
import LinkLayer.Top.LookupsKept

/-! # A next hop that Link has no link address for

`LacksHop link hop`: so it is where Link answers `Later` for a frame to `hop` (`LacksHop.of_later`), and while no link
address is learned (`LacksHop.kept`). A frame that Link takes at once goes to another hop (`LacksHop.not_now`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open fictionet_core.addresses (Address)
open LinkEffect LinkLayerNdCore LinkLayerNdWire LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {hop : Address} {request : fictionet_interface_packets.Frame U32}

/-- Link is on Ethernet and has no link address for `hop`, which is no IPv6 group. -/
def LacksHop (link : lm.State) : Address → Prop
  | .V4 hop => Unresolved4 link (core.num.U32.from_be_bytes hop)
  | .V6 hop => link.medium = .Ethernet ∧ hop.val[0]'(by simp) ≠ 255#u8 ∧ Unresolved6 link (core.num.U128.from_be_bytes hop)

theorem LacksHop.kept (lacks : LacksHop a hop) (kept : LookupsKept a b) : LacksHop b hop := by
  cases hop with
  | V4 => exact kept.learns4 lacks
  | V6 => exact ⟨kept.medium.trans lacks.1, lacks.2.1, kept.learns.unresolved lacks.2.2⟩

/-- **Link answers `Later` for a frame** to a hop that it has no link address for. -/
theorem LacksHop.of_later (eth : EthernetAt a) (table : LinkLayerArp.LinkCoherent a ∧ LinkLayerArp.Distinct a)
    (later : lm.layer.header a request = ok (.Later, b)) : LacksHop a request.next_hop := by
  cases to_ : request.next_hop with
  | V4 hop => exact Unresolved4.of_later table (to_.trans (congrArg Address.V4 (AddressOctets.u32_to_from hop).symm)) later
  | V6 hop => exact ⟨later_ethernet later, later_no_group to_ later, later_unresolved eth to_ later⟩

/-- **A frame that Link takes at once goes to another hop.** -/
theorem LacksHop.not_now (lacks : LacksHop a hop) {header} (now_ : lm.layer.header a request = ok (.Now header, b)) :
    request.next_hop ≠ hop := by
  intro to_
  cases hop with
  | V4 hop => exact Unresolved4.not_now lacks now_ (to_.trans (congrArg Address.V4 (AddressOctets.u32_to_from hop).symm))
  | V6 hop =>
    obtain ⟨ethernet, one, -, looks⟩ := lacks
    cases (header_effect lm.mem a request _).mp (header_answer_of_ok lm.mem a b request _ now_) with
    | bare _ _ bare => cases bare.symm.trans ethernet
    | v4 _ _ hop4 => rw [to_] at hop4; cases hop4
    | v6 enabled _ _ hop6 send =>
      obtain rfl := Address.V6.inj (to_.symm.trans hop6)
      cases send with
      | resolved usable known =>
        obtain ⟨_, -, -, host⟩ := destination_v6_spec a hop (by rw [min_link_mtu_eq] at enabled; scalar_tac)
        obtain ⟨_, run, value⟩ := resolved_spec a.nd (core.num.U128.from_be_bytes hop)
        obtain rfl := Library.ok_inj (((host one).symm.trans known).symm.trans run)
        obtain ⟨row, found, some_⟩ := Option.bind_eq_some_iff.mp value.symm
        have here := List.find?_some found
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at here
        have named := ip6Of_inj here.2
        exact looks ⟨named ▸ here.1, row, List.mem_of_find?_eq_some found, named, fun asked => by simp [asked] at some_⟩

end LinkLayerTop
