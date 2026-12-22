import Ip.Spec.RouterAlert

/-! # `Igmp2RouterAlert` and `MldRouterAlert` on datagrams with and without the option -/

namespace FictionetSpec.Ip

/-- A datagram without options has no Router Alert. -/
theorem igmp2RouterAlert_needs_option (d : Ipv4Datagram) (none_ : d.header.options = []) :
    ¬ Igmp2RouterAlert d := by
  unfold Igmp2RouterAlert
  rw [none_]
  exact List.not_mem_nil

/-- A packet without extension headers has no Router Alert. -/
theorem mldRouterAlert_needs_header (p : Ipv6Packet) (none_ : p.exts = []) : ¬ MldRouterAlert p := by
  rintro ⟨_, inside, _⟩
  rw [none_] at inside
  exact List.not_mem_nil inside

/-- The value of another protocol, RSVP's 1, is not the Router Alert of MLD. -/
theorem mldRouterAlert_other_value (p : Ipv6Packet) (at_ next : Nat)
    (one : p.exts = [⟨at_, .hopByHop [.routerAlert 1#16], next⟩]) : ¬ MldRouterAlert p := by
  rintro ⟨e, inside, options, same, alert⟩
  rw [one] at inside
  obtain rfl := List.mem_singleton.mp inside
  obtain rfl := Ipv6Ext.hopByHop.inj same
  simp at alert

end FictionetSpec.Ip
