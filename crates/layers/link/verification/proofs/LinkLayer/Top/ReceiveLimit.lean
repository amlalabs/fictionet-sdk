import LinkLayer.Effect.Learn
import LinkLayer.Effect.ReceiveLimit.Merge
import LinkLayer.Effect.ReceiveLimitRead
import LinkLayer.Effect.SetReceiveLimit

/-! # Link's receive limit: a new link's, what a read answers, what the setter does, and that a taught pair does not
depend on it, for the stack -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- The limit a program reads is the one the link keeps. -/
theorem receive_limit_eq (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) :
    Link.impl.receive_limit mem s = ok s.receive_limit :=
  LinkEffect.receive_limit_eq mem s

/-- The link that `Link::set_receive_limit` leaves. -/
@[irreducible] def limited (limit : Usize) (s : Link M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU :=
  { s with receive_limit := limit }

/-- The setter always answers. -/
theorem set_receive_limit_eq (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (limit : Usize) : Link.set_receive_limit mem s limit = ok (limited limit s) := by
  rw [LinkEffect.set_receive_limit_eq, limited]

/-- To set the limit that a link has changes nothing. -/
theorem limited_same {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {limit : Usize} {s : Link M A N O N6 R6 D6 Ow OU}
    (reads : Link.impl.receive_limit mem s = ok limit) : limited limit s = s := by
  cases Library.ok_inj ((receive_limit_eq mem s).symm.trans reads); rw [limited]

section Limited

variable (limit : Usize) (s : Link M A N O N6 R6 D6 Ow OU)

/-- The last limit set is the one that holds. -/
theorem limited_limited (first : Usize) : limited limit (limited first s) = limited limit s := by simp only [limited]

theorem limited_receive_limit (mem : memory.Memory M A N O N6 R6 D6 Ow OU) :
    Link.impl.receive_limit mem (limited limit s) = ok limit := by
  rw [receive_limit_eq, limited]

/-- To set the limit a link had before gives that link back. -/
theorem set_receive_limit_back {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {own : Usize}
    (reads : Link.impl.receive_limit mem s = ok own) : Link.set_receive_limit mem (limited limit s) own = ok s := by
  rw [set_receive_limit_eq, limited_limited, limited_same reads]

/-! What others read of the link does not change. -/

@[simp] theorem limited_medium : (limited limit s).medium = s.medium := by rw [limited]
@[simp] theorem limited_address : (limited limit s).address = s.address := by rw [limited]
@[simp] theorem limited_addresses : (limited limit s).addresses = s.addresses := by rw [limited]
@[simp] theorem limited_addresses_len : (limited limit s).addresses_len = s.addresses_len := by rw [limited]
@[simp] theorem limited_nd : (limited limit s).nd = s.nd := by rw [limited]
@[simp] theorem limited_owed_len : (limited limit s).owed_len = s.owed_len := by rw [limited]
@[simp] theorem limited_owed_up_len : (limited limit s).owed_up_len = s.owed_up_len := by rw [limited]
@[simp] theorem limited_due : (limited limit s).due = s.due := by rw [limited]
@[simp] theorem limited_arp_due : (limited limit s).arp_due = s.arp_due := by rw [limited]

/-! Calls that only read the link answer the same. -/

variable (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

theorem ipv6_disabled_any_limit : Link.ipv6_disabled mem (limited limit s) = Link.ipv6_disabled mem s := by
  rw [limited]; rfl

theorem supports_family_any_limit (address : fictionet_core.addresses.Address) :
    Link.supports_family mem (limited limit s) address = Link.supports_family mem s address := by
  rw [limited]; rfl

theorem mtu_for_any_limit (address : fictionet_core.addresses.Address) :
    Link.mtu_for mem (limited limit s) address = Link.mtu_for mem s address := by
  rw [limited]; rfl

theorem has_ipv4_broadcasts_any_limit (addresses : Slice U32) :
    Link.has_ipv4_broadcasts mem (limited limit s) addresses = Link.has_ipv4_broadcasts mem s addresses := by
  rw [limited]; rfl

end Limited

/-- A new link takes a frame of any length. -/
theorem new_receive_limit {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {config : memory.Config}
    {arenas : memory.Arenas M A N O N6 R6 D6 Ow OU} {medium : Medium} {address : Std.Array U8 6#usize}
    {sources : Sources} {deviceMtu : U32} {s : Link M A N O N6 R6 D6 Ow OU}
    (made : Link.new mem config arenas medium address sources deviceMtu = ok (some s)) :
    Link.impl.receive_limit mem s = ok core.num.Usize.MAX := by
  rw [receive_limit_eq, LinkEffect.new_receive_limit made]

/-- What teaching the link a pair answers and leaves does not depend on the receive limit, which stays as it is. -/
theorem learn_any_receive_limit (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (limit : Usize) (address : U32) (mac : Std.Array U8 6#usize) (now : U64) (insert : Insert)
    (heard : Heard) :
    Link.learn mem (limited limit s) address mac now insert heard =
      Link.learn mem s address mac now insert heard >>= fun r => ok (r.1, limited limit r.2) := by
  simp only [limited]
  exact LinkEffect.learn_eq.trans
    ((LinkReceiveLimit.merge_withLimit mem limit s address mac (Machines.callNow now) insert heard).trans (by rw [LinkEffect.learn_eq]; rfl))

#print axioms receive_limit_eq
#print axioms set_receive_limit_eq
#print axioms new_receive_limit
#print axioms learn_any_receive_limit

end LinkLayerTop
