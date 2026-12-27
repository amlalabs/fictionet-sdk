import LinkLayer.Effect.StationAllowed

/-! # The link's hardware address

What a user of the link reads about its hardware address: the check a
station address passes (`station_allowed_spec`), the setter
`Link::set_hardware_addr` (`set_hardware_addr_spec`, one arm per case of
the native match on the medium and the argument) and the reader
`Link::hardware_addr` (`hardware_addr_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkHardware

/-- An Ethernet station address passes exactly when it is neither a group
address nor all zeros; on the bare IP medium every address passes. -/
theorem station_allowed_spec (m : Medium) (a : Std.Array U8 6#usize) :
    station_allowed m a = ok (!LinkEffect.isInvalidEthAddress m a) :=
  LinkEffect.station_allowed_spec m a

/-- `Link::set_hardware_addr`, by the native match on the medium and the
argument: on Ethernet a valid station address is taken (`true`), and every
other Ethernet argument is refused (`false`, the link unchanged); on the bare
IP medium `none` is accepted (`true`) and any address refused (`false`), the
link unchanged in both. -/
theorem set_hardware_addr_spec
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (l : Link M A N O N6 R6 D6 Ow OU) (a : Option (Std.Array U8 6#usize)) :
    Link.set_hardware_addr mem l a =
      ok (match l.medium, a with
        | .Ethernet, some x =>
          if LinkEffect.isInvalidEthAddress .Ethernet x = true then (false, l)
          else (true, { l with address := x })
        | .Ethernet, none => (false, l)
        | .Ip, none => (true, l)
        | .Ip, some _ => (false, l)) := by
  unfold Link.set_hardware_addr
  rcases hm : l.medium with _ | _ <;> rcases a with _ | x <;>
    simp only [station_allowed_spec, Std.bind_ok]
  cases LinkEffect.isInvalidEthAddress .Ethernet x <;> rfl

/-- Arm (Ethernet, a valid station address): taken. -/
theorem set_hardware_addr_ethernet_valid
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (l : Link M A N O N6 R6 D6 Ow OU) (x : Std.Array U8 6#usize)
    (hm : l.medium = .Ethernet) (hx : LinkEffect.isInvalidEthAddress .Ethernet x = false) :
    Link.set_hardware_addr mem l (some x) = ok (true, { l with address := x }) := by
  simp only [set_hardware_addr_spec, hm, hx, Bool.false_eq_true, ↓reduceIte]

/-- Arm (Ethernet, a group or all-zero address): refused, the link unchanged. -/
theorem set_hardware_addr_ethernet_invalid
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (l : Link M A N O N6 R6 D6 Ow OU) (x : Std.Array U8 6#usize)
    (hm : l.medium = .Ethernet) (hx : LinkEffect.isInvalidEthAddress .Ethernet x = true) :
    Link.set_hardware_addr mem l (some x) = ok (false, l) := by
  simp only [set_hardware_addr_spec, hm, hx, ↓reduceIte]

/-- Arm (Ethernet, none): refused, the link unchanged. -/
theorem set_hardware_addr_ethernet_none
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (l : Link M A N O N6 R6 D6 Ow OU) (hm : l.medium = .Ethernet) :
    Link.set_hardware_addr mem l none = ok (false, l) := by
  rw [set_hardware_addr_spec, hm]

/-- Arm (IP, none): accepted, the link unchanged. -/
theorem set_hardware_addr_ip_none
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (l : Link M A N O N6 R6 D6 Ow OU) (hm : l.medium = .Ip) :
    Link.set_hardware_addr mem l none = ok (true, l) := by
  rw [set_hardware_addr_spec, hm]

/-- Arm (IP, an address): refused, the link unchanged. -/
theorem set_hardware_addr_ip_some
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (l : Link M A N O N6 R6 D6 Ow OU) (x : Std.Array U8 6#usize) (hm : l.medium = .Ip) :
    Link.set_hardware_addr mem l (some x) = ok (false, l) := by
  rw [set_hardware_addr_spec, hm]

/-- `Link::hardware_addr`: the link's address on Ethernet, none on the bare IP medium. -/
theorem hardware_addr_spec
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (l : Link M A N O N6 R6 D6 Ow OU) :
    Link.hardware_addr mem l =
      ok (match l.medium with | .Ethernet => some l.address | .Ip => none) := by
  unfold Link.hardware_addr
  cases l.medium <;> rfl

end LinkHardware
