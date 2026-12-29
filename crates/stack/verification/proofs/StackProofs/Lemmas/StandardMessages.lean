import FictionetStack.Groups.STANDARD_MESSAGES

/-! # The ICMP message arena of a 1500-octet link

The one place that writes out how many octets `STANDARD_MESSAGES` is. Every
other file reads `standardMessages`, so a new size changes this file only. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

/-- The octets of the arena. A notation, since the types of the translation
of `net` carry the number itself. -/
notation "standardMessages" => (24320#usize)
