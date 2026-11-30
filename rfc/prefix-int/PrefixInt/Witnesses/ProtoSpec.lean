import PrefixInt.Facts.Core

section

set_option autoImplicit false
namespace PrefixInt.Properties
open PrefixInt
/-! ## Satisfiable, and not by doing nothing -/

/-- The decoder does real work: it decodes the Appendix C.1.2 example, 1337
with a 5-bit prefix, and reports its three octets even when more follow. -/
example : decode N5 ⟨2000, 3⟩ [0x1f, 0x9a, 0x0a, 0xff] = .value 1337 3 := by decide

end PrefixInt.Properties

end
