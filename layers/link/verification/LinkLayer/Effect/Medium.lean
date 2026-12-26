import Library
import FictionetLayerLink

/-! # Link's calls write back the medium they read

`want`, `wrap`, `wrap_resolved`, `pull` and `arrive` read the medium and write it back as they go on. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type*}

theorem medium_same {s : Link M A N O N6 R6 D6 Ow OU} {medium : Medium} (is : s.medium = medium) :
    { s with medium } = s := by
  rw [← is]

/-- The read of the medium that begins a call. -/
theorem medium_read {s : Link M A N O N6 R6 D6 Ow OU} {medium : Medium} {bare : Bool}
    (read : (match s.medium with
      | .Ethernet => ok (Medium.Ethernet, false)
      | .Ip => ok (Medium.Ip, true)) = ok (medium, bare)) : { s with medium } = s := by
  cases is : s.medium <;> rw [is] at read <;> exact medium_same (is.trans (Library.ok_pair_inj read).1)

end LinkEffect
