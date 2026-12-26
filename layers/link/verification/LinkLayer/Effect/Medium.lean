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

variable {s : Link M A N O N6 R6 D6 Ow OU} {medium : Medium} {ethernet bare found : Bool}

/-- The medium a call reads is the link's. -/
theorem medium_is (read : (match s.medium with
      | .Ethernet => ok (Medium.Ethernet, ethernet)
      | .Ip => ok (Medium.Ip, bare)) = ok (medium, found)) : s.medium = medium := by
  cases is : s.medium <;> rw [is] at read <;> exact (Library.ok_pair_inj read).1

theorem medium_read (read : (match s.medium with
      | .Ethernet => ok (Medium.Ethernet, ethernet)
      | .Ip => ok (Medium.Ip, bare)) = ok (medium, found)) : { s with medium } = s :=
  medium_same (medium_is read)

end LinkEffect
