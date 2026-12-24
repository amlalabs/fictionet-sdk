import StackProofs.Top.Accept.MadeAsAsked

/-! # The medium of a fresh network

The link of a network the public constructors made is on the medium the settings say: `MadeAsAsked.device`
names the medium by the device and the address given, and `link_of` picked the stack's medium by the same
two. Nothing is assumed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The stack's link is on the medium of the settings the network was made as asked with. -/
theorem medium_made (initial : p.State) (o : Offsets) (start : PublicNetStart p initial) (s : Settings)
    (m : PublicModel p) (asked : MadeAsAsked o start s) (made : p.InitialModel start m) :
    initial.ifaceState.stack.link.medium = s.medium := by
  obtain ⟨caps, _, capable, medium, _⟩ := asked.device
  obtain ⟨⟨caps', _, capable', medium', _⟩, _⟩ := startSettings_device start made 0 0
  obtain rfl := Library.ok_inj (capable.symm.trans capable')
  rw [← made.medium, medium]
  exact medium'

#print axioms medium_made

end StackAccept
