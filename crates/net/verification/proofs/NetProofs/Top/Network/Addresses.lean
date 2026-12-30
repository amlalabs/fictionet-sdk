import NetProofs.Top.Network.Addresses.Fit
import NetProofs.Top.Network.Addresses.HeldSix
import NetProofs.Top.Network.Addresses.Tested

/-! # The addresses of the host are those the program gave last -/

set_option autoImplicit false

namespace NetAccept

/-- **`set_ip_addrs` of a network** meets the use a program makes of it. -/
theorem addresses_meet_their_use : AddressesMeetTheirUse nativeNetwork where
  fits _ _ _ _ := addresses_fit
  taken _ _ _ := addresses_taken
  shown _ _ _ _ := addresses_shown
  held _ _ _ _ reached ran cidr given usable := by
    by_cases four : IsIpv4 cidr.address
    · exact held_four reached.reached.standing ran given four
    · exact held_six reached.reached.standing ran (usable.resolve_left four).1 given four
  leftOut _ _ _ _ reached ran off _ _ := addresses_left_out reached.reached.standing ran off
  tested _ _ _ _ _ reached ran off tests asked _ _ := addresses_tested reached.reached.standing ran off tests asked
  told _ _ _ _ reached := addresses_told reached.standing

#print axioms addresses_meet_their_use

end NetAccept
