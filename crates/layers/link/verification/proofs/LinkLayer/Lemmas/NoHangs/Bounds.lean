/-! # How much a link can have to do at one time

Each bound is a function of the places the program gave: `neighbours` IPv4 and `neighbours6` IPv6 neighbours, and
`notices` places for notices. The examples are the numbers for 8, 8 and 32 places. -/

set_option autoImplicit false

namespace LinkNoHangs

/-- The most frames a link can offer at one time with no input: 8 owed, 3 ARP requests for each IPv4 neighbour, 3 Router
Solicitations, 3 Neighbor Solicitations for each IPv6 neighbour and one for each of 4 addresses under test. -/
def tightBound (neighbours neighbours6 : Nat) : Nat := 8 + 3 * neighbours + 3 + 3 * neighbours6 + 4

example : tightBound 8 8 = 63 := rfl

/-- The most silent moves in a row of an Ethernet link at one time. -/
def silentTicks (neighbours neighbours6 : Nat) : Nat := tightBound neighbours neighbours6 + 1

example : silentTicks 8 8 = 64 := rfl

/-- The most notices a link can hand up at one time with no input. -/
def pullsBound (neighbours neighbours6 notices : Nat) : Nat := notices + neighbours + 6 * neighbours6 + 11

example : pullsBound 8 8 32 = 99 := rfl

end LinkNoHangs
