import NetProofs.Top.Network.Addresses
import NetProofs.Top.Network.Lists
import NetProofs.Top.Network.Neighbour
import NetProofs.Top.Network.Polls
import NetProofs.Top.Network.Reads
import NetProofs.Top.Network.Settings

/-! # The calls on the whole network are the stack's calls -/

namespace NetAccept

/-- **The calls of `Net` that poll the network, ask when the next poll is due, or set or read its interface** are the
stack's calls. -/
theorem network_calls_are_the_stacks : NetworkCallsAreTheStacks :=
  ⟨polls_meet, lists_meet, settings_meet, interface_reads_meet, addresses_meet_their_use, neighbour_meets_its_use⟩

#print axioms network_calls_are_the_stacks

end NetAccept
