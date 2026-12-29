import StackProofs.Acceptance.OnMemory
import StackProofs.Lemmas.HeadlineJoinCore
import StackProofs.Top.Glue.PollEntryPrefixArrive
import StackProofs.Top.Glue.PollEntryMedium
import StackProofs.Top.Glue.PollCachedGuardsCore

/-! What a poll reads of the interface as it starts (`PollIfaceInvariants`), and that a TCP deadline of 0 is a true one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls StackHeadlineJoin StackIpTold StackIpLessons

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {TM TE B G C O : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

local notation "ipMem" => StackEffect.Tx.ipMem R MB

/-- Interface/network concrete invariants required at poll entry of the headline. -/
structure PollIfaceInvariants (s : ifaceOn! lm R MB) : Prop where
  lastNowLeMax : s.stack.last_now ≤ facade.MAX_INSTANT_MS
  clockMicros : fictionet_core.clock.micros_to_ms s.now.micros = ok s.stack.last_now
  linkDue : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val

/-- An expired `due_at = 0` satisfies `TcpDueCacheOk` at every timestamp. -/
theorem tcpDueCacheOk_of_due_at_zero
    {ts : sockets.tcp.TcpSockets TM TE B G C O}
    (hZero : ts.due_at = 0#u64) (tick : U64) :
    TcpDueCacheOk tcp ts tick := by
  left
  rw [hZero]
  exact Nat.zero_le _

#print axioms tcpDueCacheOk_of_due_at_zero
end StackGlue.Poll
