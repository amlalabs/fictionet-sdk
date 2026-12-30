import StackProofs.Lemmas.HeadlineJoinCore
import StackProofs.Top.Glue.PollEntryPrefixArrive
import StackProofs.Top.Glue.PollEntryMedium
import StackProofs.Top.Glue.PollCachedGuardsCore

/-! What a poll reads of the interface as it starts (`PollIfaceInvariants`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Calls StackHeadlineJoin StackIpTold StackIpLessons

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

local notation "ipMem" => StackEffect.Tx.ipMem im

/-- Interface/network concrete invariants required at poll entry of the headline. -/
structure PollIfaceInvariants (s : ifaceOn! lm im) : Prop where
  lastNowLeMax : s.stack.last_now ≤ facade.MAX_INSTANT_MS
  clockMicros : fictionet_core.clock.micros_to_ms s.now.micros = ok s.stack.last_now
  linkDue : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val

end StackGlue.Poll
