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
  lastNowLeMax : s.stack.last_now.val ≤ U64.max / 1000
  clockMicros : fictionet_core.Time.as_millis s.now = ok s.stack.last_now
  linkDue : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val

end StackGlue.Poll
