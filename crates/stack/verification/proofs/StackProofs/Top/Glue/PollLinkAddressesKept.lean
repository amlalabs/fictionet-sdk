import LinkLayer.Top.Address4
import LinkLayer.Top.AddressesKept
import StackProofs.Top.Glue.PollLinkKeeps

/-! # A poll leaves the list of Link IPv4 addresses as it is -/

open LinkAddress4 LinkLayerTop.AddressesKept

set_option autoImplicit false

namespace StackGlue.Poll

/-- The list, in its order, is a fact the calls of a poll keep. -/
theorem held4_keeps {lm : _root_.Link.Calls.LinkMemory} (rows : List Aeneas.Std.U32) :
    LinkKeeps (lm := lm) fun _ s => held4 s = rows where
  advance before ran := (held4_eq (advance ran)).trans before
  arrive before ran := (held4_eq (arrive ran)).trans before
  pull before ran := (held4_eq (pull ran)).trans before
  prepare before ran := (held4_eq (prepare ran)).trans before
  emit before ran := (held4_eq (emit ran)).trans before
  want before ran := (held4_eq (want ran)).trans before
  want_retry before ran := (held4_eq (want_retry ran)).trans before
  header before ran := (held4_eq (header ran)).trans before
  wrap before ran := (held4_eq (wrap ran)).trans before
  send_to before ran := (held4_eq (send_to ran)).trans before
  wrap_resolved before ran := (held4_eq (wrap_resolved ran)).trans before

#print axioms held4_keeps

end StackGlue.Poll
