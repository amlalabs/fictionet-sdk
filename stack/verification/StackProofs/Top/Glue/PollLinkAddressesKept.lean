import LinkLayer.Top.Address4
import LinkLayer.Top.AddressesKept
import StackProofs.Top.Glue.PollLinkKeeps

/-! # A poll leaves the list of Link IPv4 addresses as it is -/

open LinkAddress4 LinkLayerTop.AddressesKept

set_option autoImplicit false

namespace StackGlue.Poll

/-- The list, in its order, is a fact the calls of a poll keep. -/
theorem held4_keeps (rows : List Aeneas.Std.U32) : LinkKeeps fun s => held4 s = rows :=
  have kept {a b} (before : held4 a = rows) (same : LinkLayerArp.addressParts b = LinkLayerArp.addressParts a) :
      held4 b = rows :=
    (congrArg (fun parts => parts.1.val.take parts.2.val) same).trans before
  { advance := fun before ran => kept before (advance ran)
    arrive := fun before ran => kept before (arrive ran)
    pull := fun before ran => kept before (pull ran)
    prepare := fun before ran => kept before (prepare ran)
    emit := fun before ran => kept before (emit ran)
    want := fun before ran => kept before (want ran)
    want_retry := fun before ran => kept before (want_retry ran)
    header := fun before ran => kept before (header ran)
    wrap := fun before ran => kept before (wrap ran)
    send_to := fun before ran => kept before (send_to ran)
    wrap_resolved := fun before ran => kept before (wrap_resolved ran) }

#print axioms held4_keeps

end StackGlue.Poll
