import StackProofs.Top.Glue.PollReturnsNeighbour

/-! # No public call changes how many places Link's tables have

The network has them from the memory it was made with. -/

open LinkLayerTop (reading reading_new set_receive_limit_eq set_receive_limit_reads)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State}

private theorem places_keep {lm : _root_.Link.Calls.LinkMemory} (places : LinkLayerTop.TablePlaces) :
    LinkKeepsAll (lm := lm) fun link => (reading link).places = places :=
  reading_keeps_all (P := (·.places = places)) id id id

/-- A new network has the places of its memory. -/
theorem PublicNetStart.link_places {state : p.State} (start : PublicNetStart p state) :
    (reading state.ifaceState.stack.link).places =
      ⟨start.linkArenas.neighbours.val.length, start.linkArenas.neighbours6.val.length⟩ :=
  (StackStep.set_receive_limit start.stackLimited).keeps_link (places_keep _)
    (iface_new_keeps_link (places_keep _) (fun made => congrArg (·.places) (reading_new made)) start.ifaceNew)

/-- No public call changes them. -/
theorem PublicCall.link_places (call : PublicCall p before after) :
    (reading after.ifaceState.stack.link).places = (reading before.ifaceState.stack.link).places :=
  call.keeps_link (places_keep _) rfl

/-- They do not depend on the receive limit. -/
theorem unlimited_places {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory} (s : stackOn! lm im) :
    (reading (unlimitedStack s).link).places = (reading s.link).places :=
  congrArg (·.places) (set_receive_limit_reads (set_receive_limit_eq lm.mem s.link _))

#print axioms PublicNetStart.link_places
#print axioms PublicCall.link_places

end StackGlue.Poll
