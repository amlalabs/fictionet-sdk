import IpLayer.Top.PutOff
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands

/-! # OPEN: what IP put off waits by the records

NOT PROVED. `messages_at_rest` reads the lemma; nothing else is in this file.

`put_off_waits6`: Link asks for the IPv6 hop, or may not ask for it yet. `PutOffWaits` says nothing of such a hop yet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : U64}

theorem put_off_waits6 (stood : Stood o s n state m g r) (rest : AtRest state t.val) (ethernet : s.medium = .Ethernet)
    {hop : Std.Array U8 16#usize} (put : PutOff state.ifaceState.stack.ip t (IpLayerWire.addrOf (.V6 hop))) :
    LinkWaits s r (IpLayerWire.addrOf (.V6 hop)) ∨ NoRequestYet s r t.val (IpLayerWire.addrOf (.V6 hop)) := sorry

end StackAccept.FinalOpen
