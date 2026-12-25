import IpLayer.Top.PutOff
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands

/-! # OPEN: what IP put off waits by the records

NOT PROVED. `messages_at_rest` reads each lemma; nothing else is in this file.

* `put_off_named` and `put_off_bare`: no public call leaves IP waiting for no hop, nor waiting at all on a link without
  Ethernet. It is open for a call that sets the IPv4 addresses.
* `put_off_waits4`: Link asks for the hop, or may not ask for it yet: false while the text has no arm for a hop whose link
  address Link dropped.
* `put_off_waits6`: false of the code while Link lets a message wait for an IPv6 hop and asks nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : U64}

theorem put_off_named (stood : Stood o s n state m g r) : ¬ PutOffUnnamed state.ifaceState.stack.ip := sorry

theorem put_off_bare (stood : Stood o s n state m g r) (bare : s.medium = .Ip) :
    ∀ hop, ¬ PutOff state.ifaceState.stack.ip t hop := sorry

theorem put_off_waits4 (stood : Stood o s n state m g r) (rest : AtRest state t.val) (ethernet : s.medium = .Ethernet)
    {hop : Std.Array U8 4#usize} (put : PutOff state.ifaceState.stack.ip t (IpLayerWire.addrOf (.V4 hop))) :
    LinkWaits s r (IpLayerWire.addrOf (.V4 hop)) ∨ NoRequestYet s r t.val (IpLayerWire.addrOf (.V4 hop)) := sorry

theorem put_off_waits6 (stood : Stood o s n state m g r) (rest : AtRest state t.val) (ethernet : s.medium = .Ethernet)
    {hop : Std.Array U8 16#usize} (put : PutOff state.ifaceState.stack.ip t (IpLayerWire.addrOf (.V6 hop))) :
    LinkWaits s r (IpLayerWire.addrOf (.V6 hop)) ∨ NoRequestYet s r t.val (IpLayerWire.addrOf (.V6 hop)) := sorry

end StackAccept.FinalOpen
