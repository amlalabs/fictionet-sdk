import IpLayer.Top.PutOff
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands

/-! # OPEN: what IP put off waits by the records

NOT PROVED. `messages_at_rest` reads each lemma; nothing else is in this file.

* `put_off_named` and `put_off_bare`: no public call leaves IP waiting for no hop, nor waiting at all on a link without Ethernet.
  Both are kept facts of PUTOFF's line (`PutOffStands`), to come as a field of `Stood`; `set_ip_addrs` is open there (#1449, #1477).
* `put_off_waits4`: it is false while the text has no arm for a hop that may not be asked for yet (#1351, #1483). The rest of it
  comes from the same kept facts.
* `put_off_waits6`: it is false of the code until #901 and #1518 are mended, since Link then waits and asks nothing. -/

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
    LinkWaits s r (IpLayerWire.addrOf (.V4 hop)) := sorry

theorem put_off_waits6 (stood : Stood o s n state m g r) (rest : AtRest state t.val) (ethernet : s.medium = .Ethernet)
    {hop : Std.Array U8 16#usize} (put : PutOff state.ifaceState.stack.ip t (IpLayerWire.addrOf (.V6 hop))) :
    LinkWaits s r (IpLayerWire.addrOf (.V6 hop)) := sorry

end StackAccept.FinalOpen
