import StackProofs.Top.Accept.LinkOctets
import StackProofs.Top.Accept.StillAsked6

/-! # What IP put off for an IPv6 hop waits by the records

In a stack at rest Link asks for the IPv6 hop that IP waits for, or may not ask for it yet (`put_off_waits6`). Link
still asks for the hop (`PutOffWaits`), and the record of Link says why (`still_asked6`), once Link has an address to
ask from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop IpLayerWire LinkLayerTop
open FictionetSpec.Ip.Host (multicast6)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : U64}

theorem put_off_waits6 (stood : Stood o s n state m g r) (rest : LowerAtRest state t.val) (small : t.val < U64.max)
    {hop : Std.Array U8 16#usize} (put : PutOff state.ifaceState.stack.ip t (addrOf (.V6 hop)))
    (source : multicast6 (addrOf (.V6 hop)) = false → ¬ NoneAssigned6 state.ifaceState.stack.link) :
    LinkWaits s r (addrOf (.V6 hop)) ∨ NoRequestYet s r t.val (addrOf (.V6 hop)) := by
  have held := stood.link.putOff
  have ethernet := stood.with_.reached.lower.medium.trans (held.ethernet put)
  have now : PutOff state.ifaceState.stack.ip state.ifaceState.stack.last_now (addrOf (.V6 hop)) :=
    have ⟨to_, retry, saved, is, later⟩ := put
    ⟨to_, retry, saved, is, fun at_ same => rest.clock.trans_lt (later at_ same)⟩
  have asks : StillAsks6 state.ifaceState.stack.link (core.num.U128.from_be_bytes hop)
      state.ifaceState.stack.last_now :=
    (held.waits6 not_false hop _ (rest.clock.trans_lt small) now).elim .inr fun owed => .inl owed.1
  rw [show addrOf (.V6 hop) = _ from (u128_from_be_bytes_wire hop).symm.trans (sixteen_octets _)]
  exact (still_asked6 stood rest small ethernet asks).resolve_left (source (held.single put))

end StackAccept
