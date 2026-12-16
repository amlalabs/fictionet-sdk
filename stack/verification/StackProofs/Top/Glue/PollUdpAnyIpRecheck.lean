import StackProofs.Top.Glue.PollUdpRetainedReachability

/-! # A queued send after the host lost an address

`retainedUdpStable_of_sync_sockets_slow` joins the native synchronization with
the retained sends for any valid new addresses, `any_ip` on or off in them.
This file says what that means for one queued send from a named address: it
stays sendable exactly when the new copy still has its address, and it is
lost otherwise. Turning `any_ip` off loses the sends from addresses that only
`any_ip` allowed. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {cOld cNew : Cfg} {pay : List U8} {m m' : Meta} {ps : Udp.Host.PendingSend}

/-- After the native recheck at `cNew`, a queued send from a named address is
marked held when the host still has the address, and lost when it does not. -/
theorem RetainedSendEntry.held_or_lost (ent : RetainedSendEntry cOld cNew pay m m' ps)
    (named : (toAddress m'.local).zero = false) :
    (toAddress m'.local ∈ hostAddressesOf cNew ∧
        (ent.status.IsOrdinaryHeldCurrent ∨ ent.status.IsOrdinaryHeldImplicitDrift)) ∨
      (toAddress m'.local ∉ hostAddressesOf cNew ∧ ent.status.IsOrdinaryLost) := by
  rcases ent.status with
    ⟨o, _, boot, _⟩ | ⟨o, _, revoked, _⟩ | ⟨o, entry, nonzero, _, held, _, source, _⟩ |
    ⟨o, entry, nonzero, _, none_, _, held, drift, _, _, _⟩ | ⟨o, entry, nonzero, _, gone, check, _, _⟩
  · rw [boot.zero] at named; cases named
  · rw [revoked.boot.zero] at named; cases named
  · exact .inl ⟨held, .inl ⟨o, entry, nonzero, held, source⟩⟩
  · exact .inl ⟨held, .inr ⟨o, entry, nonzero, none_, held, drift⟩⟩
  · exact .inr ⟨gone, o, ⟨entry, check.2⟩, nonzero, gone⟩

/-- With `any_ip` off in the new copy, a queued send from a named address that
copy does not list is lost: UDP took it only because `any_ip` was on, or the
address was taken away. -/
theorem RetainedSendEntry.lost_of_unlisted (ent : RetainedSendEntry cOld cNew pay m m' ps)
    (named : (toAddress m'.local).zero = false) (off : cNew.addrs.any_ip = false)
    (unlisted : toAddress m'.local ∉ listedAddressesOf cNew) : ent.status.IsOrdinaryLost := by
  rcases ent.held_or_lost named with ⟨held, _⟩ | ⟨_, lost⟩
  · rw [hostAddressesOf_any_ip_off off] at held
    exact absurd held unlisted
  · exact lost

/-- A queued send from a listed address stays held, whatever happens to `any_ip`. -/
theorem RetainedSendEntry.held_of_listed (ent : RetainedSendEntry cOld cNew pay m m' ps)
    (named : (toAddress m'.local).zero = false) (listed : toAddress m'.local ∈ listedAddressesOf cNew) :
    ent.status.IsOrdinaryHeldCurrent ∨ ent.status.IsOrdinaryHeldImplicitDrift := by
  rcases ent.held_or_lost named with ⟨_, held⟩ | ⟨gone, _⟩
  · exact held
  · exact absurd (listed_mem_hostAddressesOf listed) gone

#print axioms RetainedSendEntry.held_or_lost
#print axioms RetainedSendEntry.lost_of_unlisted
#print axioms RetainedSendEntry.held_of_listed

end StackGlue.Poll
