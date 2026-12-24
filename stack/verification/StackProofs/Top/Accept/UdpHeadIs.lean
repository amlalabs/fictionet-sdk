import StackProofs.Top.Glue.PollNetTraceProfile
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressReadNative

/-! # The first datagram in the receive queue of a UDP socket

`UdpHeadIs` reads it as `recv` does: the octets after the IP options, and where they came from.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpQueue

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- `d` is the first datagram in the receive queue of `h`'s socket. -/
def UdpHeadIs (table : p.UdpTable) (h : sockets.UdpHandle) (d : List U8 × sockets.udp.UdpTo) : Prop :=
  ∃ slot row back m rest met pay, UdpHeadFound p.udp table h slot row back m rest met pay ∧
    d = (udpReadOctets pay.val m, udpReadPeer m)

/-- A queue has one first datagram. -/
theorem UdpHeadIs.unique {table : p.UdpTable} {h : sockets.UdpHandle} {d d' : List U8 × sockets.udp.UdpTo}
    (one : UdpHeadIs table h d) (other : UdpHeadIs table h d') : d = d' := by
  obtain ⟨_, _, _, _, _, _, _, found, rfl⟩ := one
  obtain ⟨_, _, _, _, _, _, _, found', rfl⟩ := other
  cases Library.ok_inj (found.rowOf.symm.trans found'.rowOf)
  cases Library.ok_inj (found.read.symm.trans found'.read)
  obtain ⟨same, -, rfl⟩ := view_det found.view found'.view
  cases same
  rfl

#print axioms UdpHeadIs.unique

end StackAccept
