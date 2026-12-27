import StackProofs.Acceptance.Program
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressReadNative
import UdpLayer.Top.OptionsHeld

/-! # The first datagram in the receive queue of a UDP socket

`UdpHeadIs` reads it as `recv` does: the octets after the IP options and where they came from, and beside them the options.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpQueue

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- `d` is the first datagram in the receive queue of `h`'s socket, and `options` are the IP options stored with it. -/
def UdpHeadIs (table : p.UdpTable) (h : sockets.UdpHandle) (d : List U8 × sockets.udp.UdpTo) (options : List U8) : Prop :=
  ∃ slot row back m rest met pay, UdpHeadFound p.udp table h slot row back m rest met pay ∧
    d = (udpReadOctets pay.val m, udpReadPeer m) ∧ options = UdpLayerTop.optionsHeld pay.val m

/-- What was shown is of the first datagram in the receive queue of `h`'s socket. -/
def UdpShownIs (table : p.UdpTable) (h : sockets.UdpHandle) (shown : NextDatagram) : Prop :=
  ∃ d options, UdpHeadIs table h d options ∧ shown.Of d.1 options d.2

/-- A queue has one first datagram. -/
theorem UdpHeadIs.unique {table : p.UdpTable} {h : sockets.UdpHandle} {d d' : List U8 × sockets.udp.UdpTo}
    {options options' : List U8} (one : UdpHeadIs table h d options) (other : UdpHeadIs table h d' options') :
    d = d' ∧ options = options' := by
  obtain ⟨_, _, _, _, _, _, _, found, rfl, rfl⟩ := one
  obtain ⟨_, _, _, _, _, _, _, found', rfl, rfl⟩ := other
  cases Library.ok_inj (found.rowOf.symm.trans found'.rowOf)
  cases Library.ok_inj (found.read.symm.trans found'.read)
  obtain ⟨same, -, rfl⟩ := view_det found.view found'.view
  cases same
  exact ⟨rfl, rfl⟩

#print axioms UdpHeadIs.unique

end StackAccept
