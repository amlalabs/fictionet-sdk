import StackProofs.Top.Glue.IpSameReading
import StackProofs.Effect.Tx.LinkIpChain

/-! # What a wrap leaves of the stack's IP

`Layer::wrap` of IP says in one statement what it keeps of IP's reading (`IpLayerTop.wrap_reads`). These
are its parts for the stack's own IP value: the clock, the IPv6 hop last chosen, and whether an IPv4
address is being acquired. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {ip next : StackDriven.IpState im} {now : U64}
  {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {out out' : Slice U8}

/-- What a wrap keeps of the stack's IP. -/
theorem ip_wrap_reads (run : (ipLayer im).wrap ip now send out = ok (next, out')) :
    Wrapped now send (ipHostView ip.host) (ipHostView next.host) :=
  kept_of (wrap_reads StackDriven.ipMem_laws run)

/-- A wrap leaves IP's clock at or before any bound that held it and holds the call's time. -/
theorem ip_wrap_clock_le {bound : Nat} (run : (ipLayer im).wrap ip now send out = ok (next, out'))
    (stored : ip.host.now.val ≤ bound) (called : now.val ≤ bound) : next.host.now.val ≤ bound := by
  have clock : next.host.now.val = max ip.host.now.val (Machines.callNow now).val := (ip_wrap_reads run).clock
  rw [clock, Machines.callNow_val]
  omega

/-- A wrap leaves whether an IPv4 address is being acquired. -/
theorem ip_wrap_preserves_acquiring4 (run : (ipLayer im).wrap ip now send out = ok (next, out')) :
    next.host.acquiring4 = ip.host.acquiring4 := by
  have same := (ip_wrap_reads run).acquiring4
  simp only [ipHostView, tablesView] at same
  revert same
  cases next.host.acquiring4 <;> cases ip.host.acquiring4 <;> simp

#print axioms ip_wrap_clock_le
#print axioms ip_wrap_preserves_acquiring4

end StackGlue.Poll
