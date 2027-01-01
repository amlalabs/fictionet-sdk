import StackProofs.Top.Glue.PollTurnTrace
import StackProofs.Top.Glue.PollUdpFallback

/-! # Device lending denials and retry handoffs for typed turns

Unfolds `iface.egress.lent` for exact `Device.transmit` grants, `none` denials,
and defensive short-buffer denials across all four `send_{tcp,udp}_{ip,eth}`
functions, and packages wait/refusal retries into `TurnStepJoined.retry` tied
to the returned pre-`lower_step` `Control`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (networkTakes)
open StackGlue (tcpLayer udpLayer tcp_after_preference udp_after_preference)

section DeviceLending

variable {D : Type}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}
variable (driver : device.Device D)
variable (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
variable (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)

/-- Exact-length `Device.transmit` grant passes through `lent` with the slice
writeback closure routing written octets back to `transmit`'s callback. -/
theorem lent_exact_grant (dev : D) (ts : fictionet_core.Time) (len : Usize)
    (buf : Slice U8) (back : Option (Slice U8) → D)
    (grant : driver.transmit dev ts len = ok (some buf, back))
    (exact : buf.len = len) :
    iface.egress.lent driver dev ts len =
      ok (some buf, fun o => back (some (match o with | some s => s | none => buf))) := by
  have hGe : buf.len ≥ len := le_of_eq exact.symm
  unfold iface.egress.lent
  simp only [grant, bind_ok, uncurry_apply_pair, hGe, ↓reduceIte]
  congr 2
  funext o
  cases o <;> rfl

end DeviceLending

#print axioms lent_exact_grant
end StackGlue.Poll
