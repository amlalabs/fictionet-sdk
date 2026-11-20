import Http1TcpAgreement.Stacked
import Stack

/-!
# The translated connection refines the spec with the promise

`streamShell_refines`: a translated machine that refines `TcpSpec.shell`
under a relation refines `streamShell` under the same relation. The steps,
outlets, room and wake are the same; `StepRefines` takes the spec's
invariant as a hypothesis, and `streamShell`'s only says more. So the TCP
lane's `Refines` for the translated `TcpConnection` gives the refinement of the spec
whose `GuaranteesUp` holds the byte-stream promise, with no new proof over
the translation.
-/

namespace Http1Tcp

open TcpSpec Machines

set_option pp.structureInstances false

theorem streamShell_refines {src : IssSource} {start : Shell} {S : Type}
    {m : Layer S Below Effect Command IpOutput} {R : S → Shell → Prop}
    (h : Refines m (shell src engineReserve start) R) :
    Refines m (streamShell src start) R where
  below := fun source O Rs sr now s a i b r inv rs =>
    h.below source O Rs sr now s a i b r inv.1 rs
  above := fun source O Rs sr now s a i b r inv rs =>
    h.above source O Rs sr now s a i b r inv.1 rs
  up := h.up
  down := h.down
  roomBelow := h.roomBelow
  roomAbove := h.roomAbove
  holdsUp := h.holdsUp
  holdsDown := h.holdsDown
  wake := h.wake

#print axioms streamShell_refines

end Http1Tcp
