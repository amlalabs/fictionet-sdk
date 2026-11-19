import TcpEngineRefines.Contracts

namespace TcpSpec

open TcpEngineRefines (Fresh synTaken)

set_option autoImplicit false

theorem finishHandshake_fresh (t : Tcb) (c : Choice) (h : Fresh t) :
    Fresh (finishHandshake t c) := by
  unfold finishHandshake
  split <;> exact h

theorem ackStart_fresh (t : Tcb) (c : Choice) (ack : Int) (h : Fresh t) :
    Fresh (ackStart t c ack) := by
  unfold ackStart finishHandshake
  dsimp only
  repeat' (first | exact h | split)

theorem updateRecent_fresh (t : Tcb) (p : Segment) (h : Fresh t) :
    Fresh (updateRecent t p) := by
  unfold updateRecent
  split
  · split
    · exact h
    · split <;> exact h
  · exact h

theorem negotiate_fresh (t : Tcb) (c : Choice) (p : Segment) (h : Fresh t) :
    Fresh (negotiate t c p) := h

theorem synTaken_fresh (t : Tcb) (c : Choice) (p : Segment) (h : Fresh t) :
    Fresh (synTaken t c p) := h

theorem segmentRoute_fresh (t : Tcb) (a : Arrival) (h : Fresh t) :
    Fresh (if !t.routeFromUser && (a.returnRoute.isSome || t.state == .listen) then
      { t with sourceRoute := a.returnRoute } else t) := by
  split <;> exact h

theorem updatePath_fresh (t : Tcb) (mtu : Nat) (h : Fresh t) :
    Fresh (updatePath t mtu) := h

theorem segmentKeepAlive_fresh (t : Tcb) (now : Tick) (h : Fresh t) :
    Fresh { t with lastReceived := now, keepProbes := 0, keepAt := none } := h

theorem accept_fresh (t : Tcb) (h : Fresh t) :
    Fresh { t with state := .listen, passive := true, pendingUntil := none } := h

theorem Ready.fresh {c : Choice} {t : Tcb} (h : Ready c t) : Fresh t := h.stale

end TcpSpec
