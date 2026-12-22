import TcpLayer.Lemmas.PureAck.Statement

/-! # The frame of `WellFormedRow`

`WellFormedRow.frame_state`: a step that keeps every field `WellFormedRow` reads but the
state gives the three clauses that read the state. `WellFormedRow.frame`: a step that keeps the
state, SND.FIN and the peer's FIN as well gives nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerPureAck

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem WellFormedRow.frame_state {laws : TcpStorageLaws mem} {x y : conn.Conn Bf Rn}
    (h : WellFormedRow laws x) (mask : ColdMaskSound y)
    (iss : y.send.iss = x.send.iss) (una : y.send.una = x.send.una) (max : y.send.max = x.send.max)
    (next : y.recv.next = x.recv.next) (edge : y.recv.edge = x.recv.edge)
    (sendBuffer : y.send_buffer = x.send_buffer) (recvBuffer : y.recv_buffer = x.recv_buffer)
    (sacked : y.sacked = x.sacked) (flight : y.flight = x.flight)
    (shift : y.agreed.send_shift = x.agreed.send_shift) (congestion : y.congestion = x.congestion)
    (cubic : y.cc.cubic = x.cc.cubic) (rttConfig : y.rtt_config = x.rtt_config) (rtt : y.rtt = x.rtt)
    (synAcked : (y.state = .Established ∨ y.state = .FinWait2 ∨ y.state = .CloseWait ∨
      y.state = .LastAck ∨ y.state = .TimeWait) → y.send.iss.val < y.send.una.val)
    (finState : y.state = .Established → y.send.fin = .None)
    (peerFinFresh : (y.state = .SynReceived ∨ y.state = .Established ∨ y.state = .FinWait1 ∨
      y.state = .FinWait2) → y.recv.fin = false) :
    WellFormedRow laws y where
  mask := mask
  sendRing := by rw [sendBuffer]; exact h.sendRing
  flight := h.flight.frame flight iss una max (by rw [sendBuffer])
  sacked := by rw [sacked, una, max]; exact h.sacked
  issMin := by rw [iss]; exact h.issMin
  issUna := by rw [iss, una]; exact h.issUna
  unaMax := by rw [una, max]; exact h.unaMax
  maxLimit := by rw [max]; exact h.maxLimit
  recvLimit := by rw [next]; exact h.recvLimit
  shift := by rw [shift]; exact h.shift
  congestion := by rw [congestion, cubic]; exact h.congestion
  windowCap := by rw [congestion]; exact h.windowCap
  sendRoom := by rw [una, max]; exact h.sendRoom
  rttConfig := by rw [rttConfig]; exact h.rttConfig
  rtt := by rw [rtt]; exact h.rtt
  recvRing := by rw [recvBuffer]; exact h.recvRing
  edgeLimit := by rw [edge]; exact h.edgeLimit
  synAcked := synAcked
  finState := finState
  peerFinFresh := peerFinFresh

theorem WellFormedRow.frame {laws : TcpStorageLaws mem} {x y : conn.Conn Bf Rn}
    (h : WellFormedRow laws x) (mask : ColdMaskSound y) (state : y.state = x.state)
    (iss : y.send.iss = x.send.iss) (una : y.send.una = x.send.una) (max : y.send.max = x.send.max)
    (fin : y.send.fin = x.send.fin)
    (next : y.recv.next = x.recv.next) (edge : y.recv.edge = x.recv.edge)
    (recvFin : y.recv.fin = x.recv.fin)
    (sendBuffer : y.send_buffer = x.send_buffer) (recvBuffer : y.recv_buffer = x.recv_buffer)
    (sacked : y.sacked = x.sacked) (flight : y.flight = x.flight)
    (shift : y.agreed.send_shift = x.agreed.send_shift) (congestion : y.congestion = x.congestion)
    (cubic : y.cc.cubic = x.cc.cubic) (rttConfig : y.rtt_config = x.rtt_config) (rtt : y.rtt = x.rtt) :
    WellFormedRow laws y :=
  h.frame_state mask iss una max next edge sendBuffer recvBuffer sacked flight shift congestion cubic
    rttConfig rtt (fun s => by rw [iss, una]; rw [state] at s; exact h.synAcked s)
    (fun s => by rw [fin]; rw [state] at s; exact h.finState s)
    (fun s => by rw [recvFin]; rw [state] at s; exact h.peerFinFresh s)

end TcpLayerPureAck
