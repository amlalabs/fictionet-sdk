import TcpLayer.Lemmas.PureAck.Statement

/-! # The frame of `WellFormedRow`

`WellFormedRow.frame_recv`: a step that keeps every field `WellFormedRow` reads but the state and RCV.NXT gives the
four clauses that read the state, and RCV.NXT below `seq.LIMIT`. `WellFormedRow.frame`: a step that keeps those as
well gives nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerPureAck

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem WellFormedRow.frame_recv {laws : TcpStorageLaws mem} {x y : conn.Conn Bf Rn}
    (h : WellFormedRow laws x) (mask : ColdMaskSound y)
    (iss : y.send.iss = x.send.iss) (una : y.send.una = x.send.una) (next : y.send.next = x.send.next)
    (max : y.send.max = x.send.max) (fin : y.send.fin = x.send.fin)
    (recvLimit : y.recv.next.val < seq.LIMIT.val) (edge : y.recv.edge = x.recv.edge)
    (sendBuffer : y.send_buffer = x.send_buffer) (recvBuffer : y.recv_buffer = x.recv_buffer)
    (sacked : y.sacked = x.sacked) (flight : y.flight = x.flight)
    (shift : y.agreed.send_shift = x.agreed.send_shift) (congestion : y.congestion = x.congestion)
    (cubic : y.cc.cubic = x.cc.cubic) (rttConfig : y.rtt_config = x.rtt_config) (rtt : y.rtt = x.rtt)
    (synAcked : (y.state = .Established ∨ y.state = .FinWait2 ∨ y.state = .CloseWait ∨
      y.state = .LastAck ∨ y.state = .TimeWait) → y.send.iss.val < y.send.una.val)
    (finState : y.state = .Established → y.send.fin = .None)
    (peerFinFresh : (y.state = .SynReceived ∨ y.state = .Established ∨ y.state = .FinWait1 ∨
      y.state = .FinWait2) → y.recv.fin = false)
    (ourFinAcked : (y.state = .FinWait2 ∨ y.state = .TimeWait) →
      ∃ at_, y.send.fin = .Sent at_ ∧ at_.val < y.send.una.val) :
    WellFormedRow laws y where
  mask := mask
  sendRing := by rw [sendBuffer]; exact h.sendRing
  flight := h.flight.frame flight iss una max (by rw [sendBuffer])
  sacked := by rw [sacked, una, max]; exact h.sacked
  issMin := by rw [iss]; exact h.issMin
  issUna := by rw [iss, una]; exact h.issUna
  unaMax := by rw [una, max]; exact h.unaMax
  maxLimit := by rw [max]; exact h.maxLimit
  recvLimit := recvLimit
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
  unaNext := by rw [una, next]; exact h.unaNext
  finSent := by unfold textStart; rw [fin, una, iss, sendBuffer]; exact h.finSent
  ourFinAcked := ourFinAcked

theorem WellFormedRow.frame {laws : TcpStorageLaws mem} {x y : conn.Conn Bf Rn}
    (h : WellFormedRow laws x) (mask : ColdMaskSound y) (state : y.state = x.state)
    (iss : y.send.iss = x.send.iss) (una : y.send.una = x.send.una) (next : y.send.next = x.send.next)
    (max : y.send.max = x.send.max) (fin : y.send.fin = x.send.fin)
    (recvNext : y.recv.next = x.recv.next) (edge : y.recv.edge = x.recv.edge)
    (recvFin : y.recv.fin = x.recv.fin)
    (sendBuffer : y.send_buffer = x.send_buffer) (recvBuffer : y.recv_buffer = x.recv_buffer)
    (sacked : y.sacked = x.sacked) (flight : y.flight = x.flight)
    (shift : y.agreed.send_shift = x.agreed.send_shift) (congestion : y.congestion = x.congestion)
    (cubic : y.cc.cubic = x.cc.cubic) (rttConfig : y.rtt_config = x.rtt_config) (rtt : y.rtt = x.rtt) :
    WellFormedRow laws y :=
  h.frame_recv mask iss una next max fin (by rw [recvNext]; exact h.recvLimit) edge sendBuffer recvBuffer sacked
    flight shift congestion cubic rttConfig rtt
    (fun s => by rw [iss, una]; rw [state] at s; exact h.synAcked s)
    (fun s => by rw [fin]; rw [state] at s; exact h.finState s)
    (fun s => by rw [recvFin]; rw [state] at s; exact h.peerFinFresh s)
    (fun s => by rw [fin, una]; rw [state] at s; exact h.ourFinAcked s)

end TcpLayerPureAck
