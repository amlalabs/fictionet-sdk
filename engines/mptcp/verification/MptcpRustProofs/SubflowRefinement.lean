-- MptcpEngineSpec is still a legacy Lean file and cannot be imported from a module.
import MptcpEngineSpec
import MptcpRustProofs.Subflow
import TcpEngineSpec.Agreement

open Aeneas Aeneas.Std Result
open fictionet_engine_mptcp fictionet_proto_tcp MptcpEngine.Interface

namespace MptcpRustProofs.Subflow

def word (v : U32) : UInt32 := ⟨v.bv⟩

/-- TCP's machine and spec frames can use different epochs. Each direction
has one lift shared by its initial and current positions. -/
structure FrameMatches (frame : subflow.Frame) (sub : Subflow TcpSpec.Tcb) : Prop where
  receiveFrame : ∃ cycles : Int,
    (frame.irs.val : Int) = sub.irs + cycles * 4294967296 ∧
    (frame.receive_next.val : Int) = sub.tcb.rcvNext + cycles * 4294967296
  sendFrame : ∃ cycles : Int,
    (frame.iss.val : Int) = sub.tcb.iss + cycles * 4294967296 ∧
    (frame.send_next.val : Int) = sub.tcb.sndNext + cycles * 4294967296
  scale : frame.send_scale.val = sub.tcb.sendScale

/-- The relevant TCP header fields were read from the same arrival. -/
structure HeaderMatches (header : tcp.Header) (seg : TcpSpec.Segment) : Prop where
  syn : synSet header = seg.syn
  seq : word header.sequence = seg.seq
  ack : word header.acknowledgment = seg.header.ack
  window : header.window.val = seg.window
  urgent : urgentOffset header = seg.urgent

private theorem relative_words_eq (origin base : U64) (isn reference cycles : Int) (wire : U32)
    (hi : (origin.val : Int) = isn + cycles * 4294967296)
    (hb : (base.val : Int) = reference + cycles * 4294967296) :
    relativeWords origin.val base.val wire.val = relative isn reference (word wire) := by
  unfold relativeWords relative
  rw [TcpSpec.liftSeq_eq, hi, hb]
  change Int.toNat _ = (reference +
    (if ((wire.val : Int) - reference) % 4294967296 < 2147483648
      then ((wire.val : Int) - reference) % 4294967296
      else ((wire.val : Int) - reference) % 4294967296 - 4294967296) - isn).toNat
  have hDelta : ((wire.val : Int) - (reference + cycles * 4294967296)) % 4294967296 =
      ((wire.val : Int) - reference) % 4294967296 := by omega
  rw [hDelta]
  split <;> omega

/-- The translated header projection computes the four scalar fields of
`segmentOf`, including a SYN in its peer sequence frame and an urgent
pointer on a segment whose sequence number wrapped. -/
theorem project_spec (frame : subflow.Frame) (header : tcp.Header)
    (sub : Subflow TcpSpec.Tcb) (seg : TcpSpec.Segment) (options : List MptcpEngine.MptcpOption)
    (hf : FrameMatches frame sub) (hh : HeaderMatches header seg) :
    let projected := segmentOf sub seg options
    subflow.project frame header ⦃ out =>
      out.seq.val = projected.seq ∧ out.sub_ack.val = projected.subAck ∧
      out.window.val = projected.window ∧ out.urgent.map (·.val) = projected.urgent ⦄ := by
  obtain ⟨rx, hIrs, hRcv⟩ := hf.receiveFrame
  obtain ⟨tx, hIss, hSnd⟩ := hf.sendFrame
  let base := if synSet header then frame.irs else frame.receive_next
  let reference := if seg.syn then sub.irs else sub.tcb.rcvNext
  have hBase : (base.val : Int) = reference + rx * 4294967296 := by
    dsimp [base, reference]
    rw [hh.syn]
    split <;> assumption
  step with project_words as ⟨out, hSeq, hAck, hWindow, hUrgent⟩
  have receive : relativeWords frame.irs.val base.val header.sequence.val =
      relative sub.irs reference seg.seq := by
    rw [relative_words_eq frame.irs base sub.irs reference rx header.sequence hIrs hBase, hh.seq]
  have send : relativeWords frame.iss.val frame.send_next.val header.acknowledgment.val =
      relative sub.tcb.iss sub.tcb.sndNext seg.header.ack := by
    rw [relative_words_eq frame.iss frame.send_next sub.tcb.iss sub.tcb.sndNext tx header.acknowledgment hIss hSnd,
      hh.ack]
  change out.seq.val = relativeWords frame.irs.val base.val header.sequence.val at hSeq
  rw [receive] at hSeq
  rw [send] at hAck
  rw [hh.window, hh.syn, hf.scale] at hWindow
  refine ⟨hSeq, hAck, hWindow, ?_⟩
  change out.urgent.map (·.val) = seg.urgent.map (relative sub.irs reference seg.seq + ·)
  rw [← hh.urgent, hUrgent, ← receive]

/-- The post-event machine counters represent TCP's spec counters, using
the same origin shift in each direction. -/
structure CountersMatch (irs : U64) (counters : subflow.Counters)
    (sub : Subflow TcpSpec.Tcb) (after : TcpSpec.Tcb) : Prop where
  receiveFrame : ∃ shift : Int,
    (irs.val : Int) = sub.irs + shift ∧
    (counters.receive_next.val : Int) = after.rcvNext + shift
  sendFrame : ∃ shift : Int,
    (counters.iss.val : Int) = after.iss + shift ∧
    (counters.send_una.val : Int) = after.sndUna + shift
  window : counters.send_window.val = after.sndWindow

/-- The entire translated progress report agrees with `progressOf`. -/
theorem progress_spec (irs : U64) (counters : subflow.Counters)
    (sub : Subflow TcpSpec.Tcb) (after : TcpSpec.Tcb) (h : CountersMatch irs counters sub after) :
    subflow.progress irs counters ⦃ out =>
      (⟨out.acknowledged.val, out.receive_next.val, out.send_window.val⟩ : MptcpEngine.TcpProgress) =
        progressOf sub after ⦄ := by
  obtain ⟨rx, hIrs, hRcv⟩ := h.receiveFrame
  obtain ⟨tx, hIss, hUna⟩ := h.sendFrame
  step with progress_words as ⟨out, hAck, hNext, hWin⟩
  simp only [progressOf, hAck, hNext, hWin, h.window]
  congr 1 <;> omega

#print axioms project_spec
#print axioms progress_spec

end MptcpRustProofs.Subflow
