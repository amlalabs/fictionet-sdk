import TcpEngineRefines.Trunk.Wrap
import TcpEngineRefines.Finalize
import TcpEngineRefines.Events.Below
import TcpEngineRefines.Events.IllegalOptions
import TcpEngineRefines.Receive.Segment
import TcpEngineRefines.Receive.Synchronized
import TcpEngineRefines.Receive.Data
import TcpEngineRefines.Send.ReceiveAck
import TcpEngineRefines.Send.Retransmit
import TcpEngineRefines.Send.Dispatch
import TcpEngineRefines.Send.RenderAll
import TcpEngineRefines.Events.Syn
import TcpEngineRefines.Timers.PollCore

/-! # The inputs from IP: cores and public step theorems

Each input's core (`Events/Below.lean`, `Events/IllegalOptions.lean`,
`Receive/Segment.lean`) meets `BelowCore`. `below_event_of_core`
(Trunk/Wrap.lean) then gives the input's public step theorem
`BelowEventAt`, and `below_event` is all five.

- `icmp_contract`: an ICMP error (RFC 9293 section 3.9.2.2, RFC 1122
  section 4.2.3.9).
- `path_mtu_contract`: a path MTU (RFC 1191, RFC 8201).
- `illegal_options_contract`: a segment dropped for an illegal option
  length (RFC 9293 section 3.1, MUST-7).
- `segment_contract`: an arriving segment (RFC 9293 sections 3.10.7.1 to
  3.10.7.4).
- `probe_path_contract`: a path MTU probe (RFC 4821, RFC 8201).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## `.icmp` -/

/-- The core of an ICMP error meets the contract. -/
theorem icmp_contract (W : World B S) (e : types.IcmpError) :
    BelowCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.Icmp e) :=
  below_core_of W (.Icmp e) (.icmp (icmp e)) (fun _ => rfl) rfl (fun _ _ => trivial) trivial
    (fun _ _ => rfl) (fun _ a _ mid ready => icmp_core W a.choice mid ready.positions.rcvHigh e)

/-! ## `.pathMtu` -/

/-- The core of a path MTU meets the contract. -/
theorem path_mtu_contract (W : World B S) (mtu : U32) :
    BelowCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.PathMtu mtu) :=
  below_core_of W (.PathMtu mtu) (.pathMtu mtu.val) (fun _ => rfl) rfl (fun _ _ => trivial)
    trivial (fun _ _ => rfl) (fun _ a _ mid _ => path_mtu_core W a.choice mid mtu)

/-! ## `.illegalOptions` -/

/-- The core of an illegal option length meets the contract: the step's
choice is the frame's. -/
theorem illegal_options_contract (W : World B S) :
    BelowCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .IllegalOptions :=
  below_core_of W .IllegalOptions .illegalOptions (fun _ => rfl) rfl (fun _ _ => trivial)
    trivial (fun _ _ => rfl)
    (fun _ a _ mid _ => illegal_options_core W a.choice mid.frame.choice mid)

/-! ## The public step theorems

Each is its core's contract through `below_event_of_core`, with the
finalizer's contract from `finalize_of`; the end of a batch is
`finish_batch_of` over the same. -/

/-- RFC 9293 section 3.9.2.2 and RFC 1122 section 4.2.3.9: the translated
ICMP error is the machine's step for it. -/
theorem icmp_event (W : World B S) (e : types.IcmpError) :
    BelowEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.Icmp e) :=
  below_event_of_core W _ (finalize_of W) (icmp_contract W e)

/-- RFC 1191 and RFC 8201: the translated path MTU is the machine's step
for it. -/
theorem path_mtu_event (W : World B S) (mtu : U32) :
    BelowEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.PathMtu mtu) :=
  below_event_of_core W _ (finalize_of W) (path_mtu_contract W mtu)

/-- RFC 9293 section 3.1 (MUST-7): the translated drop of a segment with an
illegal option length is the machine's step for it. -/
theorem illegal_options_event (W : World B S) :
    BelowEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .IllegalOptions :=
  below_event_of_core W _ (finalize_of W) (illegal_options_contract W)

/-- RFC 9293 section 3.10.7.4 and RFC 1122 section 4.2.3.2: the translated
end of a reception batch is the machine's step for it. -/
theorem finish_batch_event (W : World B S) :
    FinishBatchEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  finish_batch_of W (finalize_of W)

/-! ## `.segment` and `.probePath`

`below_core_all` proves both cores against `BelowCore` over the segment
and probe contracts; the counting words near their limit, which they read,
come from the machine's between-parts invariant (`TcpSpec.Mid.words`). -/

/-- The segment contract, over every callee's contract: the SYN's scale
log, `receive_segment` (SYN-SENT, the synchronized states and LISTEN) and
the held acknowledgments. -/
theorem segment_contract_of (W : World B S) :
    SegmentContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  segment_of W (syn_scale_of W)
    (receive_segment_of W
      (receive_syn_sent_of W (take_syn_of W) (retransmit_head_of W) (finish_handshake_of W)
        (receive_data_of W))
      (receive_synchronized_of W (receive_reset_of W (return_to_listen_of W))
        (return_to_listen_of W)
        (receive_accepted_of W (complete_ack_of W
          (receive_ack_of W (retransmit_head_of W) (dispatch_of W (render_of W))))))
      (listen_syn_of W))
    (hold_acks_of W)

/-- The core of an arriving segment meets the contract. -/
theorem segment_contract (W : World B S) (arr : types.Arrival B) :
    BelowCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.Segment arr) :=
  below_core_all W (segment_contract_of W) (probe_path_of W (dispatch_of W (render_of W)))
    (.Segment arr)

/-- The core of a path MTU probe meets the contract. -/
theorem probe_path_contract (W : World B S) (mtu : U32) :
    BelowCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.ProbePath mtu) :=
  below_core_all W (segment_contract_of W) (probe_path_of W (dispatch_of W (render_of W)))
    (.ProbePath mtu)

/-- RFC 9293 sections 3.10.7.1 to 3.10.7.4: the translated arrival of a
segment is the machine's step for it. -/
theorem segment_event (W : World B S) (arr : types.Arrival B) :
    BelowEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.Segment arr) :=
  below_event_of_core W _ (finalize_of W) (segment_contract W arr)

/-- RFC 1191, RFC 4821 and RFC 8201: the translated probe of a larger path
MTU is the machine's step for it. -/
theorem probe_path_event (W : World B S) (mtu : U32) :
    BelowEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.ProbePath mtu) :=
  below_event_of_core W _ (finalize_of W) (probe_path_contract W mtu)

/-- Every input from IP has its public step theorem. -/
theorem below_event (W : World B S) :
    BelowEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  refine (belowEvent_iff W).mpr fun x => ?_
  cases x with
  | Segment arr => exact segment_event W arr
  | Icmp e => exact icmp_event W e
  | PathMtu mtu => exact path_mtu_event W mtu
  | ProbePath mtu => exact probe_path_event W mtu
  | IllegalOptions => exact illegal_options_event W

#print axioms finish_batch_event
#print axioms segment_contract_of
#print axioms segment_contract
#print axioms probe_path_contract
#print axioms segment_event
#print axioms probe_path_event
#print axioms below_event
#print axioms icmp_event
#print axioms path_mtu_event
#print axioms illegal_options_event
#print axioms icmp_contract
#print axioms path_mtu_contract
#print axioms illegal_options_contract

end TcpEngineRefines
