import TcpEngineRefines.Trunk.Wrap
import TcpEngineRefines.Finalize
import TcpEngineRefines.Events.Below
import TcpEngineRefines.Events.IllegalOptions

/-! # Three inputs from IP: cores and public step theorems (unit T3)

Each input's core (`Events/Below.lean`, `Events/IllegalOptions.lean`)
meets `BelowCore`. `below_event_of_core` (Trunk/Wrap.lean) then gives the
input's public step theorem `BelowEventAt`.

- `icmp_contract`: an ICMP error (RFC 9293 section 3.9.2.2, RFC 1122
  section 4.2.3.9).
- `path_mtu_contract`: a path MTU (RFC 1191, RFC 8201).
- `illegal_options_contract`: a segment dropped for an illegal option
  length (RFC 9293 section 3.1, MUST-7).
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

#print axioms finish_batch_event
#print axioms icmp_event
#print axioms path_mtu_event
#print axioms illegal_options_event
#print axioms icmp_contract
#print axioms path_mtu_contract
#print axioms illegal_options_contract

end TcpEngineRefines
