import IpLayer.Inv.Owes

/-! # The octets of the ring of ICMP messages

`Roomy mem q data refused`: how much the ring `q` keeps free for the Time Exceeded messages and how much it may have at most, where
a reassembly slot holds `data` octets, how much its memory has from the start, and the requests that its memory
refused so far, if it keeps a record of them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

structure Roomy (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (data : Nat)
    (refused : List Machines.Storage.Refusal) : Prop where
  kept : q.kept.val = (q.count.val - q.most.val) * errorLong (data + 40)
  limit : q.limit.val = q.most.val * (data + 40) + q.kept.val
  /-- A memory that grows has room at first for each Time Exceeded and four IPv4 errors. Another one has all it can have. -/
  size : mem.MESSAGE_BYTES_GROW = ok true ∧ q.kept.val + 4 * 576 ≤ size mem q.bytes ∨ q.limit.val ≤ size mem q.bytes
  refused : Ip.Calls.Recorded mem → Ip.Calls.refused mem q.bytes = refused

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {data : Nat}
  {refused no : List Machines.Storage.Refusal}

/-- The room of a queue with other messages. -/
theorem Roomy.after (roomy : Roomy mem q data refused) (same : SameQueue mem no q q') : Roomy mem q' data (refused ++ no) where
  kept := by rw [same.kept_eq, same.count_eq, same.most_eq]; exact roomy.kept
  limit := by rw [same.limit_eq, same.kept_eq, same.most_eq]; exact roomy.limit
  size := by
    rw [same.limit_eq, same.kept_eq]
    exact roomy.size.imp (.imp_right (·.trans same.later.size)) (·.trans same.later.size)
  refused recorded := by rw [same.later.refused recorded, roomy.refused recorded]

/-- No request, no change. -/
theorem Roomy.same (roomy : Roomy mem q data refused) (same : SameQueue mem [] q q') : Roomy mem q' data refused :=
  List.append_nil refused ▸ roomy.after same

/-- The longest reply fills a slot behind the longest header. -/
theorem Roomy.longest (roomy : Roomy mem q data refused) (place : 0 < q.most.val) : longest q = data + 40 := by
  rw [IpLayerQueue.longest, roomy.limit, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ place]

end IpLayerQueue
