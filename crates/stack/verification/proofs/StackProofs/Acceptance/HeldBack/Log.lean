import StackProofs.Acceptance.Written.Record

/-! # A connection that has data to send and sends ACKs alone: its log

The program opens a connection from 10.0.0.1 to 10.0.0.2 and gives four octets to send. The peer's window is open, or `shut` from
its <SYN,ACK> on. None of the data goes. Two seconds later nine segments of one octet come, and then ACKs alone go: none, one that
answers all nine, or nine. -/

open TcpProtoSpec
open TcpProtoSpec.Satisfiable (wire tx rx lp rp mss1460)

set_option autoImplicit false

namespace StackAccept.HeldBack

open Written

/-- How many ACKs went. -/
inductive Acks where
  | none | one | nine

def Acks.count : Acks → Nat
  | none => 0 | one => 1 | nine => 9

def steps (shut : Bool) (acked : Acks) : List Move :=
  let window := if shut then 0 else 65535
  opening window ++ [.gives 20 [1, 2, 3, 4]] ++
    (List.range 9).map (fun k => .comes 2000 (5001 + UInt32.ofNat k) 1001 16 window [7] (5001 + UInt32.ofNat k) (65535 - k)) ++
    List.replicate acked.count (.goes 2001 1001 5010 16 (room := 65526))

/-- **TCP's rules allow the log.** -/
theorem stands {shut : Bool} {acked : Acks} : Stands (steps shut acked) := by
  cases shut <;> cases acked <;> stands

end StackAccept.HeldBack
