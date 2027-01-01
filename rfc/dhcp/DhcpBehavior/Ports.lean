/-! # Calls in a DHCP client run

The program supplies instants. The protocol counts milliseconds since
opening. A packet at a later instant first runs the clock and its timers,
then the input and its timers. The observation belongs to the whole call.
-/

namespace Dhcp

/-- One operation on the local clock. -/
inductive ClientAction (Span Packet Address Check Cmd : Type) where
  | Tick (elapsed : Span)
  | Receive (message : Packet)
  | Probe (address : Address) (result : Check)
  | Command (command : Cmd)
  | Drain

/-- A call by the program. -/
inductive ClientPort (Time Packet Address Check Cmd : Type) where
  | Step (now : Time)
  | Receive (now : Time) (message : Packet)
  | Probe (address : Address) (result : Check)
  | Command (command : Cmd)
  | Give

inductive ClientObservation (Packet Out : Type) where
  | Consumed
  | Blocked (packet : Packet)
  | Busy
  | Refused
  | Output (item : Option Out)

/-- Internal counters have room through the endpoint, inclusive. -/
def ClientCountersExceeded (elapsed draws tries : Nat) : Prop :=
  2 ^ 62 < elapsed ∨ 2 ^ 62 < draws ∨ 2 ^ 62 < tries

/-- The opening instant counts only in the clock conversion. A repeated
reading is valid, even with a full output queue. -/
def ClientStepRefusal (opened elapsed draws tries t : Nat) : Prop :=
  t < opened + elapsed ∨ ClientCountersExceeded elapsed draws tries ∨ opened + 2 ^ 62 < t

variable {Time Span Packet Address Check Cmd Out State Stage : Type}

/-- A cut into local operations. The clock part precedes the receipt,
including when the packet arrives exactly at a deadline. `ms` reads an
instant and `span` the time that passed, both in whole milliseconds. -/
inductive ClientCut (ms : Time → Nat) (span : Span → Nat) (clock : State → Nat)
    (badStep badReceipt : State → Time → Prop)
    (part : State → ClientAction Span Packet Address Check Cmd →
      ClientObservation Packet Out → State → List Stage → Prop) (s : State) :
    ClientPort Time Packet Address Check Cmd → ClientObservation Packet Out →
      State → List Stage → Prop where
  | refused {t} (reason : badStep s t) :
      ClientCut ms span clock badStep badReceipt part s (.Step t) .Refused s []
  | returned {t m} (reason : badReceipt s t) :
      ClientCut ms span clock badStep badReceipt part s (.Receive t m) (.Blocked m) s []
  | step {t d s' xs} (time : ms t = clock s + span d)
      (run : part s (.Tick d) .Consumed s' xs) :
      ClientCut ms span clock badStep badReceipt part s (.Step t) .Consumed s' xs
  | receive {t m o s' xs} (time : ms t = clock s)
      (run : part s (.Receive m) o s' xs) :
      ClientCut ms span clock badStep badReceipt part s (.Receive t m) o s' xs
  | timed {t d m o mid s' xs ys} (time : ms t = clock s + span d) (later : span d ≠ 0)
      (advance : part s (.Tick d) .Consumed mid xs) (run : part mid (.Receive m) o s' ys) :
      ClientCut ms span clock badStep badReceipt part s (.Receive t m) o s' (xs ++ ys)
  | probe {a r o s' xs} (run : part s (.Probe a r) o s' xs) :
      ClientCut ms span clock badStep badReceipt part s (.Probe a r) o s' xs
  | command {cmd o s' xs} (run : part s (.Command cmd) o s' xs) :
      ClientCut ms span clock badStep badReceipt part s (.Command cmd) o s' xs
  | give {o s' xs} (run : part s .Drain o s' xs) :
      ClientCut ms span clock badStep badReceipt part s .Give o s' xs

end Dhcp
