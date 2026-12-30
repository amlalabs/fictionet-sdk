/-! # Calls in a DHCP client run

The program supplies instants. The protocol counts milliseconds since
opening. A packet at a later instant first runs the clock and its timers,
then the input and its timers. The observation belongs to the whole call.
-/

namespace Dhcp

/-- One operation on the local clock. -/
inductive ClientAction (Time Packet Address Check Cmd : Type) where
  | Tick (elapsed : Time)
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

variable {Time Packet Address Check Cmd Out State Stage : Type}

/-- A cut into local operations. The clock part precedes the receipt,
including when the packet arrives exactly at a deadline. -/
inductive ClientCut (ms : Time → Nat) (clock : State → Nat)
    (part : State → ClientAction Time Packet Address Check Cmd →
      ClientObservation Packet Out → State → List Stage → Prop) (s : State) :
    ClientPort Time Packet Address Check Cmd → ClientObservation Packet Out →
      State → List Stage → Prop where
  | refused {t} : ClientCut ms clock part s (.Step t) .Refused s []
  | returned {t m} : ClientCut ms clock part s (.Receive t m) (.Blocked m) s []
  | step {t d s' xs} (time : ms t = clock s + ms d)
      (run : part s (.Tick d) .Consumed s' xs) :
      ClientCut ms clock part s (.Step t) .Consumed s' xs
  | receive {t m o s' xs} (time : ms t = clock s)
      (run : part s (.Receive m) o s' xs) :
      ClientCut ms clock part s (.Receive t m) o s' xs
  | timed {t d m o mid s' xs ys} (time : ms t = clock s + ms d) (later : ms d ≠ 0)
      (advance : part s (.Tick d) .Consumed mid xs) (run : part mid (.Receive m) o s' ys) :
      ClientCut ms clock part s (.Receive t m) o s' (xs ++ ys)
  | probe {a r o s' xs} (run : part s (.Probe a r) o s' xs) :
      ClientCut ms clock part s (.Probe a r) o s' xs
  | command {cmd o s' xs} (run : part s (.Command cmd) o s' xs) :
      ClientCut ms clock part s (.Command cmd) o s' xs
  | give {o s' xs} (run : part s .Drain o s' xs) :
      ClientCut ms clock part s .Give o s' xs

end Dhcp
