import FictionetEngineDhcp
import DhcpBehavior.Ports

/-! # Reading the translated public calls as observations of a run -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineRfc
set_option quotPrecheck false

scoped notation "clPort " B:max =>
  (Dhcp.ClientPort fictionet_core.Time (Received B) core.net.ip_addr.Ipv4Addr ProbeResult
    (Command B))
scoped notation "clObs " B:max => (Dhcp.ClientObservation (Received B) (Output B))

scoped notation "clAnswer " ans:max =>
  (match ans with
    | Answer.Consumed => Dhcp.ClientObservation.Consumed
    | Answer.Refused => Dhcp.ClientObservation.Refused
    | Answer.Busy => Dhcp.ClientObservation.Busy)

/-- The four public calls. In particular a handback records the packet
the client actually returned. -/
scoped notation "clPublic" =>
  (fun {B M E O Q V W S : Type} (asRef : core.convert.AsRef B (Slice U8))
      (cl : core.clone.Clone B) (inst : Memory M B O Q V W S) (EInst : Entropy E)
      (c : Client B M O Q V W S) (entropy : E) (a : clPort B) =>
    (match a with
    | .Step t => do
      let (taken, c') ← Client.step asRef cl inst EInst c t entropy
      ok (if taken then .Consumed else .Refused, c')
    | .Receive t m => do
      let (result, c') ← Client.take_below asRef cl inst EInst c t entropy m
      match result with
      | .Ok () => ok (.Consumed, c')
      | .Err back => ok (.Blocked back, c')
    | .Probe addr result => do
      let (answer, c') ← Client.take_above asRef cl inst EInst c entropy (.Probe addr result)
      ok (clAnswer answer, c')
    | .Command cmd => do
      let (answer, c') ← Client.take_above asRef cl inst EInst c entropy (.Command cmd)
      ok (clAnswer answer, c')
    | .Give => do
      let (out, c') ← Client.give asRef cl inst EInst c entropy
      ok (.Output out, c') : Result (clObs B × Client B M O Q V W S)))

/-- No reading is past the wake, in microseconds, as the program sees them. -/
scoped notation "clTimely " asRef:max cl:max inst:max c:max a:max =>
  (match a with
    | Dhcp.ClientPort.Step t | Dhcp.ClientPort.Receive t _ =>
      ∀ w, Client.wake asRef cl inst c = ok (some w) → t.micros.val ≤ w.micros.val
    | _ => True)

end DhcpEngineRfc
