import DhcpEngine.Effect.Client.Ports
import DhcpProtoSpec

/-! # When a public call may leave the client unchanged

These conditions use the clock reading, the counters, the phase, and
the lengths of the caller's storage. A due timer reserves up to three
more outputs and twelve draws and tries before a packet can be taken. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineRfc
set_option quotPrecheck false

scoped notation "clOutside " c:max =>
  (Dhcp.ClientCountersExceeded (c).now.val (c).entropy_index.val (c).tries.val)

/-- `opened` is the reading at the opening. Readings count in whole milliseconds, rounded down. -/
scoped notation "clBadTime " opened:max c:max t:max =>
  (Dhcp.ClientStepRefusal opened (c).now.val (c).entropy_index.val (c).tries.val
    ((t).micros.val / 1000))

scoped notation "clShort " inst:max c:max need:max =>
  (∃ rows, (Memory.coreconvertAsRefSelf_OutputsSliceOptionOutputInst inst
    |>.as_ref (c).outputs.slots) = ok rows ∧ rows.val.length < (c).outputs.len.val + need)

scoped notation "clNoRoom " inst:max c:max =>
  (clShort inst c 6 ∨ ((c).phase = Phase.Selecting ∧
    ∃ rows, (Memory.coreconvertAsRefSelf_OffersSliceOptionOfferInst inst
      |>.as_ref (c).offers) = ok rows ∧ rows.val.length ≤ (c).offer_count.val))

scoped notation "clReserve " c:max =>
  (match (c).phase with | Phase.Rebooting => 9 | Phase.Bound => 8 | _ => 7)

/-- The wake and the reading are compared in microseconds, as the program sees them. -/
scoped notation "clTimerShort " asRef:max cl:max inst:max c:max t:max =>
  ((∃ w, Client.wake asRef cl inst c = ok (some w) ∧ w.micros.val ≤ (t).micros.val) ∧
    (clShort inst c (clReserve c) ∨ 2 ^ 62 < (c).entropy_index.val + 12 ∨
      2 ^ 62 < (c).tries.val + 12))

scoped notation "clReturn " asRef:max cl:max inst:max opened:max c:max t:max =>
  (clBadTime opened c t ∨ clNoRoom inst c ∨
    (opened + (c).now.val < (t).micros.val / 1000 ∧ clTimerShort asRef cl inst c t))

scoped notation "clInvalid " c:max cmd:max =>
  (match cmd with
    | Command.Boot _ => (c).phase ≠ Phase.Stopped
    | Command.NetworkChanged => False
    | Command.Inform addr => (c).phase ≠ Phase.Stopped ∨
        Dhcp.hostAddress (UInt32.ofNat (core.num.U32.from_be_bytes addr.octets).val) = false
    | Command.RenewEarly => ¬ ((c).phase = Phase.Bound ∧ (c).lease.isSome = true)
    | Command.Release => (c).lease = none)

scoped notation "clUntaken " inst:max c:max a:max o:max =>
  (match a with
    | Dhcp.ClientAction.Tick _ => False
    | Dhcp.ClientAction.Receive m =>
        o = Dhcp.ClientObservation.Blocked m ∧ (clOutside c ∨ clNoRoom inst c)
    | Dhcp.ClientAction.Probe addr _ =>
        let checking := ∃ l, (c).candidate = some l ∧ l.configuration.address = addr
        (o = Dhcp.ClientObservation.Refused ∧ clOutside c) ∨
        (o = Dhcp.ClientObservation.Busy ∧ ¬ clOutside c ∧ checking ∧ clShort inst c 6) ∨
        (o = Dhcp.ClientObservation.Consumed ∧ ¬ clOutside c ∧ ¬ checking)
    | Dhcp.ClientAction.Command cmd =>
        (o = Dhcp.ClientObservation.Refused ∧
          (clOutside c ∨ (¬ clShort inst c 6 ∧ clInvalid c cmd))) ∨
        (o = Dhcp.ClientObservation.Busy ∧ ¬ clOutside c ∧ clShort inst c 6)
    | Dhcp.ClientAction.Drain => o = Dhcp.ClientObservation.Output none ∧
        (clOutside c ∨ (c).outputs.len.val = 0))

end DhcpEngineRfc
