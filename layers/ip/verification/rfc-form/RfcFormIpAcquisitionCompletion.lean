import RfcFormIpReading

/-! The ordinary IP API reading includes completion of the Rust unit setter.
The host transition and its physical observations are those of the existing IP RFC form. -/

open Aeneas Aeneas.Std
open Machines Machines.Calls
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace RfcFormIpReading

abbrev IpAnswerWithCompletion := Sum IpAnswer Unit

abbrev IpLayerUp :=
  fictionet_interface_datagrams.Up
    (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))

/-- Project an API observation to the existing outer IP boundary. -/
def forgetIpUnitCompletion {Ab N : Type} :
    Told Ab IpAnswerWithCompletion N → Option (Told Ab IpAnswer N)
  | .record record => some (.record record)
  | .never reason => some (.never reason)
  | .answer (.inl answer) => some (.answer answer)
  | .answer (.inr ()) => none

/-- Acquisition completes with unit at the IP call boundary.
Every packet, report and transport answer keeps the original interpretation. -/
def ipRfcWithCompletion (hosts : Whole.Hosts) (choices : Whole.Choices) :
    Rfc Whole.Ev Whole.Below (Sum Whole.Up Unit) Whole.FromTransport Whole.Down :=
  let base := Whole.whole hosts choices
  { base with
    up := fun event => match event with
      | .setAcquiring4 _ | .setLoopback _ | .setAnyIp _ | .setGateway4 .. | .setReassemblyTimeout _ true => [.inr ()]
      | _ => (base.up event).map Sum.inl }

theorem ipRfcWithCompletion_latest (hosts : Whole.Hosts) (choices : Whole.Choices)
    (log : List Whole.Ev) :
    (ipRfcWithCompletion hosts choices).latest log = (Whole.whole hosts choices).latest log := by
  induction log with
  | nil => rfl
  | cons event rest ih =>
    simp only [Rfc.latest,
      show (ipRfcWithCompletion hosts choices).time event = (Whole.whole hosts choices).time event from rfl,
      ih]

def ipReadingWithCompletion :
    Reading Whole.Below (Sum Whole.Up Unit) Whole.FromTransport Whole.Down
      (Took (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_datagrams.SendRefusal)
      (Told IpLayerUp IpAnswerWithCompletion fictionet_interface_datagrams.SendRefusal)
      (Asked (fictionet_interface_datagrams.IpSend U32 Unit)
        (fictionet_core.layer.PairRefusal IpLayerUp
          (fictionet_interface_datagrams.PortUnreachable
            (fictionet_interface_datagrams.Datagram (Slice U8))))
        IpCall)
      (Item (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken) where
  below := ipReading.below
  above previous := ipReading.above (previous.filterMap forgetIpUnitCompletion)
  up observed expected :=
    match forgetIpUnitCompletion observed, expected with
    | some old, .inl value => ipReading.up old value
    | none, .inr () => True
    | _, _ => False
  down := ipReading.down
  released := ipReading.released
  deferred := ipReading.deferred
  failed := ipReading.failed
  waiting := ipReading.waiting

end RfcFormIpReading
