import UdpLayer.Effect.Arrive
import UdpLayer.Inv.SendQueues

/-! # Native UDP arrival does not read the pending send error

The same arrival on a state that differs only in `send_error` gives the same
answer and the same next state, up to that field. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ManyArriveNative

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple mem

private theorem queue_arrival_with_send_error {mem : memory.Memory UM U P Rows Addr} {s next : UdpState}
    {slot : Usize} {d : fictionet_interface_datagrams.Datagram (Slice U8)} {octets : Slice U8}
    {p : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    {port : U16} {specific : Option fictionet_core.addresses.Address}
    (error : Option fictionet_interface_datagrams.SendRefusal)
    (run : UdpEffect.QueueArrivalRun mem s slot d octets p port specific next) :
    UdpEffect.QueueArrivalRun mem { s with send_error := error } slot d octets p port specific
      { next with send_error := error } := by
  cases run with
  | empty prep edit => exact .empty prep edit
  | queued prep edit push => exact .queued prep edit push

private theorem find_with_send_error {mem : memory.Memory UM U P Rows Addr} {s : UdpState}
    {port : U16} {specific : Option fictionet_core.addresses.Address}
    {src : fictionet_core.addresses.Address} {srcPort : U16} {found : Option Usize}
    (error : Option fictionet_interface_datagrams.SendRefusal)
    (run : UdpEffect.FindRun mem s port specific src srcPort found) :
    UdpEffect.FindRun mem { s with send_error := error } port specific src srcPort found :=
  UdpEffect.find_to_run
    (show Udp.find mem s port specific src srcPort = ok found from UdpEffect.find_of_run run)

private theorem find_acquiring_with_send_error {mem : memory.Memory UM U P Rows Addr} {s : UdpState}
    {port : U16} {found : Option Usize}
    (error : Option fictionet_interface_datagrams.SendRefusal)
    (run : UdpEffect.FindAcquiringRun mem s port found) :
    UdpEffect.FindAcquiringRun mem { s with send_error := error } port found :=
  UdpEffect.find_acquiring_to_run
    (show Udp.find_acquiring mem s port = ok found from UdpEffect.find_acquiring_of_run run)

/-- Native arrival neither reads nor writes the pending send error. -/
theorem udp_arrive_with_send_error {mem : memory.Memory UM U P Rows Addr} {s next : UdpState}
    {now : U64} {b : Bl} {a : UdpEffect.TakeArrival}
    (error : Option fictionet_interface_datagrams.SendRefusal)
    (run : (UdpTakes mem).arrive s now b = ok (a, next)) :
    (UdpTakes mem).arrive { s with send_error := error } now b =
      ok (a, { next with send_error := error }) := by
  refine UdpEffect.arrive_of_run (now := now) ?_
  have effect := UdpEffect.arrive_to_run (now := now) run
  cases effect with
  | probe_due => exact .probe_due
  | error report slot => exact .error report slot
  | transport take =>
    refine .transport ?_
    cases take with
    | acquiring_branch on acquiring =>
      refine .acquiring_branch on ?_
      cases acquiring with
      | bad_header x => exact .bad_header x
      | bad_checksum x y z => exact .bad_checksum x y z
      | bad_source x y z w => exact .bad_source x y z w
      | unmatched x y z => exact .unmatched x y (find_acquiring_with_send_error error z)
      | matched x y z queued =>
        cases queued with
        | mk named write =>
          exact .matched x y (find_acquiring_with_send_error error z)
            (.mk named (queue_arrival_with_send_error error write))
    | bad_header x y => exact .bad_header x y
    | bad_checksum x y z w => exact .bad_checksum x y z w
    | bad_source x y z w => exact .bad_source x y z w
    | unmatched_silent x y look z =>
      exact .unmatched_silent x y ⟨look.ports, look.spec_run, find_with_send_error error look.find_run⟩ z
    | unmatched_refused x y look z =>
      exact .unmatched_refused x y ⟨look.ports, look.spec_run, find_with_send_error error look.find_run⟩ z
    | matched x y look write =>
      exact .matched x y ⟨look.ports, look.spec_run, find_with_send_error error look.find_run⟩
        (queue_arrival_with_send_error error write)

end ManyArriveNative

#print axioms udp_arrive_with_send_error

end StackGlue.Poll
