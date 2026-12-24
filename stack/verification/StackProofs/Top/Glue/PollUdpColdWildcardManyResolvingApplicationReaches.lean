import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationKept
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationReceive
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationSendWildcard

/-! # Public UDP application calls while IPv6 lookups are active: one call -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- A literal public call that returned, with the native facts that say which
case of it is meant. Ordinary sends need the caller's packet and are stated
on their own. -/
inductive ColdWildcardApplicationCall {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (us us' : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop where
  | sendWildcard (handle : sockets.UdpHandle) (data : Slice U8) (to_ : sockets.udp.UdpTo) (slot : Usize)
      (row : Socket U P) (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (rowAt : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (everyAddress : row.address = none) (noSource : UdpNamesEvery row to_)
      (unchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
        (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked))
      {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
      (ran : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us'))
  | sendRefused (handle : sockets.UdpHandle) (data : Slice U8) (to_ : sockets.udp.UdpTo)
      (why : sockets.udp.UdpSendError)
      {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
      (ran : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Err why, us'))
  | recv (handle : sockets.UdpHandle)
      (answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
      (ran : sockets.udp_calls.UdpSockets.recv udp us handle = ok (answer, us'))
  | recvSlice (handle : sockets.UdpHandle) (out out' : Slice U8)
      (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
      (ran : sockets.udp_calls.UdpSockets.recv_slice udp us handle out = ok (answer, us', out'))
  | setOptions (handle : sockets.UdpHandle) (options : sockets.udp.UdpOptions)
      (answer : core.result.Result Unit sockets.udp.UdpOptionsError)
      (ran : sockets.udp_calls.UdpSockets.set_options udp us handle options = ok (answer, us'))
  | takeIcmpError (handle : sockets.UdpHandle)
      (answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle)
      (ran : sockets.udp_calls.UdpSockets.take_error udp us handle = ok (answer, us'))
  | options (handle : sockets.UdpHandle)
      (answer : core.result.Result sockets.udp.UdpOptions sockets.InvalidHandle)
      (ran : sockets.udp_calls.UdpSockets.options udp us handle = ok answer) (same_ : us' = us)
  | status (handle : sockets.UdpHandle)
      (answer : core.result.Result sockets.udp.UdpStatus sockets.InvalidHandle)
      (ran : sockets.udp_calls.UdpSockets.status udp us handle = ok answer) (same_ : us' = us)

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The history goes on at the returned sockets, with the lookups and the lookup
log it had. -/
theorem coldWildcardResolving_application_reaches {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
    {set : Sockets} {us' : UdpSocks} (initial : history.At udp c₀ facts₀ n set)
    (call : ColdWildcardApplicationCall udp set.udp us') :
    ∃ (after : ColdWildcardResolvingHistory) (added : ColdWildcardEgressEvents),
      after.At udp c₀ facts₀ n { set with udp := us' } ∧
      after.base.events = history.base.events.append added ∧ after.log = history.log ∧
      after.lookups = history.lookups ∧ after.base.refusal = history.base.refusal ∧
      history.base.tracked <+: after.base.tracked ∧
      history.Reaches udp c₀ facts₀ n { set with udp := us' } := by
  have keep : history.At udp c₀ facts₀ n { set with udp := us' } →
      ∃ (after : ColdWildcardResolvingHistory) (added : ColdWildcardEgressEvents),
        after.At udp c₀ facts₀ n { set with udp := us' } ∧
        after.base.events = history.base.events.append added ∧ after.log = history.log ∧
        after.lookups = history.lookups ∧ after.base.refusal = history.base.refusal ∧
        history.base.tracked <+: after.base.tracked ∧
        history.Reaches udp c₀ facts₀ n { set with udp := us' } := fun at_ =>
    ⟨history, .empty, at_, (ColdWildcardEgressEvents.append_empty _).symm, rfl, rfl, rfl, List.prefix_rfl,
      at_.reaches_self⟩
  have next : ∀ (events : ColdWildcardEgressEvents) (more : List ColdWildcardTracked),
      (history.next events (history.base.tracked ++ more) history.base.refusal history.lookups []).At
        udp c₀ facts₀ n { set with udp := us' } →
      ∃ (after : ColdWildcardResolvingHistory) (added : ColdWildcardEgressEvents),
        after.At udp c₀ facts₀ n { set with udp := us' } ∧
        after.base.events = history.base.events.append added ∧ after.log = history.log ∧
        after.lookups = history.lookups ∧ after.base.refusal = history.base.refusal ∧
        history.base.tracked <+: after.base.tracked ∧
        history.Reaches udp c₀ facts₀ n { set with udp := us' } := fun events more at_ =>
    ⟨_, events, at_, rfl, List.append_nil _, rfl, rfl, List.prefix_append _ _, _, events, [], at_, rfl, rfl⟩
  have received : ∀ {handle pay m},
      ColdWildcardResolvingReceived udp c₀ facts₀ n history set us' handle pay m → _ :=
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, at_⟩ => next _ [] (by rw [List.append_nil]; exact at_)
  cases call with
  | sendWildcard handle data to_ slot row rowOf rowAt everyAddress noSource unchecked ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, at_⟩ := coldWildcardResolving_send_wildcard_of_run storage
      entriesLaw initial rowOf rowAt everyAddress noSource unchecked ran
    exact next _ _ at_
  | sendRefused handle data to_ why ran =>
    exact keep (coldWildcardResolving_send_refused_of_run storage entriesLaw initial ran).2.2
  | recv handle answer ran =>
    have native := coldWildcardResolving_recv_of_run storage initial ran
    cases answer with
    | Ok _ => obtain ⟨_, _, _, _, taken⟩ := native; exact received taken
    | Err _ => exact keep native.2.2
  | recvSlice handle out out' answer ran =>
    have native := coldWildcardResolving_recv_slice_of_run storage initial ran
    cases answer with
    | Ok _ => obtain ⟨_, _, _, _, _, _, taken⟩ := native; exact received taken
    | Err why =>
      cases why with
      | Truncated | InvalidHandle | WouldBlock => exact keep native.2.2.2
  | setOptions handle options answer ran =>
    exact keep (coldWildcardResolving_set_options_of_run entriesLaw initial ran).2.2
  | takeIcmpError handle answer ran =>
    exact keep (coldWildcardResolving_take_error_of_run entriesLaw initial ran).2.2
  | options _ _ _ same_ | status _ _ _ same_ =>
    exact keep (initial.same_udp (by rw [same_]) (by rw [same_]))

#print axioms coldWildcardResolving_application_reaches

end StackGlue.Poll
