import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Error4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpConfigNative
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollNativeOrderedRouter4
import StackProofs.Top.Glue.PollNativeRefusedReason4

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls IpLayerFrontFitting
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Exact native transport refusal over the reached routed state, with the packet and
any ICMP reply recorded in the host transition. The reply goes from the address the datagram
asked for, held or only taken in. -/
structure NativeV4RefusedRoutedPost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState im) (q : Whole.State)
    (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (h' : StackHost im) (owe : List StackBoundary.Frame) (left : Whole.State)
    (drops : List StackBoundary.Frame) : Prop where
  retained : left = { q with owed := left.owed }
  room : RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops left.owed False
  has_room : s.host.icmp.len.val < s.host.icmp.most.val → drops = []
  redirect : redirOf h' = redirOf s.host
  run : v4.refused (StackEffect.Tx.ipMem im) s.host now cast false p why = ok h'
  step : Whole.Step (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) ipChoices left
    (.handBack4 now.val (wire p.val) (castOf cast)
      (match why with | .Protocol => .noTransport | .Port => .noPort) owe)
    { left with owed := left.owed ++ owe }
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { left with owed := left.owed ++ owe }
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now
  ids : IpLayerId4.IdsOwe c left.owed (IpLayerId4.hostIds s.host) owe (IpLayerId4.hostIds h')
  message : now = s.host.now → (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) →
    RefusedMessage4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) r4 r6 left now.val (wire p.val) (castOf cast) false
      s.host.limit4 h'.limit4 owe

/-- Replaying the room check precedes the routed refusal at the host's reached clock. -/
theorem native_v4_refused_routed
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (atClock : now = s.host.now)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused) :
    ∃ h' owe left drops, NativeV4RefusedRoutedPost c e4 e6 r4 r6 g4 g6 s q now cast p why h' owe left drops := by
  obtain ⟨host, owe, left, drops, refused⟩ :=
    hinv.routed.refused4 (cfg := hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) atClock cast false p why
    (fun h read => (class4_hostTaking4 hinv read cast).imp fun _ found => ⟨found.1, found.2.2.2.1⟩)
    (fun h read own => by
      have single := hostTaking4_local hinv read.well_formed.1 own
      rw [show wireDestination4 (wire p.val) = h.destination from word4_of read.destination_eq] at single
      exact ⟨single.1, single.2.1, single.2.2.1, single.2.2.2⟩)
    (broadcast4_hostOf_iff c e4 e6 g4 g6)
    (fun key four => by simp [HostPaths.sendLimit, discovers, four, hostTaking4, hostConfigTaking, hostOf, RfcFormIpReading.ipHostOf])
  refine ⟨host, owe, { q with owed := left }, drops, {
    retained := rfl, room := refused.room, has_room := fun room => refused.has_room (.inl room)
    redirect := by rw [refused.kept]; rfl
    run := refused.run, step := ⟨by cases why <;> exact refused.back, rfl⟩
    inv := .of_routed refused.inv (by rw [refused.kept]; exact hinv.six.held_assigned)
    limit_last := by rw [refused.kept], now_kept := by rw [refused.kept], ids := refused.ids
    message := fun clock noStale => refused.message fun h read own hop => ?_ }⟩
  have long : 20 ≤ (wire p.val).length := read.well_formed.1
  have from_ : destination4 (wire p.val) = natBytes 4 h.destination.val := slice4_word (by omega) read.destination_eq
  rw [from_] at own ⊢
  rw [show source4 (wire p.val) = natBytes 4 h.source.val from slice4_word (by omega) read.source_eq, clock,
    ← hinv.view_eq]
  rw [errorHop4, ite_eq_right Bool.false_ne_true, IpAdmissionView.nextHop4_inOrder]
  exact hostTaking4_orderedFirstHop (tos := 0#u8) hinv noStale (word4_of read.source_eq).symm
    (word4_of read.destination_eq).symm own

end StackGlue.Poll
