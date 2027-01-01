import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollNativeOwedHop6
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Lemmas.V6.Reasm.V6Held
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import IpLayer.Top.Fragment.FullTable
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragHelpers
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragNonFirst
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Top.LaterClock
import IpLayer.Top.Error4.TimeExceeded
import StackProofs.Top.Glue.PollNativeKeyEndsLog
import IpLayer.Lemmas.Expire
import IpLayer.Lemmas.V4.Arrive.V4Fragment
import StackProofs.Top.Glue.PollReassemblyDrop
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Top.Error4.Cut
import IpLayer.Top.Error4.Whole
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.PathMtuClock
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRefuse
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Top.Join.RoomMade
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4GatherHeld
import IpLayer.Lemmas.V4.Echo.EchoRequest
import IpLayer.Lemmas.V4.Echo.EchoReply4
import IpLayer.Top.ReassembledLong
import StackProofs.Top.Glue.PollNativeArrivalKinds4
import StackProofs.Top.Glue.PollAnyIpRedirect4Deliver
import StackProofs.Top.Glue.PollNativeRoutedV4Redirect
import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import IpLayer.Top.Fragment.FullTable
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragHelpers
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragNonFirst
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Top.LaterClock
import IpLayer.Top.Error4.TimeExceeded
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Join.HostParts
import StackProofs.Top.Glue.PollNativeKeyEndsLog
import IpLayer.Lemmas.Expire
import IpLayer.Lemmas.V4.Arrive.V4Fragment
import StackProofs.Top.Glue.PollReassemblyDrop
import IpLayer.Lemmas.Queue.Pop
import IpLayer.Lemmas.Queue.Front
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.PathMtuClock
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRefuse
import IpLayer.Lemmas.Redirect
import IpLayer.Top.Form.Stays
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Top.Join.RoomMade
import IpLayer.Lemmas.V4.Reasm.V4Reassembled
import IpLayer.Top.Runs.Began4

/-! Native completion of an IPv4 reassembly on the routed native IP invariant:
the datagram is held for the transport layer, or one silent routed event
closes it. Echo replies and Redirects use the live static routes. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerFrontFitting IpLayerId4
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Silent completion step emitted by `v4.reassembled` when `v4.held = none`. -/
structure V4ReassembledWholeRouted
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s s' : StackDriven.IpState im) (q : Whole.State) (t : Nat) (k : Key)
    (ev : Whole.Ev) (address : TakenAddress) (sg4 : Option U32) (q' : Whole.State) : Prop where
  not_reconfig : ¬ ev.Reconfig
  route_ok : ∀ gw, sg4 = some gw →
    ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some gw.bv)
  /-- The address taken in is one the stack takes in for a datagram `w` at its clock. -/
  address_ok : address = {} ∨ ∃ w, address = asTaken4 s.host w ∨ address = takenFor4 s.host w
  quiet : arrivingDatagram ev = none
  other : endsReasm4 ev = false
  first : PlainAnswer4 q ev := by exact trivial
  kind : ev.AtArrival4 := by exact trivial
  kept : Asks4 ev → q'.owed = q.owed ++ owedMadeBy ev := by keeps_owed4
  due : LostDue4 q ev := by exact trivial
  /-- Its answer goes to a first hop of its own path. -/
  routed : RoutedOwe4 (hostOf c e4 e6 g4 g6) address r4 r6 q.paths s.host.now.val (answer4 ev) := by exact .nil
  step : TakenStep (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) address)
    (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices { q with held := some k } ev q'
  below_nil : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = []
  above_nil : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = []
  up_nil : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
  down_nil : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = []
  time_ok : ((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∧ sg4 = none ∧ address = {}) ∨
    (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t
  ids : IdsStep c { q with held := some k } (hostIds s.host) ev q' (hostIds s'.host)
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q'
  no_stale : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) → r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q'.paths
  sent4_eq : q'.sent4 = q.sent4
  errors6_eq : q'.errors6 = q.errors6
  reasm_eq : q'.reasm = q.reasm.filter (fun e => decide (e.1 ≠ k))
  paths_eq : q'.paths = q.paths

/-- One silent routed event that closes a gathered IPv4 reassembly, from the
exact specification state `q` before it to `q'` after it. -/
structure V4SilentRouted
    (c₀ c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s s' : StackDriven.IpState im) (q q' : Whole.State) (t : Nat) (ev : IpNativeRoutedEv) : Prop where
  step : ∀ st : IpEvolvedState, st.hostConfig c₀ = hostOf c e4 e6 g4 g6 →
    st.anyIp = c.any_ip → st.addrs4 = e4 → st.tried4 = r4 → st.tried6 = r6 → st.q = q → IpNativeRoutedStep c₀ st ev { st with q := q' }
  rule : ∀ st : IpEvolvedState, st.hostConfig c₀ = hostOf c e4 e6 g4 g6 → st.tried4 = r4 → st.tried6 = r6 →
    st.q = q → AnswerRule4 c₀ st ev { st with q := q' }
  below_nil : ipNativeRoutedBelow c₀ ev = []
  above_nil : ipNativeRoutedAbove c₀ ev = []
  up_nil : ipNativeRoutedUp c₀ ev = []
  down_nil : ipNativeRoutedDown c₀ ev = []
  time_ok : ipNativeRoutedTime c₀ ev = none ∨ ipNativeRoutedTime c₀ ev = some t
  keepsSix : ev.PreservesSix
  /-- What it does to the Identification counters, once the clock is at `t`. -/
  ids : c.ipv4_id_key = c₀.ipv4_id_key → ∀ st : IpEvolvedState, st.q = q →
    RoutedIds c₀ st { hostIds s.host with now := t } ev { st with q := q' } (hostIds s'.host)
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q'
  no_stale : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) → r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q'.paths
  routes6 : ∀ e ∈ q'.paths.routes, e.key.ipv6 = true → e ∈ q.paths.routes
  sent4_eq : q'.sent4 = q.sent4
  errors6_eq : q'.errors6 = q.errors6

/-- `RingRefuses` of the model step a routed event makes. -/
def RingRefusesRouted (hc : HostConfig) (q : Whole.State) : IpNativeRoutedEv → Prop
  | .evolved (.normal ev) | .evolved (.routed ev ..) | .evolved (.taken ev ..) | .evolved (.routedWrap4 ev ..)
  | .evolved (.routedWrap6 ev ..) | .evolved (.configuredReconfig6 ev ..) => RingRefuses hc q ev
  | _ => False

/-- Whatever was taken in, the ring refuses the arrival's event when it refuses its model step. -/
theorem ringRefusesRouted_arrivalEv4 {hc : HostConfig} {q : Whole.State} (ev : Whole.Ev) (t : U64)
    (address : TakenAddress) (sg4 : Option U32) :
    RingRefusesRouted hc q (arrivalEv4 ev t address sg4) = RingRefuses hc q ev := by
  unfold arrivalEv4
  cases address.v4 <;> cases sg4 <;> rfl

/-- A whole-datagram completion event, with its optional static IPv4 gateway,
is one silent routed event. -/
theorem V4ReassembledWholeRouted.silent {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s s' : StackDriven.IpState im} {q q' : Whole.State} {t : Nat} {k : Key} {ev : Whole.Ev}
    {address : TakenAddress} {sg4 : Option U32}
    {left : List StackBoundary.Frame}
    (atTime : s.host.now.val = t) (before : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (post : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s s' { q with owed := left } t k ev address sg4 q') :
    V4SilentRouted c₀ c e4 e6 r4 r6 g4 g6 s s' { q with held := some k, owed := left } q' t
      (arrivalEv4 ev s.host.now address sg4) := by
  obtain ⟨below, above, up, down, time⟩ := arrivalEv4_reads (c₀ := c₀) ev s.host.now address sg4
  have nothing : address.v4 = none → address = {} := by
    rcases post.address_ok with rfl | ⟨w, rfl | rfl⟩
    · exact fun _ => rfl
    · intro none_; unfold asTaken4 at none_ ⊢; rw [none_]
    · exact takenFor4_named.2.1
  refine {
    step := fun st host anyIp addresses routes4 routes6 start => ?_
    rule := fun st host routes4 routes6 start => ?_
    below_nil := below.trans post.below_nil
    above_nil := above.trans post.above_nil
    up_nil := up.trans post.up_nil
    down_nil := down.trans post.down_nil
    time_ok := by rw [time]; exact post.time_ok.imp (·.1) id
    keepsSix := arrivalEv4_preservesSix post.not_reconfig _ _ _
    ids := fun idKey st start => arrivalEv4_ids _ _ _ (by rw [start, ← atTime]; exact post.ids.of_key idKey)
    inv := post.inv, no_stale := post.no_stale
    routes6 := fun e member _ => by rw [post.paths_eq] at member; exact member
    sent4_eq := post.sent4_eq, errors6_eq := post.errors6_eq }
  swap
  · rcases post.time_ok with ⟨untimed, -⟩ | timed
    · exact answerRule4_quiet post.kind (by cases ev <;> first | rfl | cases untimed)
        (by rw [start]; exact post.kept) (by rw [start]; exact post.due)
    · exact answerRule4_answered (now := s.host.now.val) post.kind nothing (timed.trans (by rw [atTime])) (by
        rw [host, routes4, routes6, start]; exact post.routed) (by rw [start]; exact post.first) (by rw [start]; exact post.kept)
        (by rw [start]; exact post.due)
  have step : TakenStep (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) address)
      (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices { q with held := some k, owed := left } ev q' :=
    post.step
  rcases post.time_ok with ⟨_, rfl, rfl⟩ | timed
  · rw [hostConfigTaking_none] at step
    refine ⟨?_, IpEvolvedEv.noEnd4 post.other⟩
    rw [← IpEvolvedState.after_of_below c₀ post.below_nil]
    exact .of_taken (Whole.not_setsHost_of_above_nil post.above_nil) q' post.not_reconfig (by rw [host, start]; exact step)
  · have here : ({ st with q := { q with held := some k, owed := left } } : IpEvolvedState) = st := by rw [← start]
    have hostQ : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
      rw [← host]; exact IpEvolvedState.hostConfig_of_now (q := st.q) (by rw [start]) (by rw [start]) (by rw [start]) (by rw [start])
    have taking : ({ st with q := { q with held := some k, owed := left } } : IpEvolvedState).Taking c₀ s.host.now address
        (arrivingDatagram ev) := by
      rw [post.quiet]
      rcases post.address_ok with rfl | ⟨w, rfl | rfl⟩
      · exact ⟨fun _ no => (nomatch no), fun _ no => (nomatch no), fun no => (nomatch no)⟩
      · have all := asTaken4_taking before hostQ anyIp addresses routes4 w
        exact ⟨all.v4, all.v6, all.source⟩
      · have all := takenFor4_taking before hostQ anyIp addresses routes4 (p := w) none (fun _ no => by cases no)
        exact ⟨all.v4, all.v6, all.source⟩
    have native := arrivalEv4_step (st := st) (by rw [here]; exact host) post.not_reconfig
      (.inr (timed.trans (by rw [atTime]))) nothing taking
      (fun gw chosen => (post.route_ok gw chosen).imp fun _ best => longest4_set (routes4 ▸ best)) step post.other
      (Whole.not_setsHost_of_above_nil post.above_nil)
      (IpEvolvedState.after_of_below c₀ post.below_nil) (.inr fun lost _ is => by
        subst is; cases lost <;> first | (cases timed; done) | (cases post.above_nil; done) | exact post.due.elim)
    rw [here] at native; exact native

/-- `qa` is `q`, or `q` with its learned path estimates aged to `t`. -/
def AgedTo (t : Nat) (q qa : Whole.State) : Prop :=
  qa = q ∨ ∃ keep4 keep6, ∀ cfg ch, Whole.Step cfg ch q (.age t keep4 keep6) qa

/-- Aging changes the estimates and their time only. -/
theorem AgedTo.same {t : Nat} {q qa : Whole.State} (aged : AgedTo t q qa) (hc : HostConfig) :
    qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths }, aged := qa.aged } := by
  rcases aged with rfl | ⟨_, _, step⟩
  · rfl
  · obtain ⟨-, -, rfl⟩ := step hc ipChoices
    rfl

/-- Aging does not depend on the datagram held. -/
theorem AgedTo.held {t : Nat} {q qa : Whole.State} (aged : AgedTo t q qa) (held : Option Key) :
    AgedTo t { q with held } { qa with held } := by
  refine aged.imp (fun same => by rw [same]) fun ⟨keep4, keep6, step⟩ => ⟨keep4, keep6, fun cfg ch => ?_⟩
  obtain ⟨dropped4, dropped6, rfl⟩ := step cfg ch
  exact ⟨dropped4, dropped6, rfl⟩

/-- Postcondition of `v4.reassembled`: the datagram is held, or the messages `drops` at the head of
a full ring go and one silent step ends the reassembly. Before a reply is sized, the path estimates are aged. Stated directly on `IpNativeRoutedInv`. -/
structure V4ReassembledRoutedPost
    (c₀ c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState im) (q : Whole.State) (now : U64) (t : Nat) (atIdx : Usize) (k : Key)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState im) : Prop where
  run : v4.reassembled (ipMem im) s now atIdx = ok (a, s')
  limit_last : s'.host.limit.last = s.host.limit.last
  now_kept : s'.host.now = s.host.now
  outcome :
    (a = .Held ∧ Nonempty (V4HeldRouted c e4 e6 r4 r6 g4 g6 s' { q with held := some k }) ∧
      redirOf s'.host = redirOf s.host ∧ s'.host.ident4 = s.host.ident4) ∨
    (a = .Done ∧ ∃ qa drops left ev q', AgedTo t q qa ∧
      RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 qa drops left
        (RingRefusesRouted (hostOf c e4 e6 g4 g6) { qa with held := some k, owed := left } ev) ∧
      V4SilentRouted c₀ c e4 e6 r4 r6 g4 g6 s s' { qa with held := some k, owed := left } q' t ev ∧
      ∀ e ∈ q'.reasm, e ∈ q.reasm)

private theorem answer4_reassembled_other_routed
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (groups : ∀ g ∈ g4, g.val / 2 ^ 28 = 14) (q : Whole.State) (t : Nat) (sl : reasm.Slot)
    (unit1 : Slice U8) (h1 : fictionet_proto_ip.ipv4.Header)
    (hdst1 : h1.destination.val = v4Dst (wire unit1.val)) (ac : v4.Cast4)
    (hbc1 : ac = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) ∧
      IsBcast4 e4 h1.destination ∧ ¬ IsLocal4 e4 h1.destination)
    (hmc1 : ac = .Multicast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) ∧
      IsGroup4 g4 h1.destination ∧ ¬ IsLocal4 e4 h1.destination ∧ ¬ IsBcast4 e4 h1.destination)
    (hac_not : ac ≠ .Not) (hac_acq : ac ≠ .Acquiring)
    (h8 : 8 ≤ (payload4 (wire unit1.val)).length) (kind : U8)
    (hbt0 : byteAt (payload4 (wire unit1.val)) 0 = kind.val)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning (wire unit1.val) = some d_m)
    (hdm_pay : d_m.payload = payload4 (wire unit1.val))
    (hcond8 : ¬ (kind = 8#u8 ∧ ac = .Ours)) (hk5 : ¬ kind = 5#u8)
    (spec_c : Option (List UInt8))
    (hspec_c : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 (wire unit1.val)) spec_c)
    (hown_c : (∃ a, (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress a) →
      (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress (addr4 (spec_c.getD [])))
    (hdst_c : ¬ (v4IsLimitedBroadcast d_m.header.dst ∨ v4IsZeroBroadcast d_m.header.dst ∨
      (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast d_m.header.dst ∨
      v4IsMulticast d_m.header.dst) ∧ ¬ v4IsThisNetwork d_m.header.dst →
      addr4 (spec_c.getD []) = d_m.header.dst) :
    ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths q.pmtu4 (emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 - 20) (wire unit1.val) (castOf sl.cast) act [] q.paths := by
  by_cases hk8 : kind = 8#u8
  · have ht8 : byteAt (payload4 (wire unit1.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
    have hmc_v4 : ac = .Multicast ↔ V4MulticastArrival c e4 e6 g4 g6 sl.cast unit1 h1 := by
      rw [hmc1]; constructor
      · rintro ⟨ha, hg, hnl, hnb⟩
        refine ⟨ha, ?_, hg, hnl, hnb⟩
        rcases hg with h224 | hmem
        · rw [h224]; decide
        · exact groups h1.destination hmem
      · rintro ⟨ha, _, hg, hnl, hnb⟩
        exact ⟨ha, hg, hnl, hnb⟩
    exact ⟨.discard, answer4_echo_discard c e4 e6 g4 g6 q t sl.cast unit1 h1 ac hdst1
      hac_not hac_acq hbc1 hmc_v4 h8 d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c ht8
      (fun ho => hcond8 ⟨hk8, ho⟩)⟩
  · by_cases hkerr : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
    · have htk : byteAt (payload4 (wire unit1.val)) 0 = 3 ∨
          byteAt (payload4 (wire unit1.val)) 0 = 11 ∨ byteAt (payload4 (wire unit1.val)) 0 = 12 := by
        rcases hkerr with e | e | e <;> [left; (right; left); (right; right)] <;> rw [hbt0, e] <;> rfl
      exact answer4_of_error_kind c e4 e6 g4 g6 t q.paths (wire unit1.val) (castOf sl.cast)
        d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c h8 htk
    · have hne3 : byteAt (payload4 (wire unit1.val)) 0 ≠ 3 := fun e => hkerr (Or.inl (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl)))
      have hne5 : byteAt (payload4 (wire unit1.val)) 0 ≠ 5 := fun e => hk5 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
      have hne8 : byteAt (payload4 (wire unit1.val)) 0 ≠ 8 := fun e => hk8 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
      have hne11 : byteAt (payload4 (wire unit1.val)) 0 ≠ 11 := fun e => hkerr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))))
      have hne12 : byteAt (payload4 (wire unit1.val)) 0 ≠ 12 := fun e => hkerr (Or.inr (Or.inr (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))))
      exact answer4_of_other_kind c e4 e6 g4 g6 q t sl.cast unit1 h8 d_m hdm hdm_pay spec_c hspec_c
        hown_c hdst_c hne3 hne5 hne8 hne11 hne12

/-- Native `v4.reassembled` across all `68..65535` device MTUs directly on
`IpNativeRoutedInv` with arbitrary live static routes `r4`/`r6`. -/
theorem v4_reassembled_routed
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {rCfg : HostConfig}
    (hreasm : ReasmInv (ipMem im) rCfg s.reasm q.reasm)
    (now : U64) (clock : now.val = s.host.now.val) (t : Nat) (atTime : s.host.now.val = t) (atIdx : Usize) (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem im).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem im).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (k : Key) (r : Reassembly) (z : Zero)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (inOrder : ReassemblesFirst r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val))) :
    ∃ a s', V4ReassembledRoutedPost c₀ c e4 e6 r4 r6 g4 g6 s q now t atIdx k a s' := by
  let mem := ipMem im
  have hreasm_body := inOrder.reassembles
  have agedOf {qa : Whole.State} (aged : AgedTo t q qa) (before : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s qa)
      {s' : StackDriven.IpState im} {ev : Whole.Ev} {address : TakenAddress} {sg4 : Option U32}
      {q' : Whole.State} {drops left : List StackBoundary.Frame}
      (post : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s s' { qa with owed := left } t k ev address sg4 q')
      (room : RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 qa drops left
        (RingRefuses (hostOf c e4 e6 g4 g6) { qa with held := some k, owed := left } ev)) :
      (.Done : fictionet_core.layer.Arrival
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_packets.Taken) = .Done ∧
        ∃ qa drops left ev q',
          AgedTo t q qa ∧ RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 qa drops left
            (RingRefusesRouted (hostOf c e4 e6 g4 g6) { qa with held := some k, owed := left } ev) ∧
          V4SilentRouted c₀ c e4 e6 r4 r6 g4 g6 s s' { qa with held := some k, owed := left } q' t ev ∧
          ∀ e ∈ q'.reasm, e ∈ q.reasm :=
    ⟨rfl, _, _, _, _, _, aged, room.frame (ringRefusesRouted_arrivalEv4 ..).mp, post.silent atTime before,
      fun _ member => by
      rw [post.reasm_eq, show ({ qa with owed := left } : Whole.State).reasm = q.reasm by rw [aged.same (hostOf c e4 e6 g4 g6)]] at member
      exact (List.mem_filter.mp member).1⟩
  have doneOf {s' : StackDriven.IpState im} {ev : Whole.Ev} {address : TakenAddress} {sg4 : Option U32}
      {q' : Whole.State} {drops left : List StackBoundary.Frame} :=
    @agedOf q (.inl rfl) hinv s' ev address sg4 q' drops left
  let sl := ss.val[atIdx.val]'hvl
  let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
  let c1280 : Config := { c with mtu := 1280#usize }
  have hok1280 : ConfigOk c1280 e4 e6 g4 g6 := hinv.cfgOk.at1280
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hvl0, hslot⟩ := reasm_slot_spec mem s.reasm atIdx hreasm.wf hat ss hss
  have hsl0 : ss.val[atIdx.val]'hvl0 = sl := rfl
  rw [hsl0] at hslot
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 _; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl1, unit, backU, hmut_post⟩ := reasm_unit_mut_spec mem s.reasm atIdx hreasm.wf hat hnf_sl ss bs hss hbs
  have hu_val := hmut_post.val_eq; have hu_len := hmut_post.len_eq
  have hsl1 : ss.val[atIdx.val]'hvl1 = sl := rfl
  rw [hsl1] at hu_val hu_len
  simp only [show sl.total ≠ reasm.UNKNOWN from htot_ne, ↓reduceIte] at hu_val hu_len
  have hk_v4 : ∃ sv dv pr i, k = .v4 sv dv pr i := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv4] at hk; exact ⟨_, _, _, _, hk⟩
  have hG := hmatch.gathering hgath
  have hecn_fold : sl.ecn.val = List.foldl (fun acc c => acc ||| 2 ^ c) 0 (r.fragments.map Fragment.ecn) := hG.ecn_eq
  have hecn_nmix : sl.ecn.val &&& 9 ≠ 9 := hG.ecn_no_mix
  obtain ⟨_, _, hlg_eq, hv4_m⟩ := hG.zero_kept z hfin.2.2
  rw [hv4] at hv4_m
  obtain ⟨hsh_w, h20, h60, _, _, _, _, _, _, _, _, _, _, _, _, hecn_first⟩ := hv4_m
  change 20 ≤ sl.head.val at h20; change sl.head.val ≤ 60 at h60
  have hwf_s := hreasm.wf
  obtain ⟨ss0, bs0, hsl0⟩ := hwf_s.memSlices
  have hss0 := hsl0.slots_ref; have hbs0 := hsl0.memory_ref
  rw [hss, Result.ok.injEq] at hss0; subst hss0; rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq; have hh := (hsl0.held_iff atIdx.val hat).mpr heq.symm
    change sl.phase = .Held at hh; rw [hgath] at hh; cases hh
  obtain ⟨_, hact_qr, hqr_act⟩ := hreasm.matchSlices ss bs hss hbs
  have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hreasm.pairwise k
  have hnot_in_rest : ∀ q0, (k, q0) ∉ qrRest := by
    intro q0 hm; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 rfl
  have htot_le : sl.total.val ≤ s.reasm.data_max.val := by
    rcases (hsl0.slot_wf atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
      with unknown | ⟨_, fits⟩
    · exact absurd unknown htot_ne
    · exact fits
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) (Nat.le_of_add_right_le hsl0.memory_fit)
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simpa [Slice.length] using (show _ ≤ bs.length by omega)
  have hunit_app : wire unit.val = z.header ++ body := by
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val (by omega) hlen_bs,
      wire_append, hsh_w]
  have hzh_len : z.header.length = sl.head.val := by
    have := congrArg List.length hsh_w; rw [wire_length] at this
    unfold slotHeadBytes at this; rw [List.slice_length] at this
    change min (bs.val.length - (slotBase s.reasm.data_max.val atIdx.val + 128 - sl.head.val))
      (slotBase s.reasm.data_max.val atIdx.val + 128 - (slotBase s.reasm.data_max.val atIdx.val + 128 - sl.head.val)) = z.header.length at this
    omega
  have hbody_len : body.length = sl.total.val := hreasm_body.1
  by_cases hwire_len : z.header.length + sl.total.val ≤ 65535
  swap
  · -- Longer than Total Length can say: `v4.reassembled` frees the slot, and the rule drops the reassembly.
    obtain ⟨r1, run, table, count, dataMax, holding⟩ := v4_reassembled_long hreasm now hat hss hbs hvl hgath hmatch
      htot_ne (show 65535 < sl.head.val + sl.total.val by omega)
    have hh1 : r1.holding = r1.count := by rw [holding, count]; exact hinv.holdNone
    have reason (q0 : Whole.State) (same : q0.reassembly_data4 = q.reassembly_data4) :
        Nonempty (Reasm4DropReason (hostOf c e4 e6 g4 g6) q0 r) := by
      refine ⟨.finished { length := sl.total.val, zero := z, finished := hfin, reason := .inl fun fits => ?_ }⟩
      unfold FitsReassembly4 at fits
      rw [same, hinv.reassemblyData4] at fits
      exact hwire_len fits.2
    exact ⟨.Done, { s with reasm := r1 }, {
      run := run, limit_last := rfl, now_kept := rfl
      outcome := Or.inr (doneOf ({
        not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := fun _ h => by cases h
        address_ok := .inl rfl, quiet := rfl, other := rfl
        step := by
          rw [hostConfigTaking_none]
          exact takenStep_of_step <| IpLayerRuns.step_dropReasm4_held hinv.heldNone (StepDropReasm4Facts.step_of hmem hk_v4 (reason q rfl)
            (by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]))
        below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inl ⟨rfl, rfl, rfl⟩
        inv := hinv.with_reasm_eq r1 qrRest table count dataMax (by rw [hh1, count, ← hinv.holdNone])
          (fun k0 r0 hm => hinv.sound k0 r0 (List.mem_filter.mp hm).1)
          (fun a b c d r0 hm => hinv.v4Live a b c d r0 (List.mem_filter.mp hm).1)
          ((IpLayerQueue.taken_fewer hpw_rest fun _ inside => (List.mem_filter.mp inside).1).trans hinv.waits)
        ids := .still rfl, no_stale := id, sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl, paths_eq := rfl } : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s { s with reasm := r1 } q t k
                (.dropReasm4 k) {} none { q with reasm := qrRest })
        (.nil fun refused : RingRefuses _ _ (.dropReasm4 k) => refused ⟨_, StepDropReasm4Facts.step_of hmem hk_v4 (reason _ rfl) rfl⟩)) }⟩
  obtain ⟨b1, hb1, hb1v⟩ := slice_idx_ok unit 1#usize 1 rfl (by omega)
  have hfirst_in : b1.val % 4 ∈ r.fragments.map Fragment.ecn := by
    have hba1 : byteAt z.header 1 = b1.val := by
      have h1 : byteAt (wire unit.val) 1 = b1.val := by
        rw [hb1v]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 1 < unit.val.length by show 1 < unit.length; omega)]
      rw [← h1, hunit_app]; unfold byteAt; rw [List.getElem?_append_left (by omega)]
    rw [← hba1]; exact hecn_first
  obtain ⟨ecn, hecn_op, hecn_rfc⟩ := ecn_rfc (r.fragments.map Fragment.ecn) sl.ecn b1 hecn_fold hfirst_in (by
    intro ⟨h0, h3⟩
    have hbit0 : sl.ecn.val.testBit 0 = true := by rw [hecn_fold, testBit_fold]; simp [h0]
    have hbit3 : sl.ecn.val.testBit 3 = true := by rw [hecn_fold, testBit_fold]; simp [h3]
    have h9 : sl.ecn.val &&& 9 = 9 := by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
      match j with
      | 0 => simp [hbit0]
      | 1 => simp [show (9 : Nat).testBit 1 = false by decide]
      | 2 => simp [show (9 : Nat).testBit 2 = false by decide]
      | 3 => simp [hbit3]
      | j + 4 =>
        have hlt : 9 < 2 ^ (j + 4) := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ j + 4 by omega); omega
        simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
    exact hecn_nmix h9)
  obtain ⟨unit1, hrejoin⟩ := ipv4_rejoin_eq_reassembledEcn4 unit sl.head ecn z.header body
    hunit_app hzh_len h20 h60 (by omega) hecn_rfc.1
  have hfull_eq := hrejoin.bytes; rw [hbody_len] at hfull_eq
  have hdata : payload4 (wire unit1.val) = body := by
    obtain ⟨size, octets⟩ := reassembledEcn4_octets (h := z.header) (by omega) body.length ecn.val
    have ihl : v4Ihl (wire unit1.val) * 4 = z.header.length := by
      rw [← (hG.zero_source_route hv4 z hfin.2.2).1]
      unfold v4HeaderLen v4Ihl byteAt
      rw [hrejoin.bytes, List.getElem?_append_left (by omega), octets 0 (.inl rfl)]
    have total := congrArg List.length hrejoin.bytes
    rw [wire_length, List.length_append, size] at total
    change unit1.length = _ at total
    unfold payload4 slice
    rw [ihl, hrejoin.total_len, hrejoin.bytes, List.drop_left' size, List.take_of_length_le (by omega)]
  have hfit_lim : FitsReassembly4 (hostOf c e4 e6 g4 g6) q.reassembly_data4 z.header.length sl.total.val := by
    unfold FitsReassembly4; rw [hinv.reassemblyData4]; exact ⟨htot_le, hwire_len⟩
  let r_mut := backU unit1
  obtain ⟨hwf_m, hslots_m, hcnt_m, hdm_m, hhold_m, _, hunit_m, bs_m, hbs_m, hbs_ml, _, hother_m⟩ :=
    hmut_post.write_back unit1 hrejoin.length_eq
  obtain ⟨cM, e4M, judged⟩ := acceptedAs4_exists (c := c) (e4 := e4) s.host (wire unit1.val)
  have hostM := judged.host_eq hinv
  have hfitM : FitsReassembly4 (hostOf cM e4M e6 g4 g6) q.reassembly_data4 z.header.length sl.total.val := by
    unfold FitsReassembly4; rw [hinv.reassemblyData4]; exact ⟨htot_le, hwire_len⟩
  obtain ⟨ou, hheld_op, hheld_post⟩ := v4_held_accepted_spec hinv sl.cast unit1 hrejoin.whole judged
  have hprefix := IpEffect.reassembled_eq mem s now atIdx hslot hmut_post.ok_eq hb1 hecn_op hrejoin.run
    (r_mut := r_mut) rfl hunit_m hheld_op
  have hother_match : ∀ ss1 bs1,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_mut.slots = ok ss1 →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_mut.memory = ok bs1 →
      (∀ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).phase ≠ .Free ∧ keyOf (ss1.val[atIdx.val]'h).key = k) ∧
      (∀ (i : Nat), i < r_mut.count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
        (ss1.val[i]'hilen).phase.isActive = true →
          ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
            SlotMatches rCfg r_mut.data_max.val bs1 i (ss1.val[i]'hilen) (keyOf (ss1.val[i]'hilen).key) q0) ∧
      (∀ k0 q0, (k0, q0) ∈ qrRest →
        ∃ (i : Nat), i < r_mut.count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
          (ss1.val[i]'hilen).phase.isActive = true ∧
          SlotMatches rCfg r_mut.data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
    intro ss1 bs1 hss1 hbs1
    rw [hslots_m, hss, Result.ok.injEq] at hss1; subst hss1
    rw [hbs_m, Result.ok.injEq] at hbs1; subst hbs1
    refine ⟨fun _ => ⟨(by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc), hmatch.keyEq.symm⟩, ?_, ?_⟩
    · intro i hi hilen hne hact; rw [hcnt_m] at hi
      obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
      have hkne : keyOf (ss.val[i]'hilen).key ≠ k := fun heq =>
        hsl0.keys_distinct i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl)
          (keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq))
      refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
      rw [hdm_m]
      have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
        have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi)
            (Nat.le_of_add_right_le this)
      exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
    · intro k0 q0 hm0; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
      obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
      have hne : i ≠ atIdx.val := fun heq => hm0.2 (by subst heq; exact hmt0.keyEq.trans hmatch.keyEq.symm)
      refine ⟨i, by rw [hcnt_m]; exact hi, hilen, hne, hact, ?_⟩
      rw [hdm_m]
      have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
        have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi)
            (Nat.le_of_add_right_le this)
      exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
  cases ou with
  | some u =>
    have hdat4_u1 : datagram4 (wire unit1.val) = wire unit1.val := by
      unfold datagram4; have hwl : (wire unit1.val).length = unit1.length := by simp [Slice.length]
      rw [hrejoin.total_len, ← hwl, List.take_length]
    obtain ⟨r1, hhold_post⟩ := reasm_hold_other_spec mem rCfg r_mut qrRest atIdx k hwf_m
      (by rw [hcnt_m]; exact hat) (by rw [hhold_m]; exact hhold_ne) hnot_in_rest hpw_rest
      (fun ss1 hss1 => by
        rw [hslots_m, hss, Result.ok.injEq] at hss1; subst hss1
        rw [hcnt_m]; exact (hreasm.turnOrder ss hss).of_filter _)
      hother_match
    have hrun : v4.reassembled mem s now atIdx = ok (.Held, { s with reasm := r1 }) := by
      rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, hhold_post.ok_eq, bind_ok]
    have hunit1_r1 : reasm.Reassembly.unit mem r1 atIdx = ok unit1 := by
      have := hhold_post.held_eq.trans hunit_m
      have hhi_eq : r1.holding = atIdx := hhold_post.held_inv.holdingEq
      have hge1 : ¬ (atIdx ≥ r1.count) := by rw [hhold_post.count_eq, hcnt_m]; scalar_tac
      unfold reasm.Reassembly.held at this; simp only [hhi_eq, hge1, ↓reduceIte] at this; exact this
    have hslot_v4 : ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ∃ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).key.version = .V4 ∧ (ss1.val[atIdx.val]'h).cast = sl.cast := by
      intro ss1 hss1
      obtain ⟨ss1', _, hsl1'⟩ := hhold_post.held_inv.wf.memSlices
      have hs1' := hsl1'.slots_ref; rw [hss1, Result.ok.injEq] at hs1'; subst ss1'
      have hvl_r1 : atIdx.val < ss1.val.length := by
        have := hsl1'.count_le; simp only [Slice.length] at this; rw [hhold_post.count_eq, hcnt_m] at this; omega
      obtain ⟨hk_eq, hc_eq⟩ := hhold_post.slot_kept ss ss1 (by rw [hslots_m]; exact hss) hss1 hvl hvl_r1
      exact ⟨hvl_r1, by rw [hk_eq]; exact hv4, hc_eq⟩
    exact ⟨.Held, { s with reasm := r1 }, {
      run := hrun, limit_last := rfl, now_kept := rfl
      outcome := Or.inl ⟨rfl, ⟨{
        rCfg := rCfg, idx := atIdx, k := k
        r := r, n := sl.total.val, z := z, body := body
        code := ecn.val, cast := sl.cast, unit := unit1, u := u, heldInv := hhold_post.held_inv
        idxLt := by rw [hhold_post.count_eq, hcnt_m]; exact hat
        holdingEq := hhold_post.held_inv.holdingEq, slotV4 := hslot_v4, unitOk := hunit1_r1, heldOk := hheld_op, cM := cM, e4M := e4M, judged := judged
        memQ := hmem, heldEq := rfl, kV4 := hk_v4, finished := hfin, fitLimit := hfit_lim
        reasmBody := hreasm_body, reasmEcn := hecn_rfc, fullEq := hfull_eq, linkEq := hlg_eq.symm
        whole := hrejoin.whole
        outcome := hheld_post.handed_up.imp id fun hi => ⟨hi.protocol_icmp, hi.accepted, hi.error⟩
        transportEq := fun pr dg heq => by obtain ⟨hp, hl⟩ := hheld_post.datagram pr dg heq; exact ⟨hp.trans hdat4_u1, hl⟩
        invAfterRelease := fun r' hr' hc' hd' hh' => by
          have hq0 : ({ q with reasm := qrRest, held := none } : Whole.State) = { q with reasm := qrRest } := by
            have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]
          rw [hq0]
          have hc_eq : r'.count = s.reasm.count := hc'.trans (hhold_post.count_eq.trans hcnt_m)
          exact hinv.with_reasm_eq r' qrRest hr' hc_eq
            (hd'.trans (hhold_post.data_max_eq.trans hdm_m))
            (by rw [hh', hc_eq, ← hinv.holdNone])
            (fun k0 r0 hm => hinv.sound k0 r0 (List.mem_filter.mp hm).1)
            (fun a b c d r0 hm => hinv.v4Live a b c d r0 (List.mem_filter.mp hm).1)
            ((IpLayerQueue.taken_fewer hpw_rest fun _ inside => (List.mem_filter.mp inside).1).trans hinv.waits) }⟩, rfl, rfl⟩ }⟩
  | none =>
    obtain ⟨ss', bs'0, hsl'⟩ := hwf_m.memSlices
    have hss'_eq : ss' = ss := Result.ok_injective (hsl'.slots_ref.symm.trans (by rw [hslots_m]; exact hss))
    have hbs'_eq : bs'0 = bs_m := Result.ok_injective (hsl'.memory_ref.symm.trans hbs_m)
    subst ss'; subst bs'0
    have hmatch_m := hother_match ss bs_m (by rw [hslots_m]; exact hss) hbs_m
    obtain ⟨r1, hfree_post⟩ := reasm_free_other_spec mem rCfg r_mut qrRest atIdx hwf_m.laws
      hwf_m.dataMaxBound hwf_m.dataMaxAligned hwf_m.holdingBound (by rw [hcnt_m]; exact hat)
      (by rw [hhold_m]; exact hhold_ne) hpw_rest
      ⟨ss, bs_m, by rw [hslots_m]; exact hss, hbs_m, hsl'.count_le, hsl'.memory_fit, hsl'.slot_wf,
        fun i hi _ => hsl'.held_iff i hi, hsl'.keys_distinct, hsl'.turns_valid, hmatch_m.2.1, hmatch_m.2.2,
        by rw [hcnt_m]; exact (hreasm.turnOrder ss hss).of_filter _⟩
    have hc1 : r1.count = s.reasm.count := hfree_post.count_eq.trans hcnt_m
    have hd1 : r1.data_max = s.reasm.data_max := hfree_post.data_max_eq.trans hdm_m
    have hh1 : r1.holding = r1.count := by rw [hfree_post.holding_eq, hhold_m, hc1]; exact hinv.holdNone
    have dropped {q0 : Whole.State} (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q0) (same : q0.reasm = q.reasm) :
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q0 with reasm := qrRest } :=
      inv.with_reasm_eq r1 qrRest hfree_post.inv hc1 hd1
        (by rw [hh1, hc1, ← hinv.holdNone])
        (fun k0 r0 hm => hinv.sound k0 r0 (List.mem_filter.mp hm).1)
        (fun a b c d r0 hm => hinv.v4Live a b c d r0 (List.mem_filter.mp hm).1)
        ((IpLayerQueue.taken_fewer hpw_rest fun _ inside => same ▸ (List.mem_filter.mp inside).1).trans inv.waits)
    have hinv_drop := dropped hinv rfl
    have hfree := hfree_post.ok_eq
    have hcomp4_none : ¬ Accepted4 (hostOf cM e4M e6 g4 g6) (wire unit1.val) (castOf sl.cast) →
        v4.reassembled mem s now atIdx = ok (.Done, { s with host := s.host, reasm := r1 }) →
        ∃ a s', V4ReassembledRoutedPost c₀ c e4 e6 r4 r6 g4 g6 s q now t atIdx k a s' := fun hnaM hrun => by
      have hna : ¬ Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) := fun plain => hnaM (by
        rw [hostM]; exact ⟨plain.1, plain.2.1, addressed4_wider plain.2.2.1, plain.2.2.2⟩)
      have hstep_n : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.completeReasm4 k (wire unit1.val) (castOf sl.cast) .none) { q with reasm := qrRest } :=
        StepCompleteReasm4Facts.step {
          r := r, n := sl.total.val, z := z, body := body, code := ecn.val, mem := hmem, key_v4 := hk_v4
          finished := hfin, fits := hfit_lim, reassembles := hreasm_body, ecn := hecn_rfc, full_eq := hfull_eq
          link_group := hlg_eq.symm, recv := fun h => hna h.1
          not_accepted_icmp := fun h => hna h.2
          state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn] }
      exact ⟨.Done, { s with reasm := r1 }, {
        run := hrun, limit_last := rfl, now_kept := rfl
        outcome := Or.inr (doneOf ({
          not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := fun _ h => by cases h
          address_ok := .inl rfl, quiet := rfl, other := rfl
          step := by rw [hostConfigTaking_none]; exact takenStep_of_step (IpLayerRuns.step_completeReasm4_held hinv.heldNone hstep_n)
          below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inl ⟨rfl, rfl, rfl⟩
          ids := .still rfl, inv := hinv_drop, no_stale := id, sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl, paths_eq := rfl } : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s { s with reasm := r1 } q t k
                  (.completeReasm4 k (wire unit1.val) (castOf sl.cast) .none) {} none { q with reasm := qrRest }) .nil) }⟩
    have hcomp4_icmp : ∀ act, v4Protocol (wire unit1.val) = 1 →
        Accepted4 (hostOf cM e4M e6 g4 g6) (wire unit1.val) (castOf sl.cast) →
        RecvIcmp4 (hostOf cM e4M e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none →
        Answer4 (hostOf cM e4M e6 g4 g6) ipChoices t q.paths q.pmtu4 (emtu4Of (hostOf cM e4M e6 g4 g6) q.reassembly_data4 - 20) (wire unit1.val) (castOf sl.cast) act [] q.paths →
        v4.reassembled mem s now atIdx = ok (.Done, { s with host := s.host, reasm := r1 }) →
        ∃ a s', V4ReassembledRoutedPost c₀ c e4 e6 r4 r6 g4 g6 s q now t atIdx k a s' := fun act hp1v hacc1 hri_none hans hrun => by
      rw [hostM] at hacc1 hri_none hans hfitM
      have hstep_ic : Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) (asTaken4 s.host (wire unit1.val))) ipChoices q
          (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act []) { q with reasm := qrRest } :=
        StepCompleteReasmIcmp4Facts.step {
          r := r, n := sl.total.val, z := z, body := body, code := ecn.val, mem := hmem, key_v4 := hk_v4
          finished := hfin, fits := hfitM, reassembles := hreasm_body, ecn := hecn_rfc, full_eq := hfull_eq
          link_group := hlg_eq.symm, icmp_protocol := hp1v, accepted := hacc1, recv_icmp := hri_none
          paths := q.paths, owed' := q.owed, answer := answer4_loopback.mp hans, rerouted := IpLayerRedirect.rerouted_refl _ _ _
          state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn, RfcFormIpReading.ipHostChoices] }
      exact ⟨.Done, { s with reasm := r1 }, {
        run := hrun, limit_last := rfl, now_kept := rfl
        outcome := Or.inr (doneOf ({
          not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := fun _ h => by cases h
          address_ok := .inr ⟨wire unit1.val, .inl rfl⟩, quiet := rfl, other := rfl
          step := IpLayerRuns.step_completeReasmIcmp4_held hinv.heldNone hstep_ic
          below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inr rfl
          ids := .still rfl, inv := hinv_drop, no_stale := id, sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl, paths_eq := rfl } : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s { s with reasm := r1 } q t k
                  (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act []) (asTaken4 s.host (wire unit1.val)) none { q with reasm := qrRest }) .nil) }⟩
    obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec unit1)
    cases ot with
    | none =>
      exact hcomp4_none (fun hacc => htaken ⟨hacc.1, hacc.2.2.2⟩)
        (by rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hot, bind_ok, r_mut, hfree])
    | some h1 =>
      have htk1 : TakenPost _ _ := htaken
      have hwf1 := htk1.well_formed; have hclean1 := htk1.clean; have hmean1_ex := htk1.meaning
      have hhl1 := htk1.header_len_eq; have htl1 := htk1.total_len_eq
      have hpr1 := htk1.protocol_eq; have hsrc1 := htk1.source_eq; have hdst1 := htk1.destination_eq
      have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
      by_cases hp1 : h1.protocol = 1#u8
      · have hp1v : v4Protocol (wire unit1.val) = 1 := by rw [← hpr1, hp1]; rfl
        obtain ⟨ac, hac, hac_acq, hne_not, hours, hbc1, hmc1⟩ :=
          judged.class_ hinv hwf1.1 sl.cast h1.source h1.destination hsrc1 hdst1
        change v4.Host.addressed4 mem s.host h1.source h1.destination sl.cast = ok ac at hac
        by_cases hac_not : ac = .Not
        · exact hcomp4_none (fun hacc => hne_not.mpr hacc.2.2.1 hac_not) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hot, bind_ok, hicmp_n, hp1, hac, hac_not, IpEffect.castNot, r_mut, hfree])
        · have haddr1 : Addressed4 (hostOf cM e4M e6 g4 g6) (wire unit1.val) (castOf sl.cast) :=
            hne_not.mp hac_not
          have hacc1 : Accepted4 (hostOf cM e4M e6 g4 g6) (wire unit1.val) (castOf sl.cast) := ⟨hwf1, hrejoin.whole, haddr1, hclean1⟩
          have hhl_tl1 : h1.header_len.val ≤ h1.total_len.val := by rw [hhl1, htl1]; exact hwf1.fields.header_le_total
          have htl_le1 : h1.total_len.val ≤ unit1.length := by have := hwf1.fields.total_le_len; rw [wire_length] at this; rw [htl1]; exact this
          obtain ⟨msg, hmsg_op, hmsg_eq, hmsg_len⟩ := ok_of_spec (show
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) unit1
                { start := h1.header_len, «end» := h1.total_len } ⦃ sl0 =>
                sl0.val = unit1.val.slice h1.header_len.val h1.total_len.val ∧
                sl0.length = h1.total_len.val - h1.header_len.val ⦄ by
            step as ⟨sl0, h1s, h2s⟩; exact ⟨h1s, h2s⟩)
          have hmsg_w : wire msg.val = payload4 (wire unit1.val) := by
            rw [hmsg_eq, hhl1, htl1]; unfold payload4 slice v4HeaderLen; simp only [List.slice, wire_take, wire_drop]
          have hmsg_wlen : (payload4 (wire unit1.val)).length = msg.length := by rw [← hmsg_w, wire_length]
          obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
          have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire unit1.val)) := by rw [← hmsg_w]; exact hcsum_iff
          have hmatch_not : IpEffect.castNot ac = ok false := by cases ac <;> first | exact absurd rfl hac_not | rfl
          by_cases hok_mc : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = false
          · have hnia : ¬ IcmpAccepted4 (hostOf cM e4M e6 g4 g6) (wire unit1.val) (castOf sl.cast) := by
              intro hia; obtain ⟨hcv, h8, _⟩ := hia.2.2 none; unfold control4 at hcv h8; rw [hmsg_wlen] at h8
              have hge8 : Slice.len msg >= 8#usize := by show 8 ≤ msg.length; omega
              have hcs0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
              simp [hge8, hcs0] at hok_mc
            exact hcomp4_icmp .discard hp1v hacc1 (fun h => hnia h.1)
              ⟨fun h => absurd h hnia, fun _ => ⟨rfl, rfl, rfl⟩⟩ (by
                rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                  hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc, r_mut, hfree])
          · have hok_mc_t : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = true := Bool.eq_true_of_not_eq_false hok_mc
            have hok_p := hok_mc_t; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_p
            have h8m : 8 ≤ msg.length := hok_p.1
            have h8 : 8 ≤ (payload4 (wire unit1.val)).length := by omega
            have hcv : ChecksumVerifies (payload4 (wire unit1.val)) := hcsum_cv.mp (by rw [hok_p.2]; rfl)
            obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
            have hbt0 : byteAt (payload4 (wire unit1.val)) 0 = kind.val := by
              rw [← hmsg_w, hkind_eq]; unfold byteAt wire
              simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
            obtain ⟨d_m, hdm, hdm_pay⟩ := hmean1_ex
            by_cases hcond8 : (kind = 8#u8) ∧ ac = .Ours
            · obtain ⟨hk8, hac_ours⟩ := hcond8
              have ht8 : byteAt (payload4 (wire unit1.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
              obtain ⟨_, hloc_d, _⟩ := hours.mp hac_ours
              obtain ⟨i7, i8, i10, i11, hi7, hi8, hi10, hi11, hmean_echo⟩ := echo_request (message := msg)
                (by rw [hmsg_w]; exact h8) (by rw [hmsg_w]; exact ht8)
              rw [hmsg_w] at hmean_echo
              let idU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i7, i8])
              let sqU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i10, i11])
              obtain ⟨headerLen, headerAllowed⟩ := hG.zero_source_route hv4 z hfin.2.2
              have hsr_ok : SourceRouteAllowed4 ipChoices (wire unit1.val) := by
                change (options4 (wire unit1.val)).any sourceRoute = false
                rw [hrejoin.options_eq, hunit_app, options4_header_append _ _ (by omega) headerLen]
                exact headerAllowed
              -- The reply is sized by the path estimates that hold now.
              obtain ⟨keep4, keep6, aged, ages, agedInv, shape⟩ := hinv.routed.age hinv.agedLe le_rfl
              obtain ⟨p4, pp, shape⟩ : ∃ p4 pp, aged = { q with
                  pmtu4 := p4, paths := { q.paths with paths := pp }, aged := s.host.now.val } := ⟨_, _, shape⟩
              let qa : Whole.State := { q with
                pmtu4 := p4, paths := { q.paths with paths := pp }, aged := s.host.now.val }
              obtain rfl : aged = qa := shape
              have hinvA : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s qa := .of_routed agedInv hinv.held_assigned
              have agedTo : AgedTo t q qa := .inr ⟨keep4, keep6, atTime ▸ ages⟩
              have request : EchoAsked (hostConfigTaking (hostOf c e4 e6 g4 g6) (takenFor4 s.host (wire unit1.val))) e4
                  (wire unit1.val) (castOf sl.cast) h1 { identifier := idU, sequence := sqU } := by
                rw [hostM] at haddr1
                have own : (hostView c e4 e6 r4 r6 s.host).holds4 h1.destination = true ∨
                    ((hostView c e4 e6 r4 r6 s.host).arrivesFor4 h1.source h1.destination).v4 = some h1.destination := by
                  rw [← hinv.takenFor4_eq hsrc1 hdst1]
                  cases judged with
                  | configured _ =>
                    obtain ⟨cidr, inside, value⟩ := hloc_d
                    exact .inl (List.any_eq_true.mpr ⟨cidr, inside, decide_eq_true (UScalar.eq_of_val_eq value)⟩)
                  | taken d named =>
                    obtain rfl : d = h1.destination := (takenFor4_named.2.2 d named).1.trans (word4_of hdst1)
                    exact .inr named
                refine ⟨hwf1, hrejoin.whole, hclean1, haddr1, hsr_ok, hp1v, hhl1, htl1, hsrc1, hdst1, ⟨d_m, hdm, hdm_pay⟩,
                  h8, hcv, ht8, ⟨_, hmean_echo⟩, ?_, hinv.routed.single4 own⟩
                rw [hinv.takenFor4_eq hsrc1 hdst1]
                exact (IpAdmissionView.taking_local4 (hostView c e4 e6 r4 r6 s.host) e6 g4 g6 _ _ _).mpr own
              have short : 20 + msg.length ≤ s.reasm.data_max.val + 40 ∧ 20 + msg.length ≤ z.header.length + sl.total.val + 48 := by
                rw [← hmsg_wlen, hdata, hbody_len]; omega
              obtain ⟨host, drops, left, ran, same, room, replied⟩ := (dropped hinvA rfl).routed.replies4 (UScalar.eq_of_val_eq clock)
                hns rfl (hinv.takenFor4_eq hsrc1 hdst1) request hmsg_wlen (by rw [hd1]; exact short.1) short.2 t
              have run : v4.reassembled mem s now atIdx = ok (.Done, { s with host, reasm := r1 }) := by
                rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                  hot, bind_ok, hicmp_n, hp1, hac, hmsg_op, hcsum_op, hok_mc_t, hkind_op, hac_ours,
                  IpEffect.castNot, IpEffect.castOurs, hk8, decide_true, Bool.and_self,
                  hi7, hi8, hi10, hi11, lift, r_mut, hfree]
                rw [ran, bind_ok]
              have limit_last : host.limit.last = s.host.limit.last := by rw [same]
              have now_kept : host.now = s.host.now := by rw [same]
              have redirect : redirOf host = redirOf s.host := by rw [same]; rfl
              cases replied with
              | full full inv ids =>
                have hqueue : Reasm4IcmpQueueFull (hostOf c e4 e6 g4 g6) { qa with owed := left } r sl.total.val z :=
                  { body := body, code := ecn.val, queue_full := full, fits := hfit_lim,
                    reassembles := hreasm_body, ecn := hecn_rfc, icmp_protocol := by rw [← hfull_eq]; exact hp1v
                    echo := by rw [← hfull_eq]; exact ht8 }
                have hstep_b : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { qa with owed := left } (.dropReasm4 k)
                    { qa with reasm := qrRest, owed := left } :=
                  StepDropReasm4Facts.step_of (r := r) (mem := hmem) (key_v4 := hk_v4)
                    (reason := ⟨.finished { length := sl.total.val, zero := z, finished := hfin, reason := Or.inr ⟨hqueue⟩ }⟩)
                    (state_eq := by simp [qrRest, qa, hinv.heldNone])
                exact ⟨.Done, { s with host, reasm := r1 }, {
                  run, limit_last, now_kept
                  outcome := Or.inr (agedOf agedTo hinvA ({
                    not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := fun _ h => by cases h
                    address_ok := .inl rfl, quiet := rfl, other := rfl
                    step := by rw [hostConfigTaking_none]; exact takenStep_of_step (IpLayerRuns.step_dropReasm4_held hinv.heldNone hstep_b)
                    below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inl ⟨rfl, rfl, rfl⟩
                    ids := by rw [ids]; exact .still rfl
                    inv := .of_routed inv (by rw [same]; exact hinv.held_assigned), no_stale := fun h => by rw [redirect]; exact h
                    sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl, paths_eq := rfl } : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s { s with host, reasm := r1 }
                  { qa with owed := left } t k
                  (.dropReasm4 k) {} none { qa with reasm := qrRest, owed := left }) (room.frame fun _ => full)) }⟩
              | @refused no asks inv ids =>
                have lost : Loses (hostOf c e4 e6 g4 g6) ipChoices { qa with owed := left, held := some k } no (.completed k)
                    { qa with owed := left, reasm := qrRest, refused := qa.refused ++ [no] } :=
                  ⟨.inl (StepDropReasm4Facts.step_of (r := r) hmem hk_v4 ⟨.finished { length := sl.total.val, zero := z, finished := hfin, reason := .inr ⟨{
                      body, code := ecn.val, queue_full := Nat.min_le_right _ _, fits := hfit_lim, reassembles := hreasm_body, ecn := hecn_rfc
                      icmp_protocol := by rw [← hfull_eq]; exact hp1v
                      echo := by rw [← hfull_eq]; exact ht8 }⟩ }⟩ (by simp [State.full, qrRest, qa, hinv.heldNone])),
                    rfl, ⟨r, _, z, hmem, hfin, asks⟩, rfl⟩
                exact ⟨.Done, { s with host, reasm := r1 }, {
                  run, limit_last, now_kept
                  outcome := Or.inr (agedOf agedTo hinvA ({
                    not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := fun _ h => by cases h
                    address_ok := .inl rfl, quiet := rfl, other := rfl
                    due := ⟨by obtain ⟨_, _, _, _, is⟩ := hk_v4; rw [is], r, _, z, body, _, hmem, hfin, hreasm_body, hecn_rfc,
                      by rw [← hfull_eq]; exact hp1v, by rw [hdata] at ht8; exact ht8⟩
                    step := by rw [hostConfigTaking_none]; exact lost
                    below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inl ⟨rfl, rfl, rfl⟩
                    ids := by rw [ids]; exact .still rfl
                    inv := .of_routed inv (by rw [same]; exact hinv.held_assigned), no_stale := fun h => by rw [redirect]; exact h
                    sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl, paths_eq := rfl } : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s { s with host, reasm := r1 }
                    { qa with owed := left } t k (.refused (.completed k) _) {} none _) (room.frame False.elim)) }⟩
              | @answered act owe hans ids inv hops =>
                let sg4 := selectRoute4 r4 h1.source s.host.now
                let wide := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
                  (takenFor4 s.host (wire unit1.val))
                have hrok : ∀ gw, sg4 = some gw → ∃ dst4,
                    LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some gw.bv) := fun gw chosen => by
                  have longest := selectRoute4_longest r4 h1.source s.host.now
                  rw [show selectRoute4 r4 h1.source s.host.now = some gw from chosen] at longest
                  exact ⟨_, longest⟩
                have haccW : Accepted4 wide (wire unit1.val) (castOf sl.cast) := by
                  rw [hostM] at hacc1; exact hacc1
                have hri_none : RecvIcmp4 wide (wire unit1.val) (castOf sl.cast) .none := by
                  refine RecvIcmp4QuotedFields.none_of fun hquoted => ?_
                  have heq4 := hquoted.error_quote; rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
                have hfitM_ : FitsReassembly4 wide qa.reassembly_data4 z.header.length sl.total.val := by
                  unfold FitsReassembly4; rw [hinv.reassemblyData4]; exact ⟨htot_le, hwire_len⟩
                have hstep_ic : Whole.Step wide ipChoices { qa with owed := left }
                    (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act owe)
                    { qa with owed := left ++ owe, reasm := qrRest } :=
                  StepCompleteReasmIcmp4Facts.step {
                    r := r, n := sl.total.val, z := z, body := body, code := ecn.val, mem := hmem, key_v4 := hk_v4
                    finished := hfin, fits := hfitM_, reassembles := hreasm_body, ecn := hecn_rfc, full_eq := hfull_eq
                    link_group := hlg_eq.symm, icmp_protocol := hp1v, accepted := haccW, recv_icmp := hri_none
                    paths := qa.paths, owed' := left, answer := hans, rerouted := IpLayerRedirect.rerouted_refl _ _ _
                    state_eq := by simp [qrRest, qa, hinv.heldNone, RfcFormIpReading.ipHostChoices] }
                exact ⟨.Done, { s with host := host, reasm := r1 }, {
                  run, limit_last, now_kept
                  outcome := Or.inr (agedOf agedTo hinvA ({
                      not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := hrok
                      address_ok := .inr ⟨wire unit1.val, .inr rfl⟩, quiet := rfl, other := rfl, routed := hops
                      first := match owe with
                        | [] => trivial
                        | _ :: _ => ⟨by rw [ht8]; decide, r, hmem, by
                            rw [hdata]
                            refine inOrder.first_block (by rw [← hbody_len, ← hdata]; exact h8) fun f mem => ?_
                            obtain ⟨aligned, start, _, _, last⟩ := hG.fragments_ok f mem
                            exact ⟨aligned, start, fun final => Option.some.inj ((last final).symm.trans hfin.1)⟩⟩
                      step := by exact IpLayerRuns.step_completeReasmIcmp4_held hinv.heldNone hstep_ic
                      below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inr rfl
                      ids
                      inv := .of_routed inv (by rw [same]; exact hinv.held_assigned), no_stale := fun h => by rw [redirect]; exact h
                      sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl, paths_eq := rfl } : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s { s with host := host, reasm := r1 }
                  { qa with owed := left } t k
                  (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act owe) (takenFor4 s.host (wire unit1.val)) sg4 { qa with owed := left ++ owe, reasm := qrRest })
                    (room.frame False.elim)) }⟩
            · have hb3_eval : IpEffect.castOurs ac = ok (decide (ac = .Ours)) := by cases ac <;> simp [IpEffect.castOurs]
              have hcond8_f : ((kind = 8#u8) && decide (ac = .Ours)) = false :=
                Bool.eq_false_iff.mpr (by simpa using hcond8)
              by_cases hk5 : kind = 5#u8
              · have ht5 : byteAt (payload4 (wire unit1.val)) 0 = 5 := by rw [hbt0, hk5]; rfl
                obtain ⟨h', act, st', owed', sg4, taken, hrr, nowKept, limitKept, idsKept, arrivedIs, askedIs, selected, inv', stale,
                  keeps6, told⟩ := (native_v4_redirect_taking hinv_drop hns
                    (wire unit1.val) hwf1 hrejoin.whole hclean1 hp1v (castOf sl.cast) (asked := asTaken4 s.host (wire unit1.val))
                    rfl (fun none_ => by unfold asTaken4 at none_ ⊢; rw [none_]) (fun d named => takenFor4_sent hinv hinv_drop (.inr rfl) named)
                    (by rw [hostM] at haddr1; exact haddr1)
                    d_m hdm hdm_pay h1.source hsrc1 msg hmsg_w h8m hcv ht5 s.host.now.val s.host.now).event hinv_drop
                have hrun_red : v4.reassembled mem s now atIdx = ok (.Done, { s with host := h', reasm := r1 }) := by
                  change v4.handle_redirect mem s.host h1.source msg = ok h' at hrr
                  rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                    hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
                    hkind_op, hb3_eval, hcond8_f]
                  simp only [hk5, ↓reduceIte, bind_ok, r_mut, hfree]
                  rw [hrr, bind_ok]
                have hri_none : RecvIcmp4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
                    (asTaken4 s.host (wire unit1.val))) (wire unit1.val) (castOf sl.cast) .none := by
                  refine RecvIcmp4QuotedFields.none_of fun hquoted => ?_
                  have heq4 := hquoted.error_quote; rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
                have haccM : Accepted4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
                    (asTaken4 s.host (wire unit1.val))) (wire unit1.val) (castOf sl.cast) ipChoices.timestampOption := by
                  rw [hostM] at hacc1; exact hacc1
                exact ⟨.Done, { s with host := h', reasm := r1 }, {
                  run := hrun_red, limit_last := limitKept, now_kept := nowKept
                  outcome := Or.inr ⟨rfl, q, [], q.owed, .routedRedirect4 t (some k) (wire unit1.val) (castOf sl.cast) act sg4 taken,
                    { q with paths := st', owed := owed', reasm := qrRest }, .inl rfl, .nil, {
                      step := fun st host anyIp addresses routes4 routes6 start => by
                        have hostQ : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
                          rw [← host]; exact IpEvolvedState.hostConfig_of_now (q := st.q) (by rw [start]) (by rw [start]) (by rw [start]) (by rw [start])
                        have all := takenFor4_taking hinv hostQ anyIp addresses routes4 (p := wire unit1.val)
                          (some (wire unit1.val)) fun _ is => ⟨(Option.some.inj is).symm, hwf1.1⟩
                        have taking : st.Taking c₀ s.host.now (asTaken4 s.host (wire unit1.val)) (some (wire unit1.val)) :=
                          ⟨fun a is => by rw [host, ← hostQ]; exact all.v4 a is, fun _ no => (nomatch no),
                            by rw [host, ← hostQ]; exact all.source⟩
                        obtain ⟨answer, moved⟩ := told host anyIp addresses routes4 (by rw [start]) (by rw [start])
                          (by rw [start])
                          (.inr ⟨.inr (.inl rfl), taking⟩)
                        rw [atTime] at answer moved selected
                        unfold IpNativeRoutedStep RoutedOver
                        dsimp only
                        rw [host, askedIs]
                        refine ⟨r, sl.total.val, z, body, ecn.val, st', owed', by rw [start]; exact hmem, hk_v4, hfin,
                          by rw [start]; exact hfit_lim, hreasm_body, hecn_rfc, hfull_eq, hlg_eq.symm, hp1v, haccM, hri_none,
                          fun gw is => (selected gw is).imp fun _ best => longest4_set (routes4 ▸ best), answer, by rw [start]; exact moved, by rw [start]; exact keeps6, ?_⟩
                        rw [start]; simp [qrRest, hinv.heldNone]
                      rule := fun _ _ _ _ start =>
                        ⟨⟨rfl, rfl, fun _ stored _ => stored.joined (by rw [start]; exact hmem) hk_v4 hfin hreasm_body hfull_eq
                          (isRedirect4_of_payload hp1v ht5)⟩, fun _ _ no => nomatch no⟩
                      below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl
                      time_ok := Or.inr rfl, keepsSix := trivial
                      ids := fun _ _ _ => by rw [hostIds_same idsKept nowKept, ← atTime]; exact ⟨le_rfl, rfl, rfl⟩
                      inv := inv', no_stale := fun _ => stale
                      routes6 := keeps6
                      sent4_eq := rfl, errors6_eq := rfl }, fun _ member => (List.mem_filter.mp member).1⟩ }⟩
              · have hrun_oth : v4.reassembled mem s now atIdx = ok (.Done, { s with reasm := r1 }) := by
                  rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                    hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
                    hkind_op, hb3_eval, hcond8_f, hk5, r_mut, hfree]
                have hri_none : RecvIcmp4 (hostOf cM e4M e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none :=
                  (hheld_post.resolve_left (fun hn => hn hacc1)).2
                obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
                  specDest_choice cM e4M e6 g4 g6 (wire unit1.val) hwf1.1 (castOf sl.cast) haddr1 d_m hdm
                obtain ⟨act, hans⟩ := answer4_reassembled_other_routed (fun g joined => (hinv.cfgOk.groups4_ok g joined).1) q t sl unit1 h1 hdst1 ac hbc1 hmc1
                  hac_not hac_acq h8 kind hbt0 d_m hdm hdm_pay hcond8 hk5 spec_c hspec_c hown_c hdst_c
                exact hcomp4_icmp act hp1v hacc1 hri_none hans hrun_oth
      · have hp1_ne : v4Protocol (wire unit1.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr1, e]; rfl))
        exact hcomp4_none (hheld_post.resolve_right (fun h => hp1_ne h.1)) (by
          rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            hot, bind_ok, hicmp_n, hp1, r_mut, hfree])

end StackGlue.Poll
