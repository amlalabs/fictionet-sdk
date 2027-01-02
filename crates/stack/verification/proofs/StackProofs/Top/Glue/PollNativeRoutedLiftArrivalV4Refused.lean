import StackProofs.Top.Glue.PollAnyIpV4Arrival
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Suffix
import StackProofs.Top.Glue.PollNativeHanded4
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4GatherHeld
import IpLayer.Lemmas.Redirect

/-! What the upper layer may do with a native IPv4 delivery: hand a datagram
or an error back, or take, drop or refuse a held datagram. Each call is read
as a suffix of routed events. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open IpLayerId4

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

abbrev V4Up := fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
  (fictionet_interface_datagrams.Errored (Slice U8))
abbrev V4Why := fictionet_core.layer.PairRefusal V4Up
  (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))

/-- The upper answer an event log shows for one refusal. -/
def V4RefusalRead (why : V4Why) (above : List Whole.FromTransport) : Prop :=
  ∀ h : List IpEv, tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)] = above

/-- A datagram it hands back is the one IP handed up. -/
theorem V4RefusalRead.handed {why : V4Why} {above : List Whole.FromTransport} {u : V4Up} {p : List UInt8}
    {link : StackBoundary.LinkCast} {reason : HandBack} (read : V4RefusalRead why above)
    (back : RfcFormIpReading.ipBackUp why u) (member : .handBack p link reason ∈ above) :
    ∃ pr dg, u = .Upward (.Transport pr dg) ∧ p = wire dg.packet.val := by
  rw [← read []] at member
  rcases back with rfl | ⟨pr, dg, rfl, rfl⟩
  · cases u with
    | ProbeDue => simp [tookAbove, RfcFormIpReading.ipReading] at member
    | Upward value =>
      cases value with
      | Error => simp [tookAbove, RfcFormIpReading.ipReading] at member
      | Transport pr dg =>
        simp only [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev] at member
        exact ⟨pr, dg, rfl, by simp_all⟩
  · simp only [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev] at member
    exact ⟨pr, dg, rfl, by simp_all⟩

section

variable {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : StackDriven.IpState im} {st : IpEvolvedState} {q : Whole.State}

/-- A call that returns an upper delivery to IP, read as a routed suffix. `limit` is the limit on the
rate of IPv4 errors before the call. -/
structure RoutedV4Returned (c₀ c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (st : IpEvolvedState) (limit : icmp.Limit) (before : Whole.Ids4) (t : Nat) (q : Whole.State)
    (above : List Whole.FromTransport) (up : List Whole.Up)
    (s' : StackDriven.IpState im) (es : List IpNativeRoutedEv) (q' : Whole.State) : Prop where
  suffix : RoutedV4Suffix c₀ { st with q := q } before t es (hostIds s'.host) q'
  obs : RoutedV4Obs c₀ es [] above up
  ready : RoutedV4Ready c e4 e6 r4 r6 g4 g6 s' q'
  counted : ∀ past, ErrorsCounted limit before.now past →
    ErrorsCounted s'.host.limit4 s'.host.now.val (past ++ errorTimes4 es)
  answered : ∀ past, ErrorsCounted limit before.now past → RefusalsAnswered4 c₀ { st with q := q } past above es q'

/-- The upper layer hands a delivered IPv4 datagram back. -/
theorem routed_v4_refused_datagram
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s q) (now : U64)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused) (why : V4Why)
    (nonempty : 0 < dg.packet.length) (version : byteAt (wire dg.packet.val) 0 / 16 = 4)
    (reads : refusal_of why = ok (some (dg, which)))
    (handed : HandedUp4 c e4 e6 st.groups4 st.groups6 s.host now (wire dg.packet.val)) :
    ∃ s' es q', (ipTakes im).refused s now why = ok s' ∧
      RoutedV4Returned c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st s.host.limit4 (hostIds s.host) (max (callTime now) s.host.now.val)
        q [.handBack (wire dg.packet.val) (castOf dg.link) (handBackOf which)] [] s' es q' := by
  obtain ⟨eff, _, tick⟩ := host_tick_val (ipMem im) s.host now
  have tickRun := tick.run
  have effVal := tick.eff_val
  have tickHost := tick.host_eq; subst tickHost
  have atCall : eff.val = max (callTime now) s.host.now.val := by rw [effVal, callTime]; omega
  have later : s.host.now.val ≤ eff.val := by omega
  have bounded : eff.val < U64.max := by have := ready.inv.nowBelowMax; rw [atCall, callTime]; omega
  obtain ⟨host', ev, left, drops, q₁, refused⟩ :=
    native_v4_refused_routed (ready.inv.with_now later bounded) ready.noStale eff rfl dg.link dg.packet which
  obtain ⟨b0, ver, nonEmptyRun, first, shift, verVal⟩ := ip_refused_version_ev dg.packet nonempty
  have ipv4 : ver ≠ 6#u8 := by intro ipv6; rw [version, ipv6] at verVal; cases verVal
  have clock : host'.now.val = eff.val := congrArg (fun n : U64 => n.val) refused.now_kept
  let s' := { s with host := host' }
  let ticked := ({ s.host with now := eff } : StackDifftest.StackHost im)
  let e := arrivalEv4 ev eff (takenFor4 ticked (wire dg.packet.val)) none
  have reads4 := arrivalEv4_reads (c₀ := c₀) ev eff (takenFor4 ticked (wire dg.packet.val)) none
  obtain ⟨below, above, up, down, time⟩ := refused.said.reads (c₀ := c₀)
  have host := base.config (q := q) ready.inv.six ready.inv.gateway4 ready.inv.loopback ready.inv.timeout4
  have hostLeft : ({ st with q := left } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    rw [refused.retained]
    exact host
  have taking : ({ st with q := left } : IpEvolvedState).Taking c₀ eff (takenFor4 ticked (wire dg.packet.val)) none := by
    rw [refused.retained]
    have prior := takenFor4_taking (ready.inv.with_now later bounded) host (by rw [base.cfgBase])
      base.addrs4Eq base.routes4Eq (p := wire dg.packet.val) none (fun _ no => by cases no)
    exact ⟨prior.v4, prior.v6, prior.source⟩
  have native : IpNativeRoutedStep c₀ { st with q := left } e { st with q := q₁ } :=
    refused.said.step hostLeft takenFor4_named.2.1 taking
  let after := if drops = [] then hostIds s.host else hostIds ticked
  have tickIds : (hostIds s.host).Idle (hostIds ticked) := hostIds_idle rfl later
  have dropIds : (hostIds s.host).Idle after := by
    unfold after
    split
    · exact .refl _
    · exact tickIds
  have handIds : after.Idle (hostIds ticked) := by
    unfold after
    split
    · exact tickIds
    · exact .refl _
  obtain ⟨pre, dropped, dropObs⟩ := RoutedV4Suffix.drops (st := { st with q := q }) (t := eff.val)
    host refused.room.went dropIds (by intro empty; simp [after, empty])
    (by intro nonempty; simp [after, nonempty, ticked, hostIds])
  rw [← refused.retained] at dropped
  have one := dropped.append (RoutedV4Suffix.at_clock (st := { st with q := left }) (t := eff.val) native
    (arrivalEv4_ids _ _ _ (refused.said.ids handIds base.idKey)) clock
    (arrivalEv4_preservesSix refused.said.ordinary _ _ _) (reads4.2.2.2.2.trans time) refused.said.rule)
  have kept : q₁.paths = q.paths ∧ q₁.reasm = q.reasm := by rw [refused.said.kept.1, refused.said.kept.2, refused.retained]; exact ⟨rfl, rfl⟩
  obtain ⟨tail, q', suffix, tailObs, ready', aging, -⟩ := RoutedV4Suffix.close (s' := s') (base.at_state q) one refused.inv
    (by rw [kept.2]; exact ready.v6_entries) (by rw [kept.1, refused.redirect]; exact ready.noStale)
    (by rw [kept.1]; exact ready.clean6) (Or.inr clock)
  refine ⟨s', pre ++ [e] ++ tail, q',
    ip_refused_step_ev s now eff _ host' why dg which b0 ver reads tickRun nonEmptyRun first shift
    (by simp only [ipv4, ↓reduceIte]; exact refused.run), ?_, ?_, ready', fun past counted => ?_, fun past counted => ?_⟩
  · rw [← atCall]; exact suffix
  · exact (dropObs.after (RoutedV4Obs.one (reads4.1.trans below) (reads4.2.1.trans above) (reads4.2.2.1.trans up)
      (reads4.2.2.2.1.trans down))).quiet tailObs
  · change ErrorsCounted host'.limit4 host'.now.val _
    rw [clock]
    exact refused.said.counts later (errorTimes4_silent dropped.runs (List.Subset.refl _) dropObs.above)
      (errorTimes4_silent suffix.runs (List.subset_append_right _ _) tailObs.above) past counted
  · intro p link why member
    have same := List.mem_singleton.mp member
    injection same with packet cast back
    subst packet cast back
    have taken : takenFor4 ticked (wire dg.packet.val) =
        ({ st with q := left } : IpEvolvedState).takenFor4 eff (wire dg.packet.val) := by
      rw [refused.retained]
      exact takenFor4_state (st := { st with q := q }) (ready.inv.with_now later bounded) host (by rw [base.cfgBase])
        base.addrs4Eq base.routes4Eq (wire dg.packet.val)
    refine ⟨pre, eff, ev, tail, left, q₁, _, rfl, ?_, dropped.answered, ?_, aging.answered, dropObs.none_back,
      tailObs.none_back,
      refused.said.answer (st := { st with q := left }) hostLeft base.routes4Eq base.routes6Eq taken version
        (handed eff atCall) (counted.kept later)⟩
    · rw [← taken, List.append_assoc]; rfl
    · rw [← taken]; exact native

/-- The upper layer hands a delivered ICMP error back. -/
theorem routed_v4_refused_error
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s q) (now : U64) (t : Nat)
    (pr : U8) (err : fictionet_interface_datagrams.Errored (Slice U8)) :
    (ipTakes im).refused s now (.Neither (.Upward (.Error pr err))) = ok s ∧
      RoutedV4Returned c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st s.host.limit4 (hostIds s.host) t q
        [.errorBack pr.val (RfcFormIpReading.ipErrorOf err)] [] s
        [.evolved (.normal (.errorBack pr.val (RfcFormIpReading.ipErrorOf err)))] q := by
  have ordinary : ¬ (Whole.Ev.errorBack pr.val (RfcFormIpReading.ipErrorOf err)).Reconfig := by
    simp [Whole.Ev.Reconfig]
  refine ⟨?_, .untimed (st := { st with q := q })
      (base.normal ready.inv.six ready.inv.gateway4 ready.inv.loopback ready.inv.timeout4 ordinary rfl)
      (.still rfl) rfl ordinary rfl, .one rfl rfl rfl rfl, ready, fun past counted => by
      change ErrorsCounted _ _ (past ++ [])
      rw [List.append_nil]; exact counted, fun _ _ _ _ _ no => by simp at no⟩
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
  simp [refusal_of]

end

end StackGlue.Poll
