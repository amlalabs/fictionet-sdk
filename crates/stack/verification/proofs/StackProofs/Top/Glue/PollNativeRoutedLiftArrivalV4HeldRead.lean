import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Refused
import StackProofs.Top.Glue.PollAnyIpV4Held

/-! Every native call the upper layer can make on a held IPv4 reassembly,
read as a suffix of routed events from the gathered state. -/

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

private theorem held_refused_error (s : StackDriven.IpState im)
    (pr : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    (ipTakes im).held_refused s (.Neither (.Upward (.Error pr e))) = ok none := by
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]

private theorem held_refused_protocol (s : StackDriven.IpState im)
    (pr : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (ipTakes im).held_refused s (.Neither (.Upward (.Transport pr dg))) = ok (some .Protocol) := by
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]; rfl

private theorem held_refused_port (s : StackDriven.IpState im)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (ipTakes im).held_refused s (.Refused ⟨dg⟩) = ok (some .Port) := by
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]; rfl

/-- The held datagram or error, and each native release of it. -/
structure RoutedV4HeldRead (c₀ c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState im) (st : IpEvolvedState) (q : Whole.State) (t : Nat) (now : U64)
    (u : V4Up) (up : Whole.Up) : Prop where
  held : (ipTakes im).held s = ok (some u)
  reads : ReadUp4 u up
  named : UpNamed u
  /-- A silent completion of the reassembly keeps the log on time. -/
  completes : ∃ evC qC, IpNativeRoutedStep c₀ { st with q := q } evC { st with q := qC } ∧
    RoutedIds c₀ { st with q := q } (hostIds s.host) evC { st with q := qC } (hostIds s.host) ∧
    ipNativeRoutedBelow c₀ evC = [] ∧ ipNativeRoutedAbove c₀ evC = [] ∧
    (ipNativeRoutedTime c₀ evC = none ∨ ipNativeRoutedTime c₀ evC = some t) ∧ evC.PreservesSix ∧
    qC.held = none ∧ OwedFits c₀ qC.owed ∧
    ({ st with q := qC } : IpEvolvedState).ReportsGo c₀ ∧ AnswerRule4 c₀ { st with q := q } evC
      { st with q := qC } ∧
    ∀ pr dg, u = .Upward (.Transport pr dg) →
      ∃ ev address, evC.rule = some (ev, address) ∧ handsUp4 ev = some (wire dg.packet.val)
  sound : ∀ k r, (k, r) ∈ q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r
  drop : ∃ s' es q', (ipTakes im).HoldsInst.release s now none = ok s' ∧
    RoutedV4Returned c₀ c e4 e6 r4 r6 g4 g6 st s.host.limit4 (hostIds s.host) t q [.releaseHeld] [] s' es q'
  accept : ∃ s' es q', (ipTakes im).HoldsInst.release s now none = ok s' ∧
    RoutedV4Returned c₀ c e4 e6 r4 r6 g4 g6 st s.host.limit4 (hostIds s.host) t q [] [up] s' es q'
  refuse : ∀ why, RfcFormIpReading.ipBackUp why u → ∃ k above, (ipTakes im).held_refused s why = ok k ∧
    V4RefusalRead why above ∧
    ∃ s' es q', (ipTakes im).HoldsInst.release s now (some k) = ok s' ∧
      RoutedV4Returned c₀ c e4 e6 r4 r6 g4 g6 st s.host.limit4 (hostIds s.host) t q above [up] s' es q'

/-- Read every upper call on a completed IPv4 reassembly. The model is aged to the call's clock, at
which the host judged the datagram, so the events of an address taken in are events of that clock. -/
theorem routed_v4_held_read
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {st : IpEvolvedState} {q : Whole.State} {t : Nat}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (held : V4HeldRouted c e4 e6 r4 r6 st.groups4 st.groups6 s q)
    (distinct : q.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (v6 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q.reasm)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (clean6 : IpNativeStaticRoutes6Clean r6 q.paths)
    (atClock : s.host.now.val = t) (agedHere : q.aged = t) (now : U64) (called : callTime now ≤ t) :
    ∃ up, RoutedV4HeldRead c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st q t now held.u up := by
  let qRel : Whole.State := { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ held.k)), held := none }
  have v6Rel : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) qRel.reasm := reasmV6Inv_filter v6 _
  obtain ⟨sRel, owe0, left0, drops0, release0, inv0, _, _, _, _, same0, _⟩ := v4_held_routed_release held now none
  obtain ⟨host0, rfl, rfl, rfl⟩ := same0 (Or.inl rfl)
  have invRel : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel qRel := by simpa [qRel] using inv0
  have six : ConfiguredSix sRel.host.six e6 c.gateway6 _ q.six := invRel.six
  have clockRel : sRel.host.now.val = t := by rw [host0]; exact atClock
  let w := wire held.unit.val
  have hostQ {x : Whole.State} (same : x.six = q.six) (lb : x.loopback = q.loopback)
      (tm : x.timeout4 = q.timeout4) (gw : x.gateway4 = q.gateway4) :
      ({ st with q := x } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
    base.config (q := x) (by rw [same]; exact six) (by rw [gw]; exact invRel.gateway4) (by rw [lb]; exact invRel.loopback)
      (by rw [tm]; exact invRel.timeout4)
  have anyIp : st.anyIp = c.any_ip := by rw [base.cfgBase]
  have takingHeld : ({ st with q := qRel } : IpEvolvedState).Taking c₀ s.host.now (asTaken4 s.host w) none := by
    have all := asTaken4_taking invRel (hostQ rfl rfl rfl rfl) anyIp base.addrs4Eq base.routes4Eq w
    rw [host0] at all; exact all
  have hostM : hostOf held.cM held.e4M e6 st.groups4 st.groups6 =
      { hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) (asTaken4 s.host w) with
        loopback := held.cM.loopback } := by
    have judged := held.judged
    rw [← host0] at judged ⊢
    exact judged.host_eq invRel
  -- the completion event that hands the held unit up
  obtain ⟨ev, up, stepC, ordinary, quiet, ⟨kind, silent, unowed, kept⟩, belowW, aboveW, upW, downW, timeW, reads, handsW⟩ : ∃ ev up,
      TakenStep (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) (asTaken4 s.host w))
        (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q ev qRel ∧ ¬ ev.Reconfig ∧
      arrivingDatagram ev = none ∧ (ev.AtArrival4 ∧ answer4 ev = [] ∧ ev.Silent4 ∧
        (Asks4 ev → qRel.owed = q.owed ++ owedMadeBy ev)) ∧
      ipNativeRoutedBelow c₀ (.evolved (.normal ev)) = [] ∧ ipNativeRoutedAbove c₀ (.evolved (.normal ev)) = [] ∧
      ipNativeRoutedUp c₀ (.evolved (.normal ev)) = [up] ∧ ipNativeRoutedDown c₀ (.evolved (.normal ev)) = [] ∧
      (ipNativeRoutedTime c₀ (.evolved (.normal ev)) = none ∨
        ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some t) ∧ ReadUp4 held.u up ∧
      ∀ pr dg, held.u = .Upward (.Transport pr dg) → handsUp4 ev = some (wire held.unit.val) := by
    have fits : FitsReassembly4 (hostOf held.cM held.e4M e6 st.groups4 st.groups6) q.reassembly_data4
        held.z.header.length held.n := by rw [hostM]; exact held.fitLimit
    rcases held.outcome with ⟨notIcmp, out, recv, pr, d, rfl, reads⟩ |
      ⟨icmp, accepted, out, recv, ⟨pr, e, rfl, reads⟩, answers⟩
    · rw [hostM] at fits recv
      exact ⟨.completeReasm4 held.k (wire held.unit.val) (castOf held.cast) (.transport pr d), .upward (.transport pr d),
        ⟨held.r, held.n, held.z, held.body, held.code, held.memQ, held.kV4, held.finished, fits,
          held.reasmBody, held.reasmEcn, held.fullEq, held.linkEq, recv, (fun h => notIcmp h.1),
          by simp [qRel, held.heldEq]⟩,
        by simp [Whole.Ev.Reconfig], rfl, ⟨trivial, rfl, rfl, False.elim⟩, rfl, rfl, rfl, rfl, Or.inl rfl, reads,
        fun _ _ _ => rfl⟩
    · obtain ⟨act, answer⟩ := answers t q.paths _ _
      rw [hostM] at fits recv accepted answer
      exact ⟨.completeReasmIcmp4 t held.k (wire held.unit.val) (castOf held.cast) (.error pr e) act [],
        .upward (.error pr e),
        ⟨held.r, held.n, held.z, held.body, held.code, held.memQ, held.kV4, held.finished, fits,
          held.reasmBody, held.reasmEcn, held.fullEq, held.linkEq, icmp, accepted.1, recv, q.paths, q.owed, answer4_loopback.mp answer,
          IpLayerRedirect.rerouted_refl _ _ _, by simp [qRel, held.heldEq, RfcFormIpReading.ipHostChoices]⟩,
        by simp [Whole.Ev.Reconfig], rfl, ⟨trivial, rfl, rfl, fun _ => (List.append_nil _).symm⟩, rfl, rfl, rfl, rfl,
        Or.inr rfl, reads,
        fun _ _ unit => by rw [unit] at reads; exact reads.elim⟩
  let evC := arrivalEv4 ev s.host.now (asTaken4 s.host w) none
  obtain ⟨readBelow, readAbove, readUp, readDown, readTime⟩ :=
    arrivalEv4_reads (c₀ := c₀) ev s.host.now (asTaken4 s.host w) none
  have belowC : ipNativeRoutedBelow c₀ evC = [] := readBelow.trans belowW
  have aboveC : ipNativeRoutedAbove c₀ evC = [] := readAbove.trans aboveW
  have upC : ipNativeRoutedUp c₀ evC = [up] := readUp.trans upW
  have downC : ipNativeRoutedDown c₀ evC = [] := readDown.trans downW
  have timeC : ipNativeRoutedTime c₀ evC = none ∨ ipNativeRoutedTime c₀ evC = some t :=
    timeW.imp readTime.trans readTime.trans
  have ordinaryC : evC.PreservesSix := arrivalEv4_preservesSix ordinary _ _ _
  have routedC : IpNativeRoutedStep c₀ { st with q := q } evC { st with q := qRel } :=
    arrivalEv4_step (hostQ rfl rfl rfl rfl) ordinary (.inl (atClock.trans agedHere.symm))
      (fun none_ => by unfold asTaken4 at none_ ⊢; rw [none_])
      (by rw [quiet]; exact ⟨takingHeld.v4, takingHeld.v6, takingHeld.source⟩) (fun _ no => by cases no) stepC
      (endsReasm4_of_up (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) upW)
      (Whole.not_setsHost_of_above_nil (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) aboveW)
      (IpEvolvedState.after_of_below c₀ belowW)
  have idsC : RoutedIds c₀ { st with q := q } (hostIds s.host) evC { st with q := qRel } (hostIds s.host) :=
    arrivalEv4_ids _ _ _ (.still unowed)
  have suffixC : RoutedV4Suffix c₀ { st with q := q } (hostIds s.host) t [evC] (hostIds s.host) qRel :=
    .one (st := { st with q := q }) routedC idsC atClock atClock ordinaryC timeC (answerRule4_quiet kind silent kept)
  have obsC : RoutedV4Obs c₀ [evC] [] [] [up] := .one belowC aboveC upC downC
  have readyRel : RoutedV4Suffix c₀ { st with q := q } (hostIds s.host) t [evC] (hostIds sRel.host) qRel := by
    rw [host0]; exact suffixC
  -- drop
  let evD : Whole.Ev := .releaseHeld t held.k (some (wire held.unit.val, castOf held.cast))
  have stepD : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q evD qRel :=
    ⟨held.heldEq, held.r, held.n, held.z, q.paths, q.pmtu4, held.memQ, held.finished,
      by simp [RfcFormIpReading.ipHostChoices], by simp [RfcFormIpReading.ipHostChoices], by simp [qRel]⟩
  have ordinaryD : ¬ evD.Reconfig := by simp [evD, Whole.Ev.Reconfig]
  have suffixD : RoutedV4Suffix c₀ { st with q := q } (hostIds s.host) t [.evolved (.normal evD)] (hostIds sRel.host) qRel := by
    rw [host0]
    exact .at_clock (st := { st with q := q }) (base.normal six invRel.gateway4 invRel.loopback invRel.timeout4 ordinaryD stepD)
      (.still rfl) atClock ordinaryD rfl
  have obsD : RoutedV4Obs c₀ [.evolved (.normal evD)] [] [.releaseHeld] [] := .one rfl rfl rfl rfl
  have closeRel {es : List IpNativeRoutedEv} {s' : StackDriven.IpState im} {owed : List StackBoundary.Frame}
      (suffix : RoutedV4Suffix c₀ { st with q := q } (hostIds s.host) t es (hostIds s'.host) { qRel with owed := owed })
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' { qRel with owed := owed })
      (redirect : redirOf s'.host = redirOf s.host) (clock : s'.host.now.val = t) :=
    RoutedV4Suffix.close (base.at_state q) suffix inv v6Rel (by rw [redirect]; exact noStale) clean6 (Or.inr clock)
  have quietC : errorTimes4 [evC] = [] := errorTimes4_silent suffixC.runs (List.Subset.refl _) obsC.above
  have counts {es : List IpNativeRoutedEv} {s' : StackDriven.IpState im} (quiet : errorTimes4 es = [])
      (same : s'.host.limit4 = s.host.limit4) (clock : s'.host.now.val = t) (past : List Nat)
      (counted : ErrorsCounted s.host.limit4 s.host.now.val past) :
      ErrorsCounted s'.host.limit4 s'.host.now.val (past ++ errorTimes4 es) := by
    rw [quiet, same, clock, List.append_nil]; exact counted.kept atClock.le
  have refuseWith (which : Refused) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (pr : U8)
      (unit : held.u = .Upward (.Transport pr dg)) :
      ∃ s' es q', (ipTakes im).HoldsInst.release s now (some (some which)) = ok s' ∧
        RoutedV4Returned c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st s.host.limit4 (hostIds s.host) t q
          [.handBack (wire dg.packet.val) (castOf dg.link)
            (match which with | .Protocol => .noTransport | .Port => .noPort)] [up] s' es q' := by
    obtain ⟨packet, link⟩ := held.transportEq pr dg unit
    obtain ⟨s', owe, left, drops, release, inv, retained, room, _, redirect, _, refused⟩ := v4_held_routed_release held now (some (some which))
    obtain ⟨clock', stepH, idsH, message⟩ := refused which rfl
    have clock : s'.host.now.val = t := by rw [clock', atClock]; rw [callTime] at called; omega
    let hb : HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
    let evW : Whole.Ev := .handBack4 t (wire held.unit.val) (castOf held.cast) hb owe
    have ordinaryH : ¬ evW.Reconfig := by simp [evW, Whole.Ev.Reconfig]
    have sameHost : { s.host with now := s'.host.now } = s.host := by
      rw [show s'.host.now = s.host.now from UScalar.eq_of_val_eq (clock.trans atClock.symm)]
    have step : Whole.Step (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host w) ipChoices left evW
        { left with owed := left.owed ++ owe } := by
      rw [sameHost, clock] at stepH; cases which <;> exact stepH
    let evH := arrivalEv4 evW s.host.now (takenFor4 s.host w) none
    obtain ⟨belowH, aboveH, upH, downH, timeH⟩ := arrivalEv4_reads (c₀ := c₀) evW s.host.now (takenFor4 s.host w) none
    have hostLeft : ({ st with q := left } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
      hostQ (by rw [retained]) (by rw [retained]) (by rw [retained]) (by rw [retained])
    have takingH : ({ st with q := left } : IpEvolvedState).Taking c₀ s.host.now (takenFor4 s.host w) none := by
      have all := takenFor4_taking invRel (hostQ rfl rfl rfl rfl) anyIp base.addrs4Eq base.routes4Eq (p := w) none
        (fun _ no => by cases no)
      rw [host0] at all
      rw [retained]
      exact ⟨all.v4, all.v6, all.source⟩
    have routedH : IpNativeRoutedStep c₀ { st with q := left } evH { st with q := { left with owed := left.owed ++ owe } } :=
      arrivalEv4_step hostLeft ordinaryH (.inr (by rw [atClock]; rfl)) takenFor4_named.2.1 takingH
        (fun _ no => by cases no) step
    obtain ⟨pre, dropped, dropObs⟩ := RoutedV4Suffix.drops (st := { st with q := qRel }) (t := t)
      (i0 := hostIds s.host) (i1 := hostIds s.host) (hostQ rfl rfl rfl rfl) room.went
      (.refl _) (fun _ => rfl) (fun _ => atClock)
    rw [← retained] at dropped
    have head := suffixC.append dropped
    have suffixH := head.append (.at_clock (t := t) (st := { st with q := left }) routedH
      (arrivalEv4_ids _ _ _ (idsH.of_key base.idKey)) clock (arrivalEv4_preservesSix ordinaryH _ _ _) (timeH.trans rfl))
    obtain ⟨tail, q', suffix, quiet, ready, aging, -⟩ :=
      RoutedV4Suffix.close (base.at_state q) suffixH inv
        (by rw [retained]; exact v6Rel) (by rw [retained, redirect]; exact noStale)
        (by rw [retained]; exact clean6) (Or.inr clock)
    refine ⟨s', _, q', release, suffix, ?_, ready, fun past counted => ?_, fun past counted => ?_⟩
    rotate_left
    · have message := message noStale
      rw [clock] at message ⊢
      exact message.counts atClock.le (by
        rw [errorTimes4_append, quietC, errorTimes4_silent dropped.runs (List.Subset.refl _) dropObs.above, List.nil_append])
        (errorTimes4_silent suffix.runs (List.subset_append_right _ _) quiet.above) past counted
    · intro p link' why member
      have same := List.mem_singleton.mp member
      injection same with packetIs castIs back
      subst packetIs castIs back
      rw [packet, link]
      have message := message noStale
      rw [sameHost, clock, ← atClock] at message
      have taken : takenFor4 s.host w = ({ st with q := left } : IpEvolvedState).takenFor4 s.host.now w := by
        rw [retained]
        have read := takenFor4_state (st := { st with q := qRel }) invRel (hostQ rfl rfl rfl rfl) anyIp base.addrs4Eq
          base.routes4Eq w
        rw [host0] at read
        exact read
      have accepted : Accepted4 (hostOf held.cM held.e4M e6 st.groups4 st.groups6) w (castOf held.cast) := by
        rcases held.outcome with ⟨_, _, recv, _, _, rfl, _⟩ | ⟨_, _, _, _, ⟨_, _, _, reads⟩, _⟩
        · exact recv.1
        · rw [unit] at reads; exact reads.elim
      have other : v4Protocol w ≠ 1 := by
        rcases held.outcome with ⟨other, _⟩ | ⟨_, _, _, _, ⟨_, _, _, reads⟩, _⟩
        · exact other
        · rw [unit] at reads; exact reads.elim
      have addressed : Addressed4 (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host w) w (castOf held.cast) := by
        have at_ := accepted.2.2.1
        rw [hostM] at at_; exact at_
      refine ⟨[evC] ++ pre, s.host.now, owe, tail, left, _, rfl, ?_, head.answered, ?_, aging.answered, (obsC.append dropObs).none_back,
        quiet.none_back,
        message.answer (st := { st with q := left }) hostLeft base.routes4Eq base.routes6Eq taken
          accepted.1.2.1 (fun _ => ⟨accepted.1, accepted.2.2.2, other, addressed.2.1⟩) counted⟩
      · rw [← taken, List.append_assoc, atClock]; cases which <;> rfl
      · rw [← taken, atClock]; cases which <;> exact routedH
    refine RoutedV4Obs.quiet ?_ quiet
    exact (obsC.append dropObs).append (.one (belowH.trans rfl) (aboveH.trans (by cases which <;> simp [evW, hb, ipNativeRoutedAbove,
      ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, packet, link])) (upH.trans rfl) (downH.trans rfl))
  refine ⟨up, {
    held := v4_held_routed_held held
    reads := reads
    named := by
      cases unit : held.u with
      | ProbeDue => trivial
      | Upward value =>
        cases value with
        | Error => trivial
        | Transport n dg =>
          rcases held.outcome with ⟨_, _, recv, _, _, rfl, same⟩ | ⟨_, _, _, _, ⟨_, _, _, same⟩, _⟩ <;> rw [unit] at same
          · rw [UpNamed, (held.transportEq n dg unit).1, same.1, recv.2.1]
            exact .inl ⟨recv.1.1.2.1, rfl⟩
          · exact same.elim
    completes := ⟨_, qRel, routedC, idsC, belowC, aboveC, timeC, ordinaryC, rfl, invRel.owedFits base.mtu, base.reportsGo invRel.six.held,
      answerRule4_quiet kind silent kept, fun pr dg unit => ⟨ev, (by unfold evC arrivalEv4; split <;> exact ⟨_, rfl⟩ :
        ∃ address, evC.rule = some (ev, address)).imp fun _ rule =>
          ⟨rule, by rw [(held.transportEq pr dg unit).1]; exact handsW pr dg unit⟩⟩⟩
    sound := fun k r member open_ => by
      by_cases same : k = held.k
      · subst same
        have := pairwise_unique_val distinct member held.memQ
        subst this
        exact False.elim (open_ ⟨held.n, held.z, held.finished⟩)
      · exact invRel.sound k r (List.mem_filter.mpr ⟨member, decide_eq_true same⟩)
    drop := ?_, accept := ?_, refuse := ?_ }⟩
  · obtain ⟨tail, q', suffix, quiet, ready, aging, -⟩ := closeRel suffixD invRel (by rw [host0]) clockRel
    exact ⟨sRel, _, q', release0, suffix, obsD.quiet quiet, ready, counts
      (by rw [errorTimes4_append, errorTimes4_silent suffix.runs (List.subset_append_right _ _) quiet.above]; rfl)
      (by rw [host0]) clockRel, fun _ _ _ _ _ no => by simp at no⟩
  · obtain ⟨tail, q', suffix, quiet, ready, aging, -⟩ := closeRel readyRel invRel (by rw [host0]) clockRel
    exact ⟨sRel, _, q', release0, suffix, obsC.quiet quiet, ready, counts
      (by rw [errorTimes4_append, quietC, errorTimes4_silent suffix.runs (List.subset_append_right _ _) quiet.above]; rfl)
      (by rw [host0]) clockRel, fun _ _ _ _ _ no => by simp at no⟩
  · intro why back
    rcases back with rfl | ⟨pr, dg, unit, rfl⟩
    · cases unit : held.u with
      | ProbeDue _ _ => rw [unit] at reads; cases up <;> exact False.elim reads
      | Upward value =>
        cases value with
        | Error pr e =>
          obtain ⟨s', owe, left, drops, release, inv, _, _, _, _, same, _⟩ := v4_held_routed_release held now (some none)
          obtain ⟨host, rfl, rfl, rfl⟩ := same (Or.inr rfl)
          have inv' : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' qRel := by simpa [qRel] using inv
          have clock : s'.host.now.val = t := by rw [host]; exact atClock
          let evE : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf e)
          have ordinaryE : ¬ evE.Reconfig := by simp [evE, Whole.Ev.Reconfig]
          have suffixE := suffixC.append (.untimed
            (base.normal (q := qRel) six invRel.gateway4 invRel.loopback invRel.timeout4 ordinaryE rfl)
            (.still rfl) rfl ordinaryE rfl)
          obtain ⟨tail, q', suffix, quiet, ready, aging, -⟩ := closeRel (by rw [host]; exact suffixE) inv' (by rw [host]) clock
          exact ⟨none, [.errorBack pr.val (RfcFormIpReading.ipErrorOf e)], held_refused_error s pr e,
            fun h => by simp [tookAbove, RfcFormIpReading.ipReading],
            s', _, q', release, suffix, RoutedV4Obs.quiet (obsC.append (.one rfl rfl rfl rfl)) quiet, ready, counts
              (by rw [errorTimes4_append, errorTimes4_append, quietC,
                errorTimes4_silent suffix.runs (List.subset_append_right _ _) quiet.above]; rfl)
              (by rw [host]) clock, fun _ _ _ _ _ no => by simp at no⟩
        | Transport pr dg =>
          obtain ⟨s', es, q', release, returned⟩ := refuseWith .Protocol dg pr unit
          exact ⟨some .Protocol, _, held_refused_protocol s pr dg,
            fun h => by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev], s', es, q', release, returned⟩
    · obtain ⟨s', es, q', release, returned⟩ := refuseWith .Port dg pr unit
      exact ⟨some .Port, _, held_refused_port s dg,
        fun h => by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev], s', es, q', release, returned⟩

end StackGlue.Poll
