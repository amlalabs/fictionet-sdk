import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Refused

/-! Every native call the upper layer can make on a held IPv4 reassembly,
read as a suffix of routed events from the gathered state. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem held_refused_error (s : StackDriven.IpState R MB)
    (pr : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    (ipTakes R MB).held_refused s (.Neither (.Upward (.Error pr e))) = ok none := by
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]

private theorem held_refused_protocol (s : StackDriven.IpState R MB)
    (pr : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (ipTakes R MB).held_refused s (.Neither (.Upward (.Transport pr dg))) = ok (some .Protocol) := by
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]; rfl

private theorem held_refused_port (s : StackDriven.IpState R MB)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (ipTakes R MB).held_refused s (.Refused ⟨dg⟩) = ok (some .Port) := by
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]; rfl

/-- The held datagram or error, and each native release of it. -/
structure RoutedV4HeldRead (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (q : Whole.State) (t : Nat) (now : U64)
    (u : V4Up) (up : Whole.Up) : Prop where
  held : (ipTakes R MB).held s = ok (some u)
  reads : ReadUp4 u up
  /-- A silent completion of the reassembly keeps the log on time. -/
  completes : ∃ evC qC, IpNativeRoutedStep c₀ { st with q := q } evC { st with q := qC } ∧
    ipNativeRoutedBelow c₀ evC = [] ∧ ipNativeRoutedAbove c₀ evC = [] ∧
    (ipNativeRoutedTime c₀ evC = none ∨ ipNativeRoutedTime c₀ evC = some t) ∧ evC.PreservesSix ∧
    qC.held = none ∧ ∀ f ∈ qC.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0
  sound : ∀ k r, (k, r) ∈ q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r
  drop : ∃ s' es q', (ipTakes R MB).HoldsInst.release s now none = ok s' ∧
    RoutedV4Returned c₀ c e4 e6 r4 r6 g4 g6 st s.host.now.val t q [.releaseHeld] [] s' es q'
  accept : ∃ s' es q', (ipTakes R MB).HoldsInst.release s now none = ok s' ∧
    RoutedV4Returned c₀ c e4 e6 r4 r6 g4 g6 st s.host.now.val t q [] [up] s' es q'
  refuse : ∀ why, RfcFormIpReading.ipBackUp why u → ∃ k above, (ipTakes R MB).held_refused s why = ok k ∧
    V4RefusalRead why above ∧
    ∃ s' es q', (ipTakes R MB).HoldsInst.release s now (some k) = ok s' ∧
      RoutedV4Returned c₀ c e4 e6 r4 r6 g4 g6 st s.host.now.val t q above [up] s' es q'

/-- Read every upper call on a completed IPv4 reassembly. -/
theorem routed_v4_held_read
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState} {q : Whole.State} {t : Nat}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (held : V4HeldRouted c e4 e6 r4 r6 st.groups4 st.groups6 s q)
    (distinct : q.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (v6 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q.reasm)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (clean6 : IpNativeStaticRoutes6Clean r6 q.paths)
    (atClock : s.host.now.val = t) (now : U64) (called : callTime now ≤ t) :
    ∃ up, RoutedV4HeldRead c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st q t now held.u up := by
  let qRel : Whole.State := { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ held.k)), held := none }
  have v6Rel : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) qRel.reasm := reasmV6Inv_filter v6 _
  obtain ⟨sRel, owe0, release0, inv0, _, _, same0, _⟩ := v4_held_routed_release held now none
  obtain ⟨host0, rfl⟩ := same0 (Or.inl rfl)
  have invRel : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel qRel := by simpa [qRel] using inv0
  have six : ConfiguredSix sRel.host.six e6 c.gateway6 _ q.six := invRel.six
  have clockRel : sRel.host.now.val = t := by rw [host0]; exact atClock
  -- the completion event that hands the held unit up
  obtain ⟨evC, up, stepC, ordinaryC, belowC, aboveC, upC, downC, timeC, reads⟩ : ∃ evC up,
      Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q evC qRel ∧ ¬ evC.Reconfig ∧
      ipNativeRoutedBelow c₀ (.evolved (.normal evC)) = [] ∧ ipNativeRoutedAbove c₀ (.evolved (.normal evC)) = [] ∧
      ipNativeRoutedUp c₀ (.evolved (.normal evC)) = [up] ∧ ipNativeRoutedDown c₀ (.evolved (.normal evC)) = [] ∧
      (ipNativeRoutedTime c₀ (.evolved (.normal evC)) = none ∨
        ipNativeRoutedTime c₀ (.evolved (.normal evC)) = some t) ∧ ReadUp4 held.u up := by
    rcases held.outcome with ⟨notIcmp, out, recv, pr, d, rfl, reads⟩ |
      ⟨icmp, accepted, out, recv, ⟨pr, e, rfl, reads⟩, answers⟩
    · exact ⟨.completeReasm4 held.k (wire held.unit.val) (castOf held.cast) (.transport pr d), .upward (.transport pr d),
        ⟨held.r, held.n, held.z, held.body, held.code, held.memQ, held.kV4, held.finished, held.fitLimit,
          held.reasmBody, held.reasmEcn, held.fullEq, held.linkEq, recv, (fun h => notIcmp h.1),
          by simp [qRel, held.heldEq]⟩,
        by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, Or.inl rfl, reads⟩
    · obtain ⟨act, answer⟩ := answers t q.paths
      exact ⟨.completeReasmIcmp4 t held.k (wire held.unit.val) (castOf held.cast) (.error pr e) act [],
        .upward (.error pr e),
        ⟨held.r, held.n, held.z, held.body, held.code, held.memQ, held.kV4, held.finished, held.fitLimit,
          held.reasmBody, held.reasmEcn, held.fullEq, held.linkEq, icmp, accepted.1, recv, q.paths, q.owed, answer,
          IpLayerRedirect.rerouted_refl _ _ _, by simp [qRel, held.heldEq, RfcFormIpReading.ipHostChoices]⟩,
        by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, Or.inr rfl, reads⟩
  have routedC := base.normal six ordinaryC stepC
  have suffixC : RoutedV4Suffix c₀ { st with q := q } s.host.now.val t [.evolved (.normal evC)] t qRel := by
    rw [atClock]; exact .one (st := { st with q := q }) routedC ordinaryC timeC
  have obsC : RoutedV4Obs c₀ [.evolved (.normal evC)] [] [] [up] := .one belowC aboveC upC downC
  have readyRel : RoutedV4Suffix c₀ { st with q := q } s.host.now.val t [.evolved (.normal evC)] sRel.host.now.val qRel := by
    rw [clockRel]; exact suffixC
  -- drop
  let evD : Whole.Ev := .releaseHeld t held.k (some (wire held.unit.val, castOf held.cast))
  have stepD : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q evD qRel :=
    ⟨held.heldEq, held.r, held.n, held.z, q.paths, q.pmtu4, held.memQ, held.finished,
      by simp [RfcFormIpReading.ipHostChoices], by simp [RfcFormIpReading.ipHostChoices], by simp [qRel]⟩
  have ordinaryD : ¬ evD.Reconfig := by simp [evD, Whole.Ev.Reconfig]
  have suffixD : RoutedV4Suffix c₀ { st with q := q } s.host.now.val t [.evolved (.normal evD)] sRel.host.now.val qRel := by
    rw [clockRel]
    exact .at_clock (st := { st with q := q }) (base.normal six ordinaryD stepD) ordinaryD rfl
  have obsD : RoutedV4Obs c₀ [.evolved (.normal evD)] [] [.releaseHeld] [] := .one rfl rfl rfl rfl
  have closeRel {es : List IpNativeRoutedEv} {s' : StackDriven.IpState R MB} {owed : List StackBoundary.Frame}
      (suffix : RoutedV4Suffix c₀ { st with q := q } s.host.now.val t es s'.host.now.val { qRel with owed := owed })
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' { qRel with owed := owed })
      (redirect : redirOf s'.host = redirOf s.host) (clock : s'.host.now.val = t) :=
    RoutedV4Suffix.close (base.at_state q) suffix inv v6Rel (by rw [redirect]; exact noStale) clean6 (Or.inr clock)
  have refuseWith (which : Refused) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (pr : U8)
      (unit : held.u = .Upward (.Transport pr dg)) :
      ∃ s' es q', (ipTakes R MB).HoldsInst.release s now (some (some which)) = ok s' ∧
        RoutedV4Returned c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st s.host.now.val t q
          [.handBack (wire dg.packet.val) (castOf dg.link)
            (match which with | .Protocol => .noTransport | .Port => .noPort)] [up] s' es q' := by
    obtain ⟨packet, link⟩ := held.transportEq pr dg unit
    obtain ⟨s', owe, release, inv, _, redirect, _, refused⟩ := v4_held_routed_release held now (some (some which))
    obtain ⟨clock', stepH⟩ := refused which rfl
    have clock : s'.host.now.val = t := by rw [clock', atClock]; rw [callTime] at called; omega
    let evH : Whole.Ev := .handBack4 t (wire held.unit.val) (castOf held.cast)
      (match which with | .Protocol => .noTransport | .Port => .noPort) owe
    have ordinaryH : ¬ evH.Reconfig := by simp [evH, Whole.Ev.Reconfig]
    have step : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices qRel evH { qRel with owed := qRel.owed ++ owe } := by
      rw [clock] at stepH; cases which <;> exact stepH
    have suffixH := suffixC.append (.at_clock (base.normal (q := qRel) six ordinaryH step) ordinaryH rfl)
    obtain ⟨tail, q', suffix, quiet, ready⟩ := closeRel (by rw [clock]; exact suffixH) inv redirect clock
    refine ⟨s', _, q', release, suffix, ?_, ready⟩
    refine RoutedV4Obs.quiet ?_ quiet
    exact obsC.append (.one rfl (by cases which <;> simp [evH, ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, packet, link]) rfl rfl)
  refine ⟨up, {
    held := v4_held_routed_held held
    reads := reads
    completes := ⟨_, qRel, routedC, belowC, aboveC, timeC, ordinaryC, rfl, fun f member => by
      rw [← base.mtu]; exact invRel.owedWire f member⟩
    sound := fun k r member open_ => by
      by_cases same : k = held.k
      · subst same
        have := pairwise_unique_val distinct member held.memQ
        subst this
        exact False.elim (open_ ⟨held.n, held.z, held.finished⟩)
      · exact invRel.sound k r (List.mem_filter.mpr ⟨member, decide_eq_true same⟩)
    drop := ?_, accept := ?_, refuse := ?_ }⟩
  · obtain ⟨tail, q', suffix, quiet, ready⟩ := closeRel suffixD invRel (by rw [host0]) clockRel
    exact ⟨sRel, _, q', release0, suffix, obsD.quiet quiet, ready⟩
  · obtain ⟨tail, q', suffix, quiet, ready⟩ := closeRel readyRel invRel (by rw [host0]) clockRel
    exact ⟨sRel, _, q', release0, suffix, obsC.quiet quiet, ready⟩
  · intro why back
    rcases back with rfl | ⟨pr, dg, unit, rfl⟩
    · cases unit : held.u with
      | ProbeDue _ _ => rw [unit] at reads; cases up <;> exact False.elim reads
      | Upward value =>
        cases value with
        | Error pr e =>
          obtain ⟨s', owe, release, inv, _, _, same, _⟩ := v4_held_routed_release held now (some none)
          obtain ⟨host, rfl⟩ := same (Or.inr rfl)
          have inv' : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' qRel := by simpa [qRel] using inv
          have clock : s'.host.now.val = t := by rw [host]; exact atClock
          let evE : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf e)
          have ordinaryE : ¬ evE.Reconfig := by simp [evE, Whole.Ev.Reconfig]
          have suffixE := suffixC.append (.untimed (base.normal (q := qRel) six ordinaryE rfl) ordinaryE rfl)
          obtain ⟨tail, q', suffix, quiet, ready⟩ := closeRel (by rw [clock]; exact suffixE) inv' (by rw [host]) clock
          exact ⟨none, [.errorBack pr.val (RfcFormIpReading.ipErrorOf e)], held_refused_error s pr e,
            fun h => by simp [tookAbove, RfcFormIpReading.ipReading],
            s', _, q', release, suffix, RoutedV4Obs.quiet (obsC.append (.one rfl rfl rfl rfl)) quiet, ready⟩
        | Transport pr dg =>
          obtain ⟨s', es, q', release, returned⟩ := refuseWith .Protocol dg pr unit
          exact ⟨some .Protocol, _, held_refused_protocol s pr dg,
            fun h => by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev], s', es, q', release, returned⟩
    · obtain ⟨s', es, q', release, returned⟩ := refuseWith .Port dg pr unit
      exact ⟨some .Port, _, held_refused_port s dg,
        fun h => by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev], s', es, q', release, returned⟩

#print axioms routed_v4_held_read

end StackGlue.Poll
