import StackProofs.Top.Glue.PollNativeRoutedLiftV6SendReport
import StackProofs.Top.Glue.PollNativeRoutedLiftArrival
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Refused
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse

/-! Replay native IPv6 datagram refusal while retaining live IPv4 route state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem refusedBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

/-- Native IPv6 refusal uses the same parsed packet and IPv6 report with
the original IPv4 Redirect slot and last IPv4 route restored. -/
theorem v6_refused_clearV4
    (host next : StackHost R MB) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (reason : Refused)
    (run : v6.refused (ipMem R MB) (clearV4Host host) now cast p reason = ok next) :
    v6.refused (ipMem R MB) host now cast p reason = ok (restoreV4Host host next) := by
  unfold v6.refused at run ⊢
  obtain ⟨parsed, decode, run⟩ := Library.bind_ok_inv run
  refine refusedBind decode ?_
  cases parsed with
  | Err _ =>
    have same : clearV4Host host = next := Library.ok_inj run
    rw [← same]
    rfl
  | Ok header =>
    dsimp only at run ⊢
    cases tail : header.tail with
    | Ipsec _ _ | NoNext _ | Fragment _ =>
      rw [tail] at run
      dsimp only
      have same : clearV4Host host = next := Library.ok_inj run
      rw [← same]
      rfl
    | Upper protocol _ =>
      rw [tail] at run
      dsimp only
      by_cases control : protocol = v6.ICMP6
      · simp only [control, ↓reduceIte] at run ⊢
        have same : clearV4Host host = next := Library.ok_inj run
        rw [← same]
        rfl
      · simp only [control, ↓reduceIte] at run ⊢
        obtain ⟨message, parseMessage, run⟩ := Library.bind_ok_inv run
        refine refusedBind parseMessage ?_
        obtain ⟨packet, takePacket, run⟩ := Library.bind_ok_inv run
        refine refusedBind takePacket ?_
        obtain ⟨empty1, parseEmpty1, run⟩ := Library.bind_ok_inv run
        refine refusedBind parseEmpty1 ?_
        obtain ⟨empty2, parseEmpty2, run⟩ := Library.bind_ok_inv run
        refine refusedBind parseEmpty2 ?_
        exact v6_report_clearV4 host next now cast _ _ run

/-- The actual IPv6 datagram refusal preserves the routed path table and
retains an exact native optional ICMPv6 error frame. -/
theorem native_v6_refused_routed_taking {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {taken6 : Option U128} (fits : ({ v6 := taken6 } : TakenAddress).Fits6 e6)
    (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (clock : now.val = s.host.now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (reason : Refused)
    (accepted : ∃ pr pos, Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) (wire p.val) pr pos)
    (limit : limit6 (wire p.val) ≤ U32.max) :
    let handback : HandBack := match reason with | .Protocol => .noTransport | .Port => .noPort
    ∃ host' owe sg6,
      v6.refused (ipMem R MB) s.host now cast p reason = ok host' ∧
      (∀ gw, sg6 = some gw →
        ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst now.val (some gw.bv)) ∧
      let next := { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList }
      TakenStep (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) none sg6)
          (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
        (.handBack6 now.val (wire p.val) (castOf cast) handback owe) next ∧
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host' } next ∧
      host'.now = s.host.now ∧ redirOf host' = redirOf s.host := by
  intro handback
  by_cases normalMtu : 576 ≤ c.mtu.val
  · let sV6 : StackDriven.IpState R MB := { s with host := clearV4Host s.host }
    let qV6 : Whole.State := { q with paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) } }
    have origV6 : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 sV6 qV6 :=
      inv.toEvolvedV6Only.toEvolved (Or.inl normalMtu)
    obtain ⟨native, owe, sg6, qV6', post⟩ :=
      v6_refused_taking sV6 qV6 now fits cast p reason origV6 clock accepted limit
    let host' : StackHost R MB := restoreV4Host s.host native
    let next : Whole.State := { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList }
    obtain ⟨handed, stateEq⟩ := post.takes
    have qV6Eq : qV6' = { qV6.owe qV6.paths owe with errors6 := qV6.errors6 ++ (owe.map (fun _ => now.val)).toList } :=
      stateEq
    have core := post.core
    have redir : redirOf host' = redirOf s.host := by
      unfold redirOf host' restoreV4Host
      dsimp only
      rw [core.redirect4_src, core.redirect4_dst, core.redirect4_tos, core.redirect4_gw]
      rfl
    have step : TakenStep (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) none sg6)
          (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
        (.handBack6 now.val (wire p.val) (castOf cast) handback owe) next := by
      refine ⟨?_, rfl⟩
      rcases handed with emitted | ⟨empty, suppressed⟩
      · exact Or.inl emitted
      · refine Or.inr ⟨empty, ?_⟩
        rcases suppressed with noUnicast | ⟨frame, answer, noHop⟩
        · exact Or.inl noUnicast
        · refine Or.inr ⟨frame, answer, ?_⟩
          rintro ⟨hop, found⟩
          exact noHop ⟨hop, (firstHop_v6_filter_iff (st := q.paths) (by rfl)).mpr found⟩
    have checked := post.inv
    rw [qV6Eq] at checked
    have kept : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host' } next := {
      memLaws := checked.memLaws, within := checked.within, stored := checked.stored, cfgOk := inv.cfgOk
      pmax := checked.pmax.frame rfl rfl rfl, addr4 := checked.addr4, addr6 := checked.addr6
      groups4Len := checked.groups4Len, groups4Take := checked.groups4Take
      groups6Len := checked.groups6Len, groups6Take := checked.groups6Take
      last4 := inv.last4, last4Redir := inv.last4Redir
      redirGateway := fun hset => by
        change s.host.redirect4_set = true at hset
        change bcastHop4 e4 native.redirect4_gw = false
        rw [core.redirect4_gw]; exact inv.redirGateway hset
      routeCache := {
        last4_empty := inv.routeCache.last4_empty
        last6_valid := checked.routeCache.last6_valid }
      slots := checked.slots, owed := checked.owed
      icmpCountHalf := checked.icmpCountHalf, icmpSizeMtu := checked.icmpSizeMtu, icmpSizeMax := checked.icmpSizeMax
      owedWire := checked.owedWire, limit := checked.limit, limit4 := checked.limit4
      limitLeNow := checked.limitLeNow, nowBelowMax := checked.nowBelowMax
      paths := by rw [redir]; simpa [next, Whole.State.owe] using inv.paths
      ident4Valid := checked.ident4Valid, ident4Clock := checked.ident4Clock
      ident4Deadline := checked.ident4Deadline, sent4Ids := checked.sent4Ids
      heldNone := checked.heldNone
      routes4Len := checked.routes4Len, routes4Take := checked.routes4Take
      routes6Len := checked.routes6Len, routes6Take := checked.routes6Take
      expiry6Min := checked.expiry6Min, expiry4Min := checked.expiry4Min, agedLe := checked.agedLe
      slotsFrozen := checked.slotsFrozen, ringFrozen := checked.ringFrozen
      dataRoom := checked.dataRoom, reassemblyData4 := checked.reassemblyData4
      sound := checked.sound, v4Live := checked.v4Live
      pmtu := checked.pmtu, pmtu4 := checked.pmtu4, acquiring4 := checked.acquiring4
      sixLen := checked.sixLen, six := checked.six, sixValid := checked.sixValid, holdNone := checked.holdNone }
    refine ⟨host', owe, sg6, v6_refused_clearV4 s.host native now cast p reason post.refused_ok, ?_, step, kept, core.now, redir⟩
    intro gw selected
    simpa only [clock, sV6, clearV4Host] using post.route_ok gw selected
  · have low : c.mtu.val < 1280 := by omega
    obtain ⟨empty, zero⟩ := inv.toEvolvedV6Only.e6_nil_and_v6_len_zero_of_lt_1280 low
    obtain rfl : taken6 = none := by
      cases taken6 with
      | none => rfl
      | some _ => exact absurd empty (fits.router rfl)
    simp only [hostConfigTaking_none, takenStep_self] at accepted ⊢
    obtain ⟨addresses, read, _, _⟩ := inv.addr6
    have same := v6_refused_eq_host_of_v6_len_zero (ipMem R MB) s.host addresses now cast p reason read zero
    obtain ⟨pr, pos, packet⟩ := accepted
    have mono : s.host.limit.last.val / 100 ≤ now.val / 100 := by
      rw [clock]
      exact Nat.div_le_div_right inv.limitLeNow
    have past : ∀ t ∈ q.errors6.map (· / 100), t ≤ now.val / 100 := by
      intro t mem
      obtain ⟨x, belongs, rfl⟩ := List.mem_map.mp mem
      exact (inv.limit.past_le_last x belongs).trans mono
    have quiet : HandBack6 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none none) ipChoices
        now.val q.errors6 (wire p.val) (castOf cast != .unicast) handback none := by
      refine ⟨pr, pos, packet, ?_⟩
      dsimp only [handback]
      cases reason with
      | Protocol =>
        exact ⟨.headerError (.nextHeaderUnrecognized 0), none, (fun h => by cases h), (fun _ => ⟨0, rfl⟩),
          ⟨by decide, by decide, past, inv.limit.rate_limited, Or.inl (fun h => h)⟩, trivial⟩
      | Port =>
        exact ⟨.portUnreachable, none, (fun _ => rfl), (fun h => by cases h),
          ⟨by decide, by decide, past, inv.limit.rate_limited, Or.inl (fun h => h)⟩, trivial⟩
    have sameModel : { q.owe q.paths none with errors6 := q.errors6 ++ ((none : Option StackBoundary.Frame).map (fun _ => now.val)).toList } = q := by
      cases q
      simp [Whole.State.owe]
    refine ⟨s.host, none, none, same, (fun _ impossible => by cases impossible), ?_⟩
    refine ⟨Whole.StepHandBack6Facts.step ⟨Or.inl quiet, rfl⟩, ?_, rfl, rfl⟩
    rw [sameModel]
    exact inv

/-- The same with nothing taken in. -/
theorem native_v6_refused_routed_readbacks {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (clock : now.val = s.host.now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (reason : Refused)
    (accepted : ∃ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr pos)
    (limit : limit6 (wire p.val) ≤ U32.max) :
    let handback : HandBack := match reason with | .Protocol => .noTransport | .Port => .noPort
    ∃ host' owe sg6,
      v6.refused (ipMem R MB) s.host now cast p reason = ok host' ∧
      (∀ gw, sg6 = some gw →
        ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst now.val (some gw.bv)) ∧
      let next := { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList }
      Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
        (.handBack6 now.val (wire p.val) (castOf cast) handback owe) next ∧
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host' } next ∧
      host'.now = s.host.now ∧ redirOf host' = redirOf s.host := by
  have law := native_v6_refused_routed_taking (TakenAddress.fits6_none e6) inv now clock cast p reason
    (by rw [hostConfigTaking_none]; exact accepted) limit
  simpa only [hostConfigTaking_none, takenStep_self] using law

/-- The actual IPv6 datagram refusal preserves the routed path table and
retains an exact native optional ICMPv6 error frame. -/
theorem native_v6_refused_routed {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (clock : now.val = s.host.now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (reason : Refused)
    (accepted : ∃ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr pos)
    (limit : limit6 (wire p.val) ≤ U32.max) :
    let handback : HandBack := match reason with | .Protocol => .noTransport | .Port => .noPort
    ∃ host' owe sg6,
      v6.refused (ipMem R MB) s.host now cast p reason = ok host' ∧
      (∀ gw, sg6 = some gw →
        ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst now.val (some gw.bv)) ∧
      let next := { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList }
      Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
        (.handBack6 now.val (wire p.val) (castOf cast) handback owe) next ∧
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host' } next ∧
      host'.now = s.host.now := by
  obtain ⟨host', owe, sg6, call, route, step, inv', clock', _⟩ :=
    native_v6_refused_routed_readbacks inv now clock cast p reason accepted limit
  exact ⟨host', owe, sg6, call, route, step, inv', clock'⟩

/-- Lift actual native IPv6 refusal of a datagram to the routed upper
observation and retained state at the reached clock. -/
theorem ipNativeRoutedAt_refused_v6_datagram
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (which : Refused)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (nonempty : 0 < dg.packet.length) (version : byteAt (wire dg.packet.val) 0 / 16 = 6)
    (accepted : ∃ pr pos, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire dg.packet.val) pr pos)
    (limit : limit6 (wire dg.packet.val) ≤ U32.max)
    (hrefOf : refusal_of why = ok (some (dg, which)))
    (hAbv : tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)] =
      [.handBack (wire dg.packet.val) (IpLayerV4.castOf dg.link)
        (match which with | .Protocol => .noTransport | .Port => .noPort)]) :
    ∃ s'' es',
      (ipTakes R MB).refused s now why = ok s'' ∧
      IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) es' ∧
      OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es'
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now)
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) := by
  let mem := ipMem R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  obtain ⟨eff, _, htickPost⟩ := host_tick_val mem s.host now
  have htick_ok := htickPost.run
  have heff_v := htickPost.eff_val
  have htick_eq := htickPost.host_eq; subst htick_eq
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
  have hinvT := atSt.inv.with_now heff_ge (by have := atSt.inv.nowBelowMax; omega)
  obtain ⟨host', owe, sg6, refused, route, handBack, inv', nextNow⟩ :=
    native_v6_refused_routed hinvT eff rfl dg.link dg.packet which accepted limit
  let s' := { s with host := host' }
  let q0 := { st.q.owe st.q.paths owe with errors6 := st.q.errors6 ++ (owe.map (fun _ => eff.val)).toList }
  let st0 := { st with q := q0 }
  have clock : s'.host.now.val = eff.val := congrArg (fun n : U64 => n.val) nextNow
  obtain ⟨k4, k6, qa, hStepA, hInvA, hShapeA⟩ :=
    inv'.age_step eff.val (by change st.q.aged ≤ eff.val; rw [atSt.aged]; exact heff_ge)
      (by rw [clock])
  obtain ⟨b0, ver, nonEmptyRun, first, shift, verVal⟩ := ip_refused_version_ev dg.packet nonempty
  have ipv6 : ver = 6#u8 := UScalar.eq_of_val_eq (verVal.trans version)
  have hRefRun : (ipTakes R MB).refused s now why = ok s' :=
    ip_refused_step_ev s now eff _ host' why dg which b0 ver hrefOf htick_ok nonEmptyRun first shift
      (by simp only [ipv6, ↓reduceIte]; exact refused)
  let hb : HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
  let eva : IpNativeRoutedEv := .evolved (.normal (.age eff.val k4 k6))
  let wholeEv : Whole.Ev := .handBack6 eff.val (wire dg.packet.val) (castOf dg.link) hb owe
  let evr : IpNativeRoutedEv := .evolved (.routed wholeEv eff.val none sg6)
  have hRunsR : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [evr]) st0 := by
    refine atSt.runs.snoc ?_
    change IpNativeEvolvedStep c₀ st (.routed wholeEv eff.val none sg6) st0
    refine ⟨by simp [wholeEv, Whole.Ev.Reconfig], Or.inr rfl, (fun _ impossible => by cases impossible), ?_, q0, ?_, rfl⟩
    · intro gw selected
      rw [atSt.routes6Eq]
      exact route gw selected
    · rw [atSt.hostConfig_eq]
      cases which <;> exact handBack
  have hHost0 : st0.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase inv'.six
  have hRunsA : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [evr, eva]) { st with q := qa } := by
    rw [show l ++ [evr, eva] = (l ++ [evr]) ++ [eva] by simp]
    exact .snoc hRunsR ⟨qa, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
      change Whole.Step (st0.hostConfig c₀) ipChoices q0 _ qa
      rw [hHost0]; exact hStepA), rfl⟩
  have hRunInitR : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evr, eva]) { st with q := qa } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRunsA
  have hKeptR : Kept r RfcFormIpReading.ipReading (l ++ [evr, eva]) (h ++ [.above (.refusal why)]) :=
    kept_native_routed_append hRunInitR atSt.kept
      (by simp [ipNativeRoutedBelow, ipEvolvedBelow, eva, evr, wholeEv, Whole.whole, Machines.Rfc.ofSteps, tookBelow])
      (by rw [hAbv]; simp [ipNativeRoutedAbove, ipEvolvedAbove, eva, evr, wholeEv, Whole.whole, Machines.Rfc.ofSteps, hb]; cases which <;> rfl)
      (by simp [ipNativeRoutedUp, ipEvolvedUp, eva, evr, wholeEv, Whole.whole, Machines.Rfc.ofSteps, ups])
      (by simp [ipNativeRoutedDown, ipEvolvedDown, eva, evr, wholeEv, Whole.whole, Machines.Rfc.ofSteps, downs])
  have hAtR : r.At (r.clock l now) [evr, eva] := by
    intro x hx tx htx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> (change some eff.val = some tx at htx; injection htx with htx; omega)
  exact ⟨s', [evr, eva], hRefRun,
    ⟨c, e4, e6, r4, r6, { st with q := qa }, {
      cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
      runs := hRunsA, inv := hInvA
      clean6 := atSt.clean6.of_same_routes (by rw [hShapeA]; rfl)
      v6_entries := by rw [hShapeA]; exact atSt.v6_entries, kept := hKeptR
      now_eq := by
        rw [clock]
        rw [show l ++ [evr, eva] = (l ++ [evr]) ++ [eva] by simp, IpLayerTop.latest_append, IpLayerTop.latest_append,
          latest_singleton_some _ _ eff.val rfl, latest_singleton_some _ _ eff.val rfl, ← atSt.now_eq]; omega
      aged := by rw [hShapeA]; exact clock.symm }⟩, hAtR,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      hRunInitR hInvA.heldNone (fun f hf => by rw [← hMtu]; exact hInvA.owedWire f hf) hAtR⟩

end StackGlue.Poll
