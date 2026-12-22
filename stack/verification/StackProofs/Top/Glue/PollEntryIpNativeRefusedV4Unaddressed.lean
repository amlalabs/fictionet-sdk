import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- IPv4 address classification uses the actual addresses and link cast
when the low device MTU falls below the ConfigOk range. -/
theorem ipNative_v4_unaddressed_classification
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (low : c.mtu.val < 576)
    {p : List UInt8} (headerFits : 20 ≤ p.length) {src dst : U32}
    (srcEq : src.val = v4Src p) (dstEq : dst.val = v4Dst p)
    (link : fictionet_interface_packets.LinkCast)
    (unaddressed : ¬ Addressed4 (hostOf c e4 e6 g4 g6) p (castOf link))
    (plain4 : c.any_ip = false ∨ r4 = []) :
    v4.Host.addressed4 (ipMem R MB) s.host src dst link = ok .Not := by
  have cfg576 := inv.cfgOk.liftConfigOk_576 low
  obtain ⟨kind, ran, spec⟩ := ok_of_spec
    (addressed4_none_taken (ipMem R MB) rfl cfg576 s.host rfl inv.cfgEq inv.routes4Take plain4 inv.addr4 inv.addr6
      inv.groups4Len inv.groups4Take src dst link)
  have classified := addressed4_iff_spec { c with mtu := 576#usize } e4 e6 g4 g6 cfg576 p
    headerFits src dst srcEq dstEq link
  rw [← spec] at classified
  have noMatch : kind = .Not := by
    by_contra found
    exact unaddressed ((hostOf_with_mtu_addressed4 c 576#usize e4 e6 g4 g6 p (castOf link)).mp
      (classified.1.mp found))
  exact noMatch ▸ ran

/-- A native IPv4 transport refusal on an unaddressed datagram leaves the
host unchanged. Address classification suppresses the ICMP response. -/
theorem ipNative_v4_refused_unaddressed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (low : c.mtu.val < 576)
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (unaddressed : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (plain4 : c.any_ip = false ∨ r4 = []) :
    v4.refused (ipMem R MB) s.host now link p why = ok s.host := by
  obtain ⟨parsed, taken, info⟩ := ok_of_spec (taken_spec p)
  cases parsed with
  | none => unfold v4.refused; rw [taken, bind_ok]
  | some header =>
    obtain ⟨wellFormed, _, _, _, _, total, _, _, _, _, _, _, _, src, dst⟩ := info
    have classified := ipNative_v4_unaddressed_classification (plain4 := plain4) inv low wellFormed.1 src dst link unaddressed
    have suppress : v4.may_report4 header.source .Not link = ok false := by
      obtain ⟨top, shift, _⟩ := ok_of_spec
        (show header.source >>> 24#i32 ⦃ n => n.val = header.source.val / 2 ^ 24 ⦄ by
          step as ⟨n, hn, _⟩; rw [hn, Nat.shiftRight_eq_div_pow])
      obtain ⟨_, shift28, _⟩ := ok_of_spec
        (show header.source >>> 28#i32 ⦃ n => n.val = header.source.val / 2 ^ 28 ⦄ by
          step as ⟨n, hn, _⟩; rw [hn, Nat.shiftRight_eq_div_pow])
      cases link <;> simp [v4.may_report4, shift, shift28, bind_ok]
    have bounded : header.total_len.val ≤ p.length := by
      rw [total]
      exact wellFormed.fields.total_le_len.trans (wire_length p.val).le
    obtain ⟨trimmed, trim, _⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          p { «end» := header.total_len } ⦃ _ => True ⦄ by
      step)
    unfold v4.refused
    rw [taken, bind_ok]
    by_cases icmp : header.protocol = v4.ICMP
    · simp [icmp]
    · simp only [icmp, ↓reduceIte]
      cases why <;> rw [bind_ok, trim, bind_ok, v4.report, classified, bind_ok, suppress, bind_ok]
        <;> simp only [Bool.false_eq_true, ↓reduceIte]

/-- A datagram delivered during IPv4 acquisition can be refused with the
actual clock advance and without enqueuing a reply. -/
theorem ipNativeEvolvedAt_refused_v4_unaddressed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (which : Refused)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hlt : c₀.mtu.val < 576)
    (nonempty : 0 < dg.packet.length) (version : byteAt (wire dg.packet.val) 0 / 16 = 4)
    (unaddressed : ¬ Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire dg.packet.val) (castOf dg.link))
    (hrefOf : refusal_of why = ok (some (dg, which)))
    (hAbv : tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)] =
      [.handBack (wire dg.packet.val) (IpLayerV4.castOf dg.link)
        (match which with | .Protocol => .noTransport | .Port => .noPort)])
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ s'' es',
      (ipTakes R MB).refused s now why = ok s'' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) es' ∧
      OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es'
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) := by
  let mem := ipMem R MB
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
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
  obtain ⟨k4, k6, qa, hStepA, hInvA, hShapeA⟩ :=
    hinvT.age_step eff.val (by rw [atSt.aged]; exact heff_ge) (le_refl _)
  have silent := ipNative_v4_refused_unaddressed (plain4 := plain4) hinvT
    (show c.mtu.val < 576 by rwa [hMtu]) eff dg.link dg.packet which unaddressed
  obtain ⟨b0, ver, nonEmptyRun, first, shift, verVal⟩ := ip_refused_version_ev dg.packet nonempty
  have ipv4 : ver ≠ 6#u8 := by
    intro ipv6
    rw [version, ipv6] at verVal
    cases verVal
  have hRefRun : (ipTakes R MB).refused s now why = ok { s with host := { s.host with now := eff } } :=
    ip_refused_step_ev s now eff _ _ why dg which b0 ver hrefOf htick_ok nonEmptyRun first shift
      (by simp only [ipv4, ↓reduceIte]; exact silent)
  let hb : HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
  have hStepR : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices qa
      (.handBack4 eff.val (wire dg.packet.val) (castOf dg.link) hb []) qa :=
    ⟨Or.inl rfl, by simp⟩
  let eva : IpEvolvedEv := .normal (.age eff.val k4 k6)
  let evr : IpEvolvedEv := .normal (.handBack4 eff.val (wire dg.packet.val) (castOf dg.link) hb [])
  have hRunsA := atSt.snoc_normal hStepA (by simp [Whole.Ev.Reconfig])
  have hHostA : ({ st with q := qa } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hInvA.six (hInvA.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hInvA.loopback hInvA.timeout4
  have hRunsR : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [eva, evr]) { st with q := qa } := by
    rw [show l ++ [eva, evr] = (l ++ [eva]) ++ [evr] by simp]
    exact .snoc hRunsA ⟨id, qa, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
      change Whole.Step (({ st with q := qa } : IpEvolvedState).hostConfig c₀) ipChoices qa _ qa
      rw [hHostA]; exact hStepR), rfl⟩
  have hRunInitR : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [eva, evr]) { st with q := qa } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRunsR
  have hKeptR : Kept r RfcFormIpReading.ipReading (l ++ [eva, evr]) (h ++ [.above (.refusal why)]) :=
    kept_native_evolved_append hRunInitR atSt.kept
      (by simp [ipEvolvedBelow, eva, evr, Whole.whole, Machines.Rfc.ofSteps, tookBelow])
      (by rw [hAbv]; simp [ipEvolvedAbove, eva, evr, Whole.whole, Machines.Rfc.ofSteps, hb]; cases which <;> rfl)
      (by simp [ipEvolvedUp, eva, evr, Whole.whole, Machines.Rfc.ofSteps, ups])
      (by simp [ipEvolvedDown, eva, evr, Whole.whole, Machines.Rfc.ofSteps, downs])
  have hAtR : r.At (r.clock l now) [eva, evr] := by
    intro x hx tx htx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> (change some eff.val = some tx at htx; injection htx with htx; omega)
  exact ⟨{ s with host := { s.host with now := eff } }, [eva, evr], hRefRun,
    ⟨c, e4, e6, r4, r6, { st with q := qa }, {
      cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
      runs := hRunsR, inv := hInvA, v6_entries := by rw [hShapeA]; exact atSt.v6_entries, kept := hKeptR
      now_eq := by
        change eff.val = _
        rw [show l ++ [eva, evr] = (l ++ [eva]) ++ [evr] by simp, IpLayerTop.latest_append, IpLayerTop.latest_append,
          latest_singleton_some _ _ eff.val rfl, latest_singleton_some _ _ eff.val rfl, ← atSt.now_eq]; omega
      aged := by rw [hShapeA] }⟩, hAtR,
    ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      hRunInitR hInvA.heldNone (fun f hf => by rw [← hMtu]; exact hInvA.owedWire f hf) hAtR⟩

#print axioms ipNative_v4_unaddressed_classification
#print axioms ipNative_v4_refused_unaddressed
#print axioms ipNativeEvolvedAt_refused_v4_unaddressed

end StackGlue.Poll
