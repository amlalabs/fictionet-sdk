import StackProofs.Top.Glue.PollNativeRoute4WrapCacheAlignment
import StackProofs.Top.Glue.PollNativeRoute4WrapStep

/-! Operative IPv4 static-route wrap transition (`IpEvolvedEv.routedWrap4`)
connecting `ipNative_route4_wrap_of_offered_header` and
`ipNativeEvolvedAt_wrap4_iff_cached_firstHop` directly to `IpNativeEvolvedStep`
(`PollNativeRoute4WrapStep` has its constructors):
1. Proves `ipNativeEvolvedAt_wrap4_operative`, retaining `.routed` whenever the
   cached-first-hop criterion already holds and selecting `.routedWrap4` with
   the pre-wrap native Redirect bound to `st.q.paths` when an off-link static
   route send has no matching persistent entry;
2. Proves `ipNativeEvolvedAt_wrap4_offlink_no_preexisting_entry`, witnessing an
   actual successful off-link static-route native `wrap` where `.routed` is
   impossible, `.routedWrap4` succeeds, and persistent lookup stays `none`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeRoute4OperativeWrap

variable {R MB : Usize}

/-- Unified operative IPv4 static-route wrap transition on `IpNativeEvolvedAt`:
* executes the exact native `(ipLayer R MB).wrap` with exact frame bytes,
  payload preservation, clock advance, and `LongestPrefixRoute4` at `st.q.aged`;
* preserves `IpNativeEvolvedInv`, `IpNativeStaticRoutes4Clean`, and the
  persistent route lookup `after.paths.route (sendKey req) = st.q.paths.route (sendKey req)`;
* retains the existing `.routed` event whenever the cached-first-hop criterion
  holds;
* uses `.routedWrap4` (binding `redirBefore = redirOf s.host` to `st.q.paths`)
  when an off-link static-route send has no matching persistent entry, covering
  both unchanged Redirect (`StaticRouteSendReplay`) and full-key Redirect
  eviction (`StaticRouteSendReplayEvict`). -/
theorem ipNativeEvolvedAt_wrap4_operative
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths) (installed : r4 ≠ [])
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (out : Slice U8) (size : out.length = hd.requested.bytes.val) :
    let req := sendOf rq (wire (out.val.drop hd.len.val))
    ∃ selected : Option U32, ∃ s' out' dg ev,
      let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) selected none) (senderOf c e4 e6 r4 r6 s.host.now rq)
      let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let send := Whole.Ev.send4 s'.host.now.val 0 req (.sent frame.nextHop [dg]) [frame] .sent
      let after := { st.q with
        paths := persistentPathsAfterWrap4 st.q.paths (redirOf s.host) (redirOf s'.host)
        sent4 := st.q.sent4 ++ [(s'.host.now.val, cfg.mdl, dg)] }
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧
      (wire out'.val).length = hd.requested.bytes.val ∧
      out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 req.destination) st.q.aged (selected.map UScalar.bv) ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' after ∧
      IpNativeStaticRoutes4Clean e4 r4 s' after.paths ∧
      after.paths.route (sendKey req) = st.q.paths.route (sendKey req) ∧
      IpNativeEvolvedStep c₀ st ev { st with q := after } ∧
      ipEvolvedBelow c₀ ev = [] ∧
      ipEvolvedAbove c₀ ev = [.send req] ∧
      ipEvolvedUp c₀ ev = [] ∧
      ipEvolvedDown c₀ ev = [.frame frame] ∧
      ipEvolvedTime c₀ ev = some s'.host.now.val ∧
      (((direct cfg req.ipv6 req.source req.destination = false →
            st.q.paths.route (sendKey req) = some ⟨sendKey req, frame.nextHop⟩) ∧
          ev = sendEv send s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) selected none) ∨
        (direct cfg req.ipv6 req.source req.destination = false ∧
          st.q.paths.route (sendKey req) ≠ some ⟨sendKey req, frame.nextHop⟩ ∧
          ((redirOf s'.host = redirOf s.host ∧ after.paths = st.q.paths ∧
              ev = .routedWrap4 send st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected (redirOf s.host) false) ∨
           (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
              redirOf s'.host = none ∧ st.q.owed = [] ∧
              after.paths = redirectEvictedPaths st.q.paths rs rd rt ∧
              after.paths.route (redirectPathKey rs rd rt) = none ∧
              ev = .routedWrap4 send st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected (some (rs, rd, rt, rg)) true)))) := by
  obtain ⟨selected, s', out', dg, wrap, outLen, bytes, payload, clock, longest,
      inv', cleanAfter, keyKept, branch⟩ :=
    ipNative_route4_wrap_of_offered_header atSt.inv atSt.aged destination header now out size
  let req := sendOf rq (wire (out.val.drop hd.len.val))
  let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) selected none) (senderOf c e4 e6 r4 r6 s.host.now rq)
  let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let send := Whole.Ev.send4 s'.host.now.val 0 req (.sent frame.nextHop [dg]) [frame] .sent
  let after := { st.q with
    paths := persistentPathsAfterWrap4 st.q.paths (redirOf s.host) (redirOf s'.host)
    sent4 := st.q.sent4 ++ [(s'.host.now.val, cfg.mdl, dg)] }
  have hRedirBound : ∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) →
      st.q.paths.route (redirectPathKey rs rd rt) =
        some ⟨redirectPathKey rs rd rt, natBytes 4 rg.val⟩ :=
    fun rs rd rt rg hred => (atSt.inv.paths.inForce rs rd rt rg hred)
  have hLongestSt : LongestPrefixRoute4 (st.routes4.map toSpecRoute4) (addr4 req.destination)
      st.q.aged (selected.map UScalar.bv) := by
    rw [atSt.routes4Eq]; exact longest
  have hHostCfg : hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) selected none)
      (senderOf c e4 e6 r4 r6 s.host.now rq) = cfg := by rw [atSt.hostConfig_eq]
  have hTaking : ∃ at_ : U64, at_.val = st.q.aged ∧
      st.Taking c₀ at_ (senderOf c e4 e6 r4 r6 s.host.now rq) none :=
    ⟨s.host.now, atSt.aged.symm, atSt.sender_taking⟩
  obtain ⟨hB, hA, hU, hD, hT⟩ := sendEv_reads (c₀ := c₀) (ev := send) (clock := s.host.now)
    (address := senderOf c e4 e6 r4 r6 s.host.now rq) (sg4 := selected) (sg6 := none)
  by_cases hCached : direct cfg req.ipv6 req.source req.destination = false →
      st.q.paths.route (sendKey req) = some ⟨sendKey req, frame.nextHop⟩
  · -- Retain the existing operative `.routed` event when cached-first-hop holds.
    have hStepRouted : IpNativeEvolvedStep c₀ st (sendEv send s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) selected none)
        { st with q := after } := by
      have view := clean.pathView_eq installed
      have hWhole : Whole.Step cfg ipChoices st.q send after := by
        have hRestored : ∃ transient routes, Whole.Step cfg ipChoices st.q send transient ∧
            after = { transient with paths := { transient.paths with routes := routes } } ∧
            ∀ entry ∈ routes, entry ∈ st.q.paths.routes := by
          rcases branch with ⟨_, _, replay⟩ | ⟨rs, rd, rt, rg, hred, _, _, _, _, replay⟩
          · obtain ⟨transient, hst, hres⟩ := replay
            exact ⟨transient, st.q.paths.routes, by simpa only [view] using hst, hres, fun _ m => m⟩
          · obtain ⟨transient, hst, hres⟩ := replay
            refine ⟨transient, (redirectEvictedPaths st.q.paths rs rd rt).routes, ?_, hres, ?_⟩
            · rw [← hred, view] at hst; exact hst
            · intro entry mem; exact (List.mem_filter.mp mem).1
        obtain ⟨transient, routes, hst, hres, hsub⟩ := hRestored
        obtain ⟨paths, facts⟩ := Whole.step_send4_facts hst
        obtain ⟨keep, mayForget, built, valid, fits⟩ := facts.send
        have pathsEq : transient.paths = paths := congrArg Whole.State.paths facts.state_eq
        have hcache := valid.2.2.1
        have changed : after.paths = { paths with routes := routes } := by rw [hres, pathsEq]
        have newCache : CacheAfterSend cfg st.q.paths (sendKey req) frame.nextHop after.paths := by
          refine ⟨?_, ?_, ?_, ?_, fun rem => by rw [keyKept]; exact hCached rem⟩
          · rw [changed]; exact hcache.1
          · rw [changed]; exact hcache.2.1
          · rw [changed]; exact hcache.2.2.1
          · intro entry mem; rw [changed] at mem; exact Or.inl (hsub entry mem)
        have afterEq : after = { st.q with paths := after.paths, sent4 := st.q.sent4 ++ [(s'.host.now.val, cfg.mdl, dg)] } := by
          rw [changed, hres, pathsEq, facts.state_eq]
        exact Whole.StepSend4Facts.step ⟨facts.not_local_error,
          ⟨keep, mayForget, built, ⟨valid.1, valid.2.1, newCache, valid.2.2.2⟩, fits⟩,
          facts.hands_link, facts.result_up, facts.ident_unique, afterEq⟩
      apply atSt.step_send (by simp [send, Whole.Ev.Reconfig]) rfl rfl ?_ (fun _ bad => by cases bad) hWhole
      intro gw hgw
      refine ⟨addr4 req.destination, ?_⟩
      rw [← atSt.aged]
      rw [hgw, Option.map_some] at longest
      exact longest
    exact ⟨selected, s', out', dg, sendEv send s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) selected none,
      wrap, outLen, bytes, payload, clock, longest, inv', cleanAfter clean, keyKept, hStepRouted,
      hB, hA, hU, hD, hT, Or.inl ⟨hCached, rfl⟩⟩
  · -- Off-link static-route send with no matching persistent entry: emit `.routedWrap4`.
    have hRemote : direct cfg req.ipv6 req.source req.destination = false := by
      cases hd_b : direct cfg req.ipv6 req.source req.destination with
      | false => rfl
      | true => exfalso; exact hCached (fun h => by rw [hd_b] at h; cases h)
    have hNoMatch : st.q.paths.route (sendKey req) ≠ some ⟨sendKey req, frame.nextHop⟩ :=
      fun heq => hCached (fun _ => heq)
    rcases branch with ⟨hSameRedir, hSamePaths, hReplay⟩ |
        ⟨rs, rd, rt, rg, hRedWas, hRedGone, hQuiet, hPathsEv, hGoneKey, hReplayEv⟩
    · have hStep := ipNativeEvolvedStep_routedWrap4_of_replay (c₀ := c₀) hTaking
        hLongestSt hRedirBound (by rw [hHostCfg]; exact hReplay)
      exact ⟨selected, s', out', dg, .routedWrap4 send st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected (redirOf s.host) false,
        wrap, outLen, bytes, payload, clock, longest, inv', cleanAfter clean, keyKept, hStep,
        rfl, rfl, rfl, rfl, rfl,
        Or.inr ⟨hRemote, hNoMatch, Or.inl ⟨hSameRedir, hSamePaths, rfl⟩⟩⟩
    · have hStep := ipNativeEvolvedStep_routedWrap4_of_replay_evict (c₀ := c₀) hTaking
        hLongestSt (hRedirBound rs rd rt rg hRedWas) hQuiet (by rw [hHostCfg]; exact hReplayEv)
        hGoneKey keyKept
      exact ⟨selected, s', out', dg,
        .routedWrap4 send st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected (some (rs, rd, rt, rg)) true,
        wrap, outLen, bytes, payload, clock, longest, inv', cleanAfter clean, keyKept, hStep,
        rfl, rfl, rfl, rfl, rfl,
        Or.inr ⟨hRemote, hNoMatch,
          Or.inr ⟨rs, rd, rt, rg, hRedWas, hRedGone, hQuiet, hPathsEv, hGoneKey, rfl⟩⟩⟩

/-- Explicit off-link static-route wrap witness with no preexisting persistent
cache entry (`st.q.paths.route (sendKey req) = none`):
* executes the actual successful native `(ipLayer R MB).wrap`;
* proves the older `.routed` step is impossible on the native persistent post-state;
* proves `.routedWrap4` succeeds with exact longest-prefix route, wire frame,
  and pre-state Redirect binding;
* proves persistent lookup at `sendKey req` remains `none` (never claiming a
  cache entry survived when native did not keep it), and clears `redirectPathKey`
  whenever native evicted an active Redirect. -/
theorem ipNativeEvolvedAt_wrap4_offlink_no_preexisting_entry
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths) (installed : r4 ≠ [])
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (out : Slice U8) (size : out.length = hd.requested.bytes.val)
    (remote : direct (sendHost c e4 e6 st.groups4 st.groups6 r4 r6 s.host.now rq)
      (sendOf rq (wire (out.val.drop hd.len.val))).ipv6
      (sendOf rq (wire (out.val.drop hd.len.val))).source
      (sendOf rq (wire (out.val.drop hd.len.val))).destination = false)
    (noEntry : st.q.paths.route (sendKey (sendOf rq (wire (out.val.drop hd.len.val)))) = none) :
    let req := sendOf rq (wire (out.val.drop hd.len.val))
    ∃ selected : Option U32, ∃ s' out' dg evicted,
      let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let send := Whole.Ev.send4 s'.host.now.val 0 req (.sent frame.nextHop [dg]) [frame] .sent
      let after := { st.q with
        paths := persistentPathsAfterWrap4 st.q.paths (redirOf s.host) (redirOf s'.host)
        sent4 := st.q.sent4 ++ [(s'.host.now.val, (hostOf c e4 e6 st.groups4 st.groups6).mdl, dg)] }
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      (wire out'.val).length = hd.requested.bytes.val ∧
      out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 req.destination) st.q.aged (selected.map UScalar.bv) ∧
      ¬ IpNativeEvolvedStep c₀ st (sendEv send s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) selected none) { st with q := after } ∧
      IpNativeEvolvedStep c₀ st
        (.routedWrap4 send st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected (redirOf s.host) evicted) { st with q := after } ∧
      after.paths.route (sendKey req) = none ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' after ∧
      IpNativeStaticRoutes4Clean e4 r4 s' after.paths ∧
      ((evicted = false ∧ redirOf s'.host = redirOf s.host ∧ after.paths = st.q.paths) ∨
       (evicted = true ∧ ∃ rs rd rt rg,
          redirOf s.host = some (rs, rd, rt, rg) ∧ redirOf s'.host = none ∧
          after.paths = redirectEvictedPaths st.q.paths rs rd rt ∧
          after.paths.route (redirectPathKey rs rd rt) = none)) := by
  obtain ⟨selected, s', out', dg, ev, wrap, _, bytes, payload, clock, longest,
      inv', clean', keyKept, stepEv, _, _, _, _, _, evKind⟩ :=
    ipNativeEvolvedAt_wrap4_operative atSt clean installed destination header now out size
  let req := sendOf rq (wire (out.val.drop hd.len.val))
  let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) selected none) (senderOf c e4 e6 r4 r6 s.host.now rq)
  let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let send := Whole.Ev.send4 s'.host.now.val 0 req (.sent frame.nextHop [dg]) [frame] .sent
  let after := { st.q with
    paths := persistentPathsAfterWrap4 st.q.paths (redirOf s.host) (redirOf s'.host)
    sent4 := st.q.sent4 ++ [(s'.host.now.val, cfg.mdl, dg)] }
  have hDirCfg : direct cfg req.ipv6 req.source req.destination = false := by
    have hEq : direct cfg req.ipv6 req.source req.destination =
        direct (sendHost c e4 e6 st.groups4 st.groups6 r4 r6 s.host.now rq) req.ipv6 req.source req.destination := rfl
    rw [hEq]; exact remote
  have hNoRouted : ¬ IpNativeEvolvedStep c₀ st (sendEv send s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) selected none)
      { st with q := after } := by
    intro hR
    obtain ⟨modeled, hWhole, hEq⟩ := sendEv_step_inv rfl hR
    have hSame : modeled = after := (congrArg IpEvolvedState.q hEq).symm
    rw [hSame, atSt.hostConfig_eq] at hWhole
    obtain ⟨paths, facts⟩ := Whole.step_send4_facts hWhole
    obtain ⟨_, _, _, valid, _⟩ := facts.send
    have hPathsEq : after.paths = paths := congrArg Whole.State.paths facts.state_eq
    have hCached := valid.2.2.1.2.2.2.2 hDirCfg
    rw [← hPathsEq, keyKept, noEntry] at hCached
    cases hCached
  have hAfterNone : after.paths.route (sendKey req) = none := keyKept.trans noEntry
  rcases evKind with ⟨hC, _⟩ | ⟨_, _, branch⟩
  · have hSome := hC hDirCfg; rw [noEntry] at hSome; cases hSome
  · rcases branch with ⟨hSameRedir, hSamePaths, rfl⟩ |
        ⟨rs, rd, rt, rg, hRedWas, hRedGone, _, hPathsEv, hGoneKey, rfl⟩
    · exact ⟨selected, s', out', dg, false, wrap, bytes, payload, clock, longest,
        hNoRouted, stepEv, hAfterNone, inv', clean', Or.inl ⟨rfl, hSameRedir, hSamePaths⟩⟩
    · refine ⟨selected, s', out', dg, true, wrap, bytes, payload, clock, longest,
        hNoRouted, ?_, hAfterNone, inv', clean',
        Or.inr ⟨rfl, rs, rd, rt, rg, hRedWas, hRedGone, hPathsEv, hGoneKey⟩⟩
      rw [hRedWas] at stepEv ⊢; exact stepEv

end NativeRoute4OperativeWrap

#print axioms ipNativeEvolvedAt_wrap4_operative
#print axioms ipNativeEvolvedAt_wrap4_offlink_no_preexisting_entry

end StackGlue.Poll
