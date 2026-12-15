import StackProofs.Top.Glue.PollEntryIpConfiguredHeader
import StackProofs.Top.Glue.PollEntryIpConfiguredPrepare

/-! Top-level configured IP egress specification (`MeetsRfc.header` and
`prepare`/`emit`/`unsent`/`deferred`/`unblocked`/`lower_progress`/`wake`/
`quiet_end`) against live effective static routes `r4`/`r6` and exact native
next-hop readback (`ConfiguredHop4`/`ConfiguredHop6`), with zero frozen
empty-route precondition.

The conditional monotonic-clock guards at the two native `Host.set_now` call
sites (`wrap` for IPv6 when `r6 ≠ []`, and `prepare` when `r4 ≠ [] ∨ r6 ≠ []`)
are discharged at public poll calls from `LowerStackReady` and
`s.last_now ≤ facade.MAX_INSTANT_MS`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerFrontFitting IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredIpSend

variable {R MB : Usize}

/-- Unified configured IP `prepare`/`emit`/`unsent`/`deferred`/`unblocked`/
`lower_progress`/`wake`/`quiet_end` postcondition on `IpConfiguredSendInv`
with arbitrary live static routes `r4`/`r6`. -/
structure ConfiguredIpPrepareAction
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (o : Option (layer.Header (Frame U32)))
    (s' : StackDriven.IpState R MB) (q' : Whole.State)
    (ds : List StackBoundary.Frame) (expiredCount : Nat) : Prop where
  post : ConfiguredPreparePost c e4 e6 r4 r6 g4 g6 s q now o s' q' ds expiredCount
  emit_front : ∀ hd, o = some hd →
    ∃ f rest, q'.owed = f :: rest ∧
      hd.len.val = f.bytes.length ∧ hd.len.val ≤ c.mtu.val ∧
      addrOf hd.requested.next_hop = f.nextHop ∧
      hd.requested.bytes.val = f.bytes.length ∧
      hd.requested.tos.val = f.tos ∧ hd.least.val = 0 ∧
      (∀ (out : Slice U8), out.length = hd.len.val →
        ∃ s'' out' q'',
          ConfiguredEmitPost c e4 e6 r4 r6 g4 g6 s' q' now f rest out s'' out' q'' ∧
          (s'.host.now.val = max (Machines.callTime now) s.host.now.val →
            IpSendLast6Fresh r6 s'')) ∧
      (∀ (why : SendRefusal),
        ∃ s'' q'',
          ConfiguredUnsentPost c e4 e6 r4 r6 g4 g6 s' q' now why f rest s'' q'' ∧
          IpSendLast6Fresh r6 s'') ∧
      (∃ d, (ipLayer R MB).deferred s' now = ok { s' with deferred_at := d, retry := none } ∧
        d.val = max (Machines.callTime now) s'.host.now.val ∧
        IpSendLast6Fresh r6 { s' with deferred_at := d, retry := none } ∧
        IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s' with deferred_at := d, retry := none } q')
  unblocked_ok :
    (ipLayer R MB).unblocked s' = ok { s' with deferred_at := core.num.U64.MAX, retry := none } ∧
    IpSendLast6Fresh r6 { s' with deferred_at := core.num.U64.MAX, retry := none } ∧
    IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s' with deferred_at := core.num.U64.MAX, retry := none } q'
  lower_progress_ok :
    ∃ s'', (ipLayer R MB).lower_progress s' = ok s'' ∧ s''.host = s'.host ∧
      IpSendLast6Fresh r6 s'' ∧ IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s'' q'
  wake_ok : ∃ w : U64, WakePost (ipMem R MB) s' q' w
  quiet_end : o = none → ¬ DeferredNow s' now →
    ∀ w : U64, (ipLayer R MB).wake s' = ok w → w.val = U64.max →
      q'.reasm = [] ∧ s'.host.want_wake = core.num.U64.MAX ∧
      s'.host.icmp.len = 0#usize ∧ icmp.Icmp.front (ipMem R MB) s'.host.icmp = ok none

/-- Exact configured `prepare`/`emit`/`unsent`/`deferred` clause on
`IpConfiguredSendInv` with arbitrary live static routes `r4`/`r6`. -/
theorem ipConfiguredSend_prepare_clause
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (now : U64)
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hMono : r4 ≠ [] ∨ r6 ≠ [] → s.host.now.val ≤ Machines.callTime now) :
    ∃ o s' q' ds expiredCount,
      ConfiguredIpPrepareAction c e4 e6 r4 r6 g4 g6 s q now o s' q' ds expiredCount := by
  obtain ⟨o, s', q', ds, expiredCount, hp⟩ :=
    ipConfiguredSendInv_prepare_native now hinv hinv6 hMono
  have hunb := ipConfiguredSendInv_unblocked_native hp.inv
  have hlp := ipConfiguredSendInv_lower_progress_native hp.inv
  refine ⟨o, s', q', ds, expiredCount, {
    post := hp
    emit_front := fun hd ho => by
      have hnd : ¬ DeferredNow s' now := fun hdef => by
        have := hp.deferred_none hdef; rw [ho] at this; cases this
      cases hq' : q'.owed with
      | nil =>
        have := hp.owed_nil_none hq'; rw [ho] at this; cases this
      | cons f rest =>
        obtain ⟨hd', hsome, hlen, hmtu, hnh, hbytes, htos, hleast, _⟩ :=
          hp.front f rest hq' hnd
        rw [ho] at hsome; injection hsome with hdeq; subst hdeq
        refine ⟨f, rest, rfl, hlen, hmtu, hnh, hbytes, htos, hleast, ?_, ?_, ?_⟩
        · intro out hout
          obtain ⟨s'', out', q'', hemit⟩ :=
            ipConfiguredSendInv_emit_native now out hp.inv hq' (by omega)
          refine ⟨s'', out', q'', hemit, fun hmoved => ?_⟩
          have hle : Machines.callTime now ≤ s'.host.now.val := by rw [hmoved]; exact Nat.le_max_left _ _
          exact hemit.last6_fresh hp.last6_fresh hle
        · intro why
          obtain ⟨s'', q'', hunsent⟩ := ipConfiguredSendInv_unsent_native now why hp.inv hq'
          exact ⟨s'', q'', hunsent, hunsent.last6_fresh hp.last6_fresh⟩
        · obtain ⟨d, hdef, hdval, hfr, hinvD⟩ := ipConfiguredSendInv_deferred_native now hp.inv
          exact ⟨d, hdef, hdval, hfr hp.last6_fresh, hinvD⟩
    unblocked_ok := ⟨hunb.1, hunb.2.1 hp.last6_fresh, hunb.2.2⟩
    lower_progress_ok := by
      obtain ⟨s'', hrun, hhost, hfr, hinvL⟩ := hlp
      exact ⟨s'', hrun, hhost, hfr hp.last6_fresh, hinvL⟩
    wake_ok := ipConfiguredSendInv_wake_native hp.inv
    quiet_end := fun ho hnd w hw hmax =>
      ipConfiguredSendInv_quiet_end hp.inv (hp.none_owed_nil ho hnd) hw hmax }⟩

/-- Exact configured `MeetsRfc.header` clause on `IpConfiguredSendInv` with
arbitrary live static routes `r4`/`r6`, silently aging the PMTU model to
`s.host.now` so callers do not need a separate `q.aged = s.host.now.val`
precondition. -/
theorem ipConfiguredSend_header_clause
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (hFresh : IpSendLast6Fresh r6 s) (rq : IpSend U32 Unit) :
    ∃ keep4 keep6 qa o,
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.age s.host.now.val keep4 keep6) qa ∧
      ConfiguredHeaderPost c e4 e6 r4 r6 g4 g6 s qa rq o := by
  obtain ⟨keep4, keep6, qa, hStep, hqaEq, hinvA⟩ :=
    ipConfiguredSendInv_age hinv s.host.now.val hinv.agedLe le_rfl
  obtain ⟨o, hpost⟩ := ipConfiguredSendInv_header_exact hinvA hFresh (by rw [hqaEq]) rq
  exact ⟨keep4, keep6, qa, o, hStep, hpost⟩

/-- Configured `header`/`wrap` immediately after a configured `prepare` step,
requiring zero external `IpSendLast6Fresh` or `q.aged` precondition because
`prepare` unconditionally establishes `IpSendLast6Fresh r6 s'`. -/
theorem ipConfiguredSend_header_after_prepare
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s s' : StackDriven.IpState R MB} {q q' : Whole.State} {now : U64}
    {o : Option (layer.Header (Frame U32))} {ds : List StackBoundary.Frame} {expiredCount : Nat}
    (hprep : ConfiguredIpPrepareAction c e4 e6 r4 r6 g4 g6 s q now o s' q' ds expiredCount)
    (rq : IpSend U32 Unit) :
    ∃ keep4 keep6 qa oh,
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q' (.age s'.host.now.val keep4 keep6) qa ∧
      ConfiguredHeaderPost c e4 e6 r4 r6 g4 g6 s' qa rq oh :=
  ipConfiguredSend_header_clause hprep.post.inv hprep.post.last6_fresh rq

/-- Public-poll monotonic-clock helper: any `now` with `s.last_now.val ≤ now.val`
at a `LowerStackReady` stack satisfies `s.ip.host.now.val ≤ Machines.callTime now`. -/
theorem ip_clock_le_callTime_at_poll
    {s : Stack R MB} {now : U64}
    (ready : LowerStackReady s) (publicTime : s.last_now ≤ facade.MAX_INSTANT_MS)
    (hnow : s.last_now.val ≤ now.val) :
    s.ip.host.now.val ≤ Machines.callTime now := by
  have h1 := ip_clock_le_callTime_of_lowerStackReady ready publicTime
  have hM : facade.MAX_INSTANT_MS.val = 9223372036854775 := by
    unfold facade.MAX_INSTANT_MS; rfl
  have hT : s.last_now.val ≤ 9223372036854775 := by rw [← hM]; exact publicTime
  have hU : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  unfold Machines.callTime at h1 ⊢
  omega

/-- Configured `prepare`/`emit`/`unsent`/`deferred` at a public poll call,
discharging the monotonic-clock guard from `LowerStackReady` and
`s.last_now ≤ facade.MAX_INSTANT_MS`. -/
theorem ipConfiguredSend_prepare_at_poll_now
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {st : Stack R MB} {q : Whole.State} {now : U64}
    (ready : LowerStackReady st) (publicTime : st.last_now ≤ facade.MAX_INSTANT_MS)
    (hnow : st.last_now.val ≤ now.val)
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 st.ip q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm) :
    ∃ o s' q' ds expiredCount,
      ConfiguredIpPrepareAction c e4 e6 r4 r6 g4 g6 st.ip q now o s' q' ds expiredCount :=
  ipConfiguredSend_prepare_clause now hinv hinv6
    (fun _ => ip_clock_le_callTime_at_poll ready publicTime hnow)

/-- Configured `header`/`wrap` at a public poll call, discharging the IPv6
`wrap` monotonic-clock guard from `LowerStackReady` and
`st.last_now ≤ facade.MAX_INSTANT_MS`. -/
theorem ipConfiguredSend_header_at_poll_now
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {st : Stack R MB} {q : Whole.State} {now : U64}
    (ready : LowerStackReady st) (publicTime : st.last_now ≤ facade.MAX_INSTANT_MS)
    (hnow : st.last_now.val ≤ now.val)
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 st.ip q)
    (hFresh : IpSendLast6Fresh r6 st.ip) (rq : IpSend U32 Unit) :
    ∃ keep4 keep6 qa o,
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.age st.ip.host.now.val keep4 keep6) qa ∧
      ConfiguredHeaderPost c e4 e6 r4 r6 g4 g6 st.ip qa rq o ∧
      (∀ hd, o = .Now hd → ∀ (out : Slice U8), out.length = hd.len.val + rq.payload.val →
        ∃ s' out' q',
          (ipLayer R MB).wrap st.ip now rq out = ok (s', out') ∧
          out'.length = out.length ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          s'.host.now.val = max (Machines.callTime now) st.ip.host.now.val ∧
          IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s' q') := by
  obtain ⟨keep4, keep6, qa, o, hStep, hpost⟩ := ipConfiguredSend_header_clause hinv hFresh rq
  refine ⟨keep4, keep6, qa, o, hStep, hpost, fun hd ho out hout => ?_⟩
  have hNow := hpost.now hd ho
  have hClock : st.ip.host.now.val ≤ Machines.callTime now :=
    ip_clock_le_callTime_at_poll ready publicTime hnow
  obtain ⟨s', out', q', hwrap, hlen, hdrop, hnow', _, _, _, _, _, hinv'⟩ :=
    hNow.2.2.2.2.2.2.1 now out (by cases rq.destination <;> [exact trivial; exact fun _ => hClock]) hout
  exact ⟨s', out', q', hwrap, hlen, hdrop, hnow', hinv'⟩

/-- Full configured IP egress cycle starting from `IpConfiguredSendInv` (zero
empty-route, `IpSendLast6Fresh`, or `aged` precondition) at a public poll clock
`now`: runs `prepare` (establishing `IpSendLast6Fresh r6 s'` and exact
`emit`/`unsent`/`deferred`/`wake`/`quiet_end` continuations) and proves exact
`header`/`wrap` at the same `now` for every upper-layer IP request `rq`. -/
theorem ipConfiguredSend_egress_cycle_at_poll_now
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {st : Stack R MB} {q : Whole.State} {now : U64}
    (ready : LowerStackReady st) (publicTime : st.last_now ≤ facade.MAX_INSTANT_MS)
    (hnow : st.last_now.val ≤ now.val)
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 st.ip q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm) :
    ∃ o s' q' ds expiredCount,
      ConfiguredIpPrepareAction c e4 e6 r4 r6 g4 g6 st.ip q now o s' q' ds expiredCount ∧
      (∀ rq : IpSend U32 Unit,
        ∃ keep4 keep6 qa oh,
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q' (.age s'.host.now.val keep4 keep6) qa ∧
          ConfiguredHeaderPost c e4 e6 r4 r6 g4 g6 s' qa rq oh ∧
          (∀ hd, oh = .Now hd → ∀ (out : Slice U8), out.length = hd.len.val + rq.payload.val →
            ∃ s'' out' q'',
              (ipLayer R MB).wrap s' now rq out = ok (s'', out') ∧
              out'.length = out.length ∧
              out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
              s''.host.now.val = max (Machines.callTime now) s'.host.now.val ∧
              IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s'' q'')) := by
  have hClock : st.ip.host.now.val ≤ Machines.callTime now :=
    ip_clock_le_callTime_at_poll ready publicTime hnow
  obtain ⟨o, s', q', ds, expiredCount, hact⟩ :=
    ipConfiguredSend_prepare_clause now hinv hinv6 (fun _ => hClock)
  refine ⟨o, s', q', ds, expiredCount, hact, fun rq => ?_⟩
  obtain ⟨keep4, keep6, qa, oh, hStep, hpost⟩ := ipConfiguredSend_header_after_prepare hact rq
  refine ⟨keep4, keep6, qa, oh, hStep, hpost, fun hd ho out hout => ?_⟩
  have hNow := hpost.now hd ho
  have hClock' : s'.host.now.val ≤ Machines.callTime now := by
    have := hact.post.now_le; omega
  obtain ⟨s'', out', q'', hwrap, hlen, hdrop, hnow', _, _, _, _, _, hinv''⟩ :=
    hNow.2.2.2.2.2.2.1 now out (by cases rq.destination <;> [exact trivial; exact fun _ => hClock']) hout
  exact ⟨s'', out', q'', hwrap, hlen, hdrop, hnow', hinv''⟩

/-- Full configured IP egress cycle directly after `commit_config`
(`IpConfiguredPostCommit`), with zero route-cache, `IpSendLast6Fresh`, `aged`,
or empty-route precondition. -/
theorem ipConfiguredSend_egress_cycle_after_commit_at_poll_now
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {before out : Stack R MB} {addrs6 : Std.Array Cidr6 8#usize} {addrs6_len : Usize}
    {routing : Routing} {q : Whole.State} {now : U64}
    (ready : LowerStackReady out) (publicTime : out.last_now ≤ facade.MAX_INSTANT_MS)
    (hnow : out.last_now.val ≤ now.val)
    (hPrev : IpConfiguredInv c e4 e6 r4 r6 g4 g6 before.ip q)
    (post : IpConfiguredPostCommit before addrs6 addrs6_len routing out)
    (hOwedOut : Owes (ipMem R MB) out.ip.host.icmp
      (q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])))
    (hinv6 : ReasmV6Inv (hostOf { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
      (liveAddrs4 out.ip) [] g4 g6) q.reasm) :
    let c' : Config :=
      { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
    let q0 : Whole.State :=
      { q with
        paths := { q.paths with routes := [] }
        owed := q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])
        pmtu4 := ⟨q.pmtu4.count, fun _ => none, fun _ => none, fun _ => false⟩
        six := ⟨configuredOf out.ip.host.six, [], routerOf out.ip.host.six.gateway,
          routerOf out.ip.host.six.router⟩ }
    ∃ o s' q' ds expiredCount,
      ConfiguredIpPrepareAction c' (liveAddrs4 out.ip) [] (liveRoutes4 out.ip) (liveRoutes6 out.ip)
        g4 g6 out.ip q0 now o s' q' ds expiredCount ∧
      (∀ rq : IpSend U32 Unit,
        ∃ keep4 keep6 qa oh,
          Whole.Step (hostOf c' (liveAddrs4 out.ip) [] g4 g6) ipChoices q' (.age s'.host.now.val keep4 keep6) qa ∧
          ConfiguredHeaderPost c' (liveAddrs4 out.ip) [] (liveRoutes4 out.ip) (liveRoutes6 out.ip)
            g4 g6 s' qa rq oh ∧
          (∀ hd, oh = .Now hd → ∀ (buf : Slice U8), buf.length = hd.len.val + rq.payload.val →
            ∃ s'' out' q'',
              (ipLayer R MB).wrap s' now rq buf = ok (s'', out') ∧
              out'.length = buf.length ∧
              out'.val.drop hd.len.val = buf.val.drop hd.len.val ∧
              s''.host.now.val = max (Machines.callTime now) s'.host.now.val ∧
              IpConfiguredSendInv c' (liveAddrs4 out.ip) [] (liveRoutes4 out.ip) (liveRoutes6 out.ip)
                g4 g6 s'' q'')) :=
  ipConfiguredSend_egress_cycle_at_poll_now ready publicTime hnow
    (IpConfiguredSendInv.of_post_commit hPrev post hOwedOut) hinv6

/-- Scheduled-egress IP-side contract bundle for configured media (bare IP and
Ethernet) with arbitrary live static routes `r4`/`r6`. -/
structure ConfiguredIpEgressBundle (R MB : Usize) : Prop where
  header_totality :
    ∀ {c e4 e6 r4 r6 g4 g6 s q} (_ : IpConfiguredSendInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
      (rq : IpSend U32 Unit), ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o
  header_exact :
    ∀ {c e4 e6 r4 r6 g4 g6 s q} (_ : IpConfiguredSendInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
      (_ : IpSendLast6Fresh r6 s) (_ : q.aged = s.host.now.val) (rq : IpSend U32 Unit),
      ∃ o, ConfiguredHeaderPost c e4 e6 r4 r6 g4 g6 s q rq o
  header_later_want :
    ∀ {c e4 e6 r4 r6 g4 g6 s s' q rq now}
      (_ : IpConfiguredSendInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
      (_ : Host.header_for (ipMem R MB) s.host rq = ok .Later)
      (_ : (ipLayer R MB).want s now rq = ok s'),
      IpEffect.RetryArmed s'.host (max (Machines.callTime now) s.host.now.val) ∧
      ∃ w, (ipLayer R MB).wake s' = ok w ∧ w.val ≠ U64.max
  prepare_action :
    ∀ {c e4 e6 r4 r6 g4 g6 s q} (now : U64)
      (_ : IpConfiguredSendInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
      (_ : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
      (_ : r4 ≠ [] ∨ r6 ≠ [] → s.host.now.val ≤ Machines.callTime now),
      ∃ o s' q' ds expiredCount,
        ConfiguredIpPrepareAction c e4 e6 r4 r6 g4 g6 s q now o s' q' ds expiredCount
  unblocked_ok :
    ∀ {c e4 e6 r4 r6 g4 g6 s q} (_ : IpConfiguredSendInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q),
      (ipLayer R MB).unblocked s = ok { s with deferred_at := core.num.U64.MAX, retry := none } ∧
      (IpSendLast6Fresh r6 s → IpSendLast6Fresh r6 { s with deferred_at := core.num.U64.MAX, retry := none }) ∧
      IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with deferred_at := core.num.U64.MAX, retry := none } q
  lower_progress_ok :
    ∀ {c e4 e6 r4 r6 g4 g6 s q} (_ : IpConfiguredSendInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q),
      ∃ s', (ipLayer R MB).lower_progress s = ok s' ∧ s'.host = s.host ∧
        (IpSendLast6Fresh r6 s → IpSendLast6Fresh r6 s') ∧
        IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s' q
  wake_ok :
    ∀ {c e4 e6 r4 r6 g4 g6 s q} (_ : IpConfiguredSendInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q),
      ∃ w : U64, WakePost (ipMem R MB) s q w
  quiet_end_ok :
    ∀ {c e4 e6 r4 r6 g4 g6 s q w} (_ : IpConfiguredSendInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
      (_ : q.owed = []) (_ : (ipLayer R MB).wake s = ok w) (_ : w.val = U64.max),
      q.reasm = [] ∧ s.host.want_wake = core.num.U64.MAX ∧
      s.host.icmp.len = 0#usize ∧ icmp.Icmp.front (ipMem R MB) s.host.icmp = ok none

/-- The configured IP egress contract holds unconditionally for every
parameter pair `(R, MB)` with zero empty-route precondition. -/
theorem configuredIpEgressBundle (R MB : Usize) : ConfiguredIpEgressBundle R MB := {
  header_totality := fun hinv rq => ipConfiguredSendInv_header_totality hinv rq
  header_exact := fun hinv hFresh aged rq => ipConfiguredSendInv_header_exact hinv hFresh aged rq
  header_later_want := fun hinv hLater hWant => ipConfiguredSendInv_header_later_want hinv hLater hWant
  prepare_action := fun now hinv hinv6 hMono => ipConfiguredSend_prepare_clause now hinv hinv6 hMono
  unblocked_ok := fun hinv => ipConfiguredSendInv_unblocked_native hinv
  lower_progress_ok := fun hinv => ipConfiguredSendInv_lower_progress_native hinv
  wake_ok := fun hinv => ipConfiguredSendInv_wake_native hinv
  quiet_end_ok := fun hinv hNil hWake hMax => ipConfiguredSendInv_quiet_end hinv hNil hWake hMax }

end ConfiguredIpSend

#print axioms ipConfiguredSend_prepare_clause
#print axioms ipConfiguredSend_header_clause
#print axioms ipConfiguredSend_header_after_prepare
#print axioms ip_clock_le_callTime_at_poll
#print axioms ipConfiguredSend_prepare_at_poll_now
#print axioms ipConfiguredSend_header_at_poll_now
#print axioms ipConfiguredSend_egress_cycle_at_poll_now
#print axioms ipConfiguredSend_egress_cycle_after_commit_at_poll_now
#print axioms configuredIpEgressBundle

end StackGlue.Poll
