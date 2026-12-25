import StackProofs.Top.Glue.PollEntryIpConfiguredFields
import StackProofs.Top.Glue.PollEntryAcquireSpec

/-! Configured IP acquisition control (`IpAcquireStep`) over `IpConfigRel` and
its `IpLayerTop.IpEv` (`RfcFormIpReading.IpCall.acquiring`) boundary view
`IpConfigPollRel` (Lane 37).

Proves:
1. Single reusable `PollIpEv`/`IpLayerTop.IpEv` → `IpControlEv` conversion
   (`pollIpCallToControl`, `pollIpEvToControl`) and exact bidirectional `Kept`
   equivalences (`ipWhole_kept_poll_iff_control`, `ipConfig_kept_poll_iff_control`)
   between `RfcFormIpReading.ipReading` and `ipControlReading`.
2. Unconditional `Ip.set_acquiring4` replay on `IpConfigRelBody` and
   `IpConfigRel` (`ipConfigRelBody_set_acquiring4`, `ipConfigRel_acquireStep`),
   appending the enabled/disabled acquisition event exactly once while preserving
   `.stable`/`.staged` mode, static routes, live addresses, gateways, `six`,
   `host.icmp` (`Owes`), `reasm`, `deferred_at`, `retry`, `failed_v6`, `now`,
   and `IpConfigAuxPreserved`.
3. Direct `RfcFormIpReading.IpCall.acquiring` `IpAcquireStep` and unconditional
   `IpRoutesStep` on `IpConfigPollRel` (`ipConfigPollRel_acquireStep`,
   `ipConfigPollRel_ipRoutesStep_unconditional`, `ipConfigPollRel_post_commit_fields`),
   plus a reusable lift (`ipAcquireStep_of_pollRel_lift`) ready for any
   recovered IP relation carrying `IpConfigPollRel`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section ReadingConversion

/-! ## Section 1: Exact `IpLayerTop.IpEv` (`PollIpEv`) ↔ `IpControlEv` conversion -/

/-- Map `RfcFormIpReading.IpCall` to `IpControlCall`, preserving `.acquiring`
as the one-way acquisition control input rather than wrapping it in `.host`. -/
def pollIpCallToControl : RfcFormIpReading.IpCall → IpControlCall
  | .maxSizes q => .host (.maxSizes q)
  | .pathTooBig t => .host (.pathTooBig t)
  | .acquiring enabled => .acquiring enabled
  | .loopback on => .host (.loopback on)
  | .anyIp on => .host (.anyIp on)
  | .reassemblyTimeout ms => .host (.reassemblyTimeout ms)
  | .gateway4 gateway learned => .host (.gateway4 gateway learned)

/-- Lift an `IpLayerTop.IpEv` (`PollIpEv`) into `IpControlEv` via
`pollIpCallToControl`. -/
def pollIpEvToControl : IpLayerTop.IpEv → IpControlEv :=
  Ev.lift id id id id pollIpCallToControl id

theorem pollIpEvToControl_acquiring (enabled : Bool) :
    pollIpEvToControl (.above (.call (.acquiring enabled))) =
      .above (.call (.acquiring enabled)) := rfl

private theorem pollIpEvToControl_outputs (calls : List IpLayerTop.IpEv) :
    ups (calls.map pollIpEvToControl) = ups calls ∧
    downs (calls.map pollIpEvToControl) = downs calls := by
  induction calls with
  | nil => exact ⟨rfl, rfl⟩
  | cons e calls ih =>
    rw [List.map_cons, ups_cons, downs_cons, ups_cons, downs_cons, ih.1, ih.2]
    cases e
    case up item => cases item <;> exact ⟨rfl, rfl⟩
    case down item => cases item <;> exact ⟨rfl, rfl⟩
    all_goals exact ⟨rfl, rfl⟩

private theorem pollIpEvToControl_inputs (before calls : List IpLayerTop.IpEv) :
    tookBelow ipControlReading (before.map pollIpEvToControl) (calls.map pollIpEvToControl) =
      tookBelow RfcFormIpReading.ipReading before calls ∧
    tookAbove ipControlReading (before.map pollIpEvToControl) (calls.map pollIpEvToControl) =
      tookAbove RfcFormIpReading.ipReading before calls := by
  induction calls generalizing before with
  | nil => exact ⟨rfl, rfl⟩
  | cons e calls ih =>
    have rest := ih (before ++ [e])
    rw [List.map_append, List.map_singleton] at rest
    rw [List.map_cons]
    simp only [tookBelow, tookAbove, rest.1, rest.2]
    cases e
    case above item =>
      cases item with
      | unit _ _ | request _ | refusal _ => exact ⟨rfl, rfl⟩
      | call q => cases q <;> exact ⟨rfl, rfl⟩
    all_goals exact ⟨rfl, rfl⟩

/-- Exact bidirectional `Kept` equivalence between `RfcFormIpReading.ipReading`
and `ipControlReading` for `Whole.whole` under `pollIpEvToControl`. -/
theorem ipWhole_kept_poll_iff_control {hosts : Whole.Hosts}
    {log : List Whole.Ev} {calls : List IpLayerTop.IpEv} :
    Kept (Whole.whole hosts ipChoices) RfcFormIpReading.ipReading log calls ↔
    Kept (Whole.whole hosts ipChoices) ipControlReading log (calls.map pollIpEvToControl) := by
  have hIn := pollIpEvToControl_inputs [] calls
  have hOut := pollIpEvToControl_outputs calls
  constructor
  · intro kept
    exact
      { allowed := kept.allowed
        below := kept.below.trans hIn.1.symm
        above := kept.above.trans hIn.2.symm
        up := by rw [hOut.1]; exact kept.up
        down := by rw [hOut.2]; exact kept.down }
  · intro kept
    exact
      { allowed := kept.allowed
        below := kept.below.trans hIn.1
        above := kept.above.trans hIn.2
        up := by rw [← hOut.1]; exact kept.up
        down := by rw [← hOut.2]; exact kept.down }

/-- Exact bidirectional `Kept` equivalence between `RfcFormIpReading.ipReading`
and `ipControlReading` for `ipConfigRfc` under `pollIpEvToControl`. -/
theorem ipConfig_kept_poll_iff_control {hosts : Whole.Hosts}
    {g₂ : List IpConfigEv} {calls : List IpLayerTop.IpEv} :
    Kept (ipConfigRfc hosts ipChoices) RfcFormIpReading.ipReading g₂ calls ↔
    Kept (ipConfigRfc hosts ipChoices) ipControlReading g₂ (calls.map pollIpEvToControl) := by
  have hIn := pollIpEvToControl_inputs [] calls
  have hOut := pollIpEvToControl_outputs calls
  constructor
  · intro kept
    exact
      { allowed := kept.allowed
        below := kept.below.trans hIn.1.symm
        above := kept.above.trans hIn.2.symm
        up := by rw [hOut.1]; exact kept.up
        down := by rw [hOut.2]; exact kept.down }
  · intro kept
    exact
      { allowed := kept.allowed
        below := kept.below.trans hIn.1
        above := kept.above.trans hIn.2
        up := by rw [← hOut.1]; exact kept.up
        down := by rw [← hOut.2]; exact kept.down }

end ReadingConversion

section ConfiguredAcquire

variable {R MB : Usize}

/-! ## Section 2: `IpConfigRelBody` and `IpConfigRel` acquisition transitions -/

private theorem ip_set_acquiring4_eq (ip : StackDriven.IpState R MB) (enabled : Bool) :
    Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip enabled =
      ok { ip with host := { ip.host with acquiring4 := if enabled then .OnLink else .No } } := by
  unfold Ip.set_acquiring4
  cases enabled <;> rfl

private theorem ipControlAt_set_acquiring4
    {hosts : Whole.Hosts} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {log : List Whole.Ev} {calls : List IpControlEv}
    {q : Whole.State}
    (live : IpControlAt hosts c e4 e6 g4 g6 ctor ip log calls q) (enabled : Bool) :
    let ip' : StackDriven.IpState R MB :=
      { ip with host := { ip.host with acquiring4 := if enabled then .OnLink else .No } }
    IpControlAt hosts c e4 e6 g4 g6 ctor ip'
      (log ++ [.setAcquiring4 enabled]) (calls ++ [.above (.call (.acquiring enabled))])
      { q with acquiring4 := enabled } := by
  intro ip'
  obtain ⟨written, q', post⟩ :=
    set_acquiring4_spec (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q live.inv enabled
  have hWrite : written = ip' :=
    Result.ok_injective (post.set_eq.symm.trans (ip_set_acquiring4_eq ip enabled))
  have hNext : q' = { q with acquiring4 := enabled } := post.step
  subst hWrite
  obtain ⟨runs, host⟩ := runs_snoc_nr live.runs live.host post.step (by simp [Whole.Ev.Reconfig]) (by simp [Whole.Ev.SetsHost])
  have hKept : Kept (Whole.whole hosts ipChoices) ipControlReading
      (log ++ [.setAcquiring4 enabled]) (calls ++ [.above (.call (.acquiring enabled))]) := by
    refine ⟨⟨q', runs_start_imp (fun _ h => h.1) runs⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, live.kept.below, tookBelow_append, List.nil_append]; rfl
    · rw [List.flatMap_append, live.kept.above, tookAbove_append, List.nil_append]; rfl
    · rw [ups_append]
      change List.Forall₂ _ (ups calls ++ [])
        ((log ++ [Whole.Ev.setAcquiring4 enabled]).flatMap (Whole.whole hosts ipChoices).up)
      rw [List.append_nil, List.flatMap_append]
      change List.Forall₂ _ _ ((Whole.whole hosts ipChoices).madeUp log ++ [])
      rw [List.append_nil]
      exact live.kept.up
    · rw [downs_append]
      change List.Forall₂ _ (downs calls ++ [])
        ((log ++ [Whole.Ev.setAcquiring4 enabled]).flatMap (Whole.whole hosts ipChoices).down)
      rw [List.append_nil, List.flatMap_append]
      change List.Forall₂ _ _ ((Whole.whole hosts ipChoices).madeDown log ++ [])
      rw [List.append_nil]
      exact live.kept.down
  rw [← hNext]
  refine ⟨runs, host, post.inv, ?_, hKept, ?_, ?_, live.anyIpOff⟩
  · rw [hNext]; exact live.entries
  · rw [live.clock, IpLayerTop.latest_append, IpLayerTop.latest_singleton_none _ _ rfl, Nat.max_zero]
  · rw [hNext]; exact live.aged

private theorem ipConfig_kept_append_acquiring {hosts : Whole.Hosts}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv} {enabled : Bool}
    (hAllow : (Whole.whole hosts ipChoices).Allowed (ipConfigHostLog g₂ ++ [.setAcquiring4 enabled]))
    (hKept : Kept (ipConfigRfc hosts ipChoices) ipControlReading g₂ h₂) :
    Kept (ipConfigRfc hosts ipChoices) ipControlReading
      (g₂ ++ [.normal (.setAcquiring4 enabled)]) (h₂ ++ [.above (.call (.acquiring enabled))]) := by
  have hLog : ipConfigHostLog (g₂ ++ [.normal (.setAcquiring4 enabled)]) =
      ipConfigHostLog g₂ ++ [.setAcquiring4 enabled] := by
    simp [ipConfigHostLog]
  refine ⟨by simpa [ipConfigRfc, hLog] using hAllow, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, hKept.below, tookBelow_append, List.nil_append]; rfl
  · rw [List.flatMap_append, hKept.above, tookAbove_append, List.nil_append]; rfl
  · rw [ups_append]
    change List.Forall₂ _ (ups h₂ ++ [])
      ((g₂ ++ [IpConfigEv.normal (.setAcquiring4 enabled)]).flatMap (ipConfigRfc hosts ipChoices).up)
    rw [List.append_nil, List.flatMap_append]
    change List.Forall₂ _ _ ((ipConfigRfc hosts ipChoices).madeUp g₂ ++ [])
    rw [List.append_nil]
    exact hKept.up
  · rw [downs_append]
    change List.Forall₂ _ (downs h₂ ++ [])
      ((g₂ ++ [IpConfigEv.normal (.setAcquiring4 enabled)]).flatMap (ipConfigRfc hosts ipChoices).down)
    rw [List.append_nil, List.flatMap_append]
    change List.Forall₂ _ _ ((ipConfigRfc hosts ipChoices).madeDown g₂ ++ [])
    rw [List.append_nil]
    exact hKept.down

private theorem ipConfigAuxPreserved_set_acquiring4 {a b : StackDriven.IpState R MB}
    (hAux : IpConfigAuxPreserved a b) (enabled : Bool) :
    IpConfigAuxPreserved
      { a with host := { a.host with acquiring4 := if enabled then .OnLink else .No } }
      { b with host := { b.host with acquiring4 := if enabled then .OnLink else .No } } :=
  ⟨⟨hAux.stable.1, hAux.stable.2.1, hAux.stable.2.2.1, hAux.stable.2.2.2.1,
      hAux.stable.2.2.2.2.1, rfl⟩,
    hAux.mtuEq, hAux.hopLimitEq, hAux.reasmTimeoutEq, hAux.pmtuExpiryEq,
    hAux.loopbackEq, hAux.anyIpEq, hAux.groups4Eq, hAux.groups4LenEq,
    hAux.groups6Eq, hAux.groups6LenEq, hAux.limitEq, hAux.limit4Eq,
    hAux.ident4Eq, hAux.ident4WakeEq, hAux.pmtu6Eq, hAux.pathMtuEntriesEq,
    hAux.hasPmtu6Eq, hAux.linkMtu6Eq, hAux.addressLimitsEq, hAux.routeLimitsEq,
    hAux.icmpCountEq, hAux.icmpSizeEq, hAux.icmpStartEq, hAux.sixRouterEq⟩

/-- Exact `.stable`-mode `Ip.set_acquiring4` transition preserving `IpControlAt`
and `Kept (ipConfigRfc ...)`. -/
theorem ipConfigRelBody_set_acquiring4_stable
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    {q : Whole.State} {liveOwed : List StackBoundary.Frame}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (atIp : IpControlAt hosts c e4 e6 g4 g6 ctor ip (ipConfigHostLog g₂) h₂ q)
    (hEq : liveOwed = q.owed)
    (hKept : Kept (ipConfigRfc hosts ipChoices) ipControlReading g₂ h₂)
    (enabled : Bool) :
    let ip' : StackDriven.IpState R MB :=
      { ip with host := { ip.host with acquiring4 := if enabled then .OnLink else .No } }
    Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip enabled = ok ip' ∧
    IpControlAt hosts c e4 e6 g4 g6 ctor ip'
      (ipConfigHostLog (g₂ ++ [.normal (.setAcquiring4 enabled)]))
      (h₂ ++ [.above (.call (.acquiring enabled))])
      { q with acquiring4 := enabled } ∧
    IpConfigRelBody hosts ctor ip'
      (g₂ ++ [.normal (.setAcquiring4 enabled)])
      (h₂ ++ [.above (.call (.acquiring enabled))])
      { q with acquiring4 := enabled } liveOwed := by
  intro ip'
  have hLog : ipConfigHostLog (g₂ ++ [.normal (.setAcquiring4 enabled)]) =
      ipConfigHostLog g₂ ++ [.setAcquiring4 enabled] := by
    simp [ipConfigHostLog]
  have atIp' := ipControlAt_set_acquiring4 atIp enabled
  have hKept' := ipConfig_kept_append_acquiring atIp'.kept.allowed hKept
  have atIp'' : IpControlAt hosts c e4 e6 g4 g6 ctor ip'
      (ipConfigHostLog (g₂ ++ [.normal (.setAcquiring4 enabled)]))
      (h₂ ++ [.above (.call (.acquiring enabled))])
      { q with acquiring4 := enabled } := by
    rw [hLog]; exact atIp'
  exact ⟨ip_set_acquiring4_eq ip enabled, atIp'', ⟨.stable c e4 e6 g4 g6 atIp'' hEq, hKept'⟩⟩

/-- Exact `.staged`-mode `Ip.set_acquiring4` transition advancing both `baseIp`
and `ip` in lockstep, preserving `IpConfigStable`, `IpConfigAuxPreserved`,
`IpLiveBounds`, `Owes`, and `Kept (ipConfigRfc ...)`. -/
theorem ipConfigRelBody_set_acquiring4_staged
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {baseIp ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    {q : Whole.State} {liveOwed : List StackBoundary.Frame}
    {baseC : Config} {baseE4 : List Cidr4} {baseE6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (baseAt : IpControlAt hosts baseC baseE4 baseE6 g4 g6 ctor baseIp (ipConfigHostLog g₂) h₂ q)
    (hSt : IpConfigStable baseIp ip) (hb : IpLiveBounds ip)
    (ho : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp liveOwed)
    (hKept : Kept (ipConfigRfc hosts ipChoices) ipControlReading g₂ h₂)
    (enabled : Bool) :
    let baseIp' : StackDriven.IpState R MB :=
      { baseIp with host := { baseIp.host with acquiring4 := if enabled then .OnLink else .No } }
    let ip' : StackDriven.IpState R MB :=
      { ip with host := { ip.host with acquiring4 := if enabled then .OnLink else .No } }
    Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip enabled = ok ip' ∧
    IpControlAt hosts baseC baseE4 baseE6 g4 g6 ctor baseIp'
      (ipConfigHostLog (g₂ ++ [.normal (.setAcquiring4 enabled)]))
      (h₂ ++ [.above (.call (.acquiring enabled))])
      { q with acquiring4 := enabled } ∧
    IpConfigStable baseIp' ip' ∧ IpLiveBounds ip' ∧
    (IpConfigAuxPreserved baseIp ip → IpConfigAuxPreserved baseIp' ip') ∧
    IpConfigRelBody hosts ctor ip'
      (g₂ ++ [.normal (.setAcquiring4 enabled)])
      (h₂ ++ [.above (.call (.acquiring enabled))])
      { q with acquiring4 := enabled } liveOwed := by
  intro baseIp' ip'
  have hLog : ipConfigHostLog (g₂ ++ [.normal (.setAcquiring4 enabled)]) =
      ipConfigHostLog g₂ ++ [.setAcquiring4 enabled] := by
    simp [ipConfigHostLog]
  have baseAt' := ipControlAt_set_acquiring4 baseAt enabled
  have hKept' := ipConfig_kept_append_acquiring baseAt'.kept.allowed hKept
  have baseAt'' : IpControlAt hosts baseC baseE4 baseE6 g4 g6 ctor baseIp'
      (ipConfigHostLog (g₂ ++ [.normal (.setAcquiring4 enabled)]))
      (h₂ ++ [.above (.call (.acquiring enabled))])
      { q with acquiring4 := enabled } := by
    rw [hLog]; exact baseAt'
  have hSt' : IpConfigStable baseIp' ip' :=
    ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, rfl⟩
  have hb' : IpLiveBounds ip' :=
    ⟨hb.memLaws, hb.v4Len, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen,
      hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩
  exact ⟨ip_set_acquiring4_eq ip enabled, baseAt'', hSt', hb',
    fun hAux => ipConfigAuxPreserved_set_acquiring4 hAux enabled,
    ⟨.staged baseC baseE4 baseE6 g4 g6 baseIp' baseAt'' hSt' hb' ho, hKept'⟩⟩

/-- Exact `Ip.set_acquiring4` transition on `IpConfigRelBody`: appends the
enabled/disabled acquisition event exactly once and leaves all routes,
addresses, gateways, `six`, `icmp`, `reasm`, and clocks verbatim. -/
theorem ipConfigRelBody_set_acquiring4
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    {q : Whole.State} {liveOwed : List StackBoundary.Frame}
    (body : IpConfigRelBody hosts ctor ip g₂ h₂ q liveOwed) (enabled : Bool) :
    let ip' : StackDriven.IpState R MB :=
      { ip with host := { ip.host with acquiring4 := if enabled then .OnLink else .No } }
    Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip enabled = ok ip' ∧
    IpConfigRelBody hosts ctor ip'
      (g₂ ++ [.normal (.setAcquiring4 enabled)])
      (h₂ ++ [.above (.call (.acquiring enabled))])
      { q with acquiring4 := enabled } liveOwed ∧
    liveRoutes4 ip' = liveRoutes4 ip ∧ liveRoutes6 ip' = liveRoutes6 ip ∧
    liveAddrs4 ip' = liveAddrs4 ip ∧ liveAddresses6 ip' = liveAddresses6 ip ∧
    liveGateway4 ip' = liveGateway4 ip ∧ liveGateway6 ip' = liveGateway6 ip ∧
    ip'.host.icmp = ip.host.icmp ∧ ip'.reasm = ip.reasm ∧
    ip'.deferred_at = ip.deferred_at ∧ ip'.retry = ip.retry ∧
    ip'.failed_v6 = ip.failed_v6 ∧ ip'.host.now = ip.host.now ∧
    ip'.host.six = ip.host.six := by
  intro ip'
  cases body.mode with
  | stable c e4 e6 g4 g6 atIp hEq =>
    obtain ⟨hSet, _, body'⟩ := ipConfigRelBody_set_acquiring4_stable atIp hEq body.kept enabled
    exact ⟨hSet, body', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | staged baseC baseE4 baseE6 g4 g6 baseIp baseAt hSt hb ho =>
    obtain ⟨hSet, _, _, _, _, body'⟩ :=
      ipConfigRelBody_set_acquiring4_staged baseAt hSt hb ho body.kept enabled
    exact ⟨hSet, body', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Ip.set_acquiring4` satisfies `IpAcquireStep` on `IpConfigRel` with
`IpControlCall.acquiring` across both `.stable` and `.staged` modes. -/
theorem ipConfigRel_acquireStep (R MB : Usize) (hosts : Whole.Hosts) (ctor : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      (fun enabled => IpConfigEv.normal (.setAcquiring4 enabled))
      IpControlCall.acquiring
      (IpConfigRel (R := R) (MB := MB) hosts ctor) := by
  intro link ip g₂ h₂ active ⟨q, liveOwed, body⟩
  dsimp only
  obtain ⟨hSet, body', -⟩ := ipConfigRelBody_set_acquiring4 body (acquiringEnabled link.medium active)
  exact ⟨_, hSet, { q with acquiring4 := acquiringEnabled link.medium active }, liveOwed, body'⟩

end ConfiguredAcquire

section PollEvRelation

variable {R MB : Usize}

/-! ## Section 3: `IpLayerTop.IpEv` (`PollIpEv`) relation for `ParametricJoinedBundle` -/

/-- `IpConfigRel` indexed directly by `List IpLayerTop.IpEv` (`List PollIpEv`,
carrying `RfcFormIpReading.IpCall.acquiring`), matching `ParametricJoinedBundle`
and `PollConfiguredSequenceHeadline` verbatim. -/
def IpConfigPollRel (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (ip : StackDriven.IpState R MB) (g₂ : List IpConfigEv) (h₂ : List IpLayerTop.IpEv) : Prop :=
  IpConfigRel hosts ctor ip g₂ (h₂.map pollIpEvToControl)

theorem IpConfigPollRel.kept {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpLayerTop.IpEv}
    (rel : IpConfigPollRel hosts ctor ip g₂ h₂) :
    Kept (ipConfigRfc hosts ipChoices) RfcFormIpReading.ipReading g₂ h₂ := by
  obtain ⟨_, _, body⟩ := rel
  exact ipConfig_kept_poll_iff_control.mpr body.kept

/-- Zero-loss lift of any `IpRelHosts` state (including histories that already
contain `RfcFormIpReading.IpCall.acquiring`) into `IpConfigPollRel`. -/
theorem IpConfigPollRel.of_ipRelHosts {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {base : Config} {v4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ip : StackDriven.IpState R MB} {log : List Whole.Ev} {original : List IpLayerTop.IpEv}
    (rel : IpRelHosts (StackEffect.stackMem R MB) hosts base v4 g4 g6 ctor ip log original)
    (off : ip.host.config.any_ip = false) :
    IpConfigPollRel hosts ctor ip (log.map .normal) original := by
  obtain ⟨c, e6, -, q, old⟩ := rel
  have atIp : IpControlAt hosts c v4 e6 g4 g6 ctor ip log (original.map pollIpEvToControl) q :=
    ⟨old.runs, old.host, old.inv, old.v6_entries,
      ipWhole_kept_poll_iff_control.mp old.kept, old.now_eq, old.aged,
      old.inv.cfgEq ▸ off⟩
  exact IpConfigRel.of_ipControlAt atIp

/-- Direct `IpAcquireStep` on `IpConfigPollRel` with
`callOf := RfcFormIpReading.IpCall.acquiring`, matching
`PollConfiguredSequenceHeadline` and `PollAddressedTransportReplay` verbatim. -/
theorem ipConfigPollRel_acquireStep (R MB : Usize)
    (hosts : Whole.Hosts) (ctor : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      (fun enabled => IpConfigEv.normal (.setAcquiring4 enabled))
      RfcFormIpReading.IpCall.acquiring
      (IpConfigPollRel (R := R) (MB := MB) hosts ctor) := by
  intro link ip g₂ h₂ active rel
  dsimp only
  obtain ⟨ip', hSet, rel'⟩ := ipConfigRel_acquireStep R MB hosts ctor link ip g₂
    (h₂.map pollIpEvToControl) active rel
  refine ⟨ip', hSet, ?_⟩
  simpa only [IpConfigPollRel, List.map_append, List.map_singleton, pollIpEvToControl_acquiring]
    using rel'

/-- Unconditional `IpRoutesStep` for all 6 `applyIpRoutesCall` constructors on
`IpConfigPollRel` (reusing `applyIpRoutesCall_ipRoutesStep`). -/
theorem ipConfigPollRel_ipRoutesStep_unconditional (R MB : Usize)
    (hosts : Whole.Hosts) (ctor : Whole.State → Prop) :
    IpRoutesStep (applyIpRoutesCall (R := R) (MB := MB)) (fun _ => none)
      (IpConfigPollRel (R := R) (MB := MB) hosts ctor) := by
  intro ip g₂ h₂ ic rel
  exact applyIpRoutesCall_ipRoutesStep hosts ctor ip g₂
    (h₂.map pollIpEvToControl) ic rel

/-- Lift full-commit `stack_configure_post_commit_fields` directly onto
`IpConfigPollRel`. The messages still owed are those the run's own two rechecks keep, the
IPv4 one and then the IPv6 one, each on the host it ran on. -/
theorem ipConfigPollRel_post_commit_fields
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₂ : List IpConfigEv} {h₂ : List IpLayerTop.IpEv}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (rel : IpConfigPollRel hosts ctor before.ip g₂ h₂) :
    ∃ (stages : NativeStackConfigureStages before addrs4 addrs4_len addrs6 addrs6_len routing out)
      (es₂ : List IpConfigEv) (liveOwed : List StackBoundary.Frame),
      IpConfigPollRel hosts ctor out.ip (g₂ ++ es₂) h₂ ∧
      IpConfiguredPostCommit before addrs6 addrs6_len routing out ∧
      Owes (StackEffect.Tx.ipMem R MB) before.ip.host.icmp liveOwed ∧
      Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp (stages.rechecked liveOwed) := by
  obtain ⟨stages, es₂, q, liveOwed, body, post, owedBefore⟩ :=
    stack_configure_post_commit_fields hcfg rel
  exact ⟨stages, es₂, liveOwed, ⟨q, _, body⟩, post, owedBefore, body.live_owed⟩

/-- Reusable `IpAcquireStep` lift for any recovered IP relation refining
`IpConfigPollRel` with an extra invariant `Extra` preserved across
`Ip.set_acquiring4`. -/
theorem ipAcquireStep_of_pollRel_lift (R MB : Usize)
    (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (Extra : StackDriven.IpState R MB → List IpConfigEv → List IpLayerTop.IpEv → Prop)
    (hExtra : ∀ (ip : StackDriven.IpState R MB) (g₂ : List IpConfigEv) (h₂ : List IpLayerTop.IpEv)
      (enabled : Bool),
      IpConfigPollRel hosts ctor ip g₂ h₂ →
      Extra ip g₂ h₂ →
      Extra { ip with host := { ip.host with acquiring4 := if enabled then .OnLink else .No } }
        (g₂ ++ [.normal (.setAcquiring4 enabled)]) (h₂ ++ [.above (.call (.acquiring enabled))])) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      (fun enabled => IpConfigEv.normal (.setAcquiring4 enabled))
      RfcFormIpReading.IpCall.acquiring
      (fun ip g₂ h₂ => IpConfigPollRel (R := R) (MB := MB) hosts ctor ip g₂ h₂ ∧ Extra ip g₂ h₂) := by
  intro link ip g₂ h₂ active ⟨rel, ext⟩
  dsimp only
  set enabled := acquiringEnabled link.medium active
  obtain ⟨ip', hSet, rel'⟩ := ipConfigPollRel_acquireStep R MB hosts ctor link ip g₂ h₂ active rel
  have hEq : ip' = { ip with host := { ip.host with acquiring4 := if enabled then .OnLink else .No } } :=
    Result.ok_injective (hSet.symm.trans (ip_set_acquiring4_eq ip enabled))
  subst hEq
  exact ⟨_, hSet, rel', hExtra ip g₂ h₂ enabled rel ext⟩

end PollEvRelation

#print axioms pollIpEvToControl_acquiring
#print axioms ipWhole_kept_poll_iff_control
#print axioms ipConfig_kept_poll_iff_control
#print axioms ipConfigRelBody_set_acquiring4_stable
#print axioms ipConfigRelBody_set_acquiring4_staged
#print axioms ipConfigRelBody_set_acquiring4
#print axioms ipConfigRel_acquireStep
#print axioms IpConfigPollRel.kept
#print axioms IpConfigPollRel.of_ipRelHosts
#print axioms ipConfigPollRel_acquireStep
#print axioms ipConfigPollRel_ipRoutesStep_unconditional
#print axioms ipConfigPollRel_post_commit_fields
#print axioms ipAcquireStep_of_pollRel_lift

end StackGlue.Poll
