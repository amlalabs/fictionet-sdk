import StackProofs.Top.Glue.PollEntryIpConfigNative
import StackProofs.Top.Glue.PollEntryIpState

/-! Exact static constructor obstructions (`StaticObstructions`) and evolving IP
direct-configuration RFC / two-mode staging relation (`IpConfigEv`, `ipConfigRfc`,
`IpConfigMode`, `IpConfigRelBody`, `IpConfigRel`) for `Stack.configure`.

All 6 `applyIpRoutesCall` operations advance `g₂` silently with unchanged `h₂`
(zero synthesized reports or control answers), with explicit admissibility
`routes6_len = 0#usize ∨ icmp.len = 0#usize` for `configure6_step`. Live lookups
use the live staged snapshot, preceding history is preserved under its effective
config, `configured_restores_ipInv` re-establishes full `IpInv` at the new IPv4
config when routes/`owed`/`reasm` are empty, and `take_failed_v6_step` /
`pull_step` preserve populated `failed_v6` and `host.icmp` queues. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Exact Static Constructor Obstructions -/

section StaticObstructions

variable {R MB : Usize}

/-- 1. Replacing the IPv4 address (`oldCidr4 → newCidr4`) or default router
(`oldGw4 → newGw4`) conflicts with any single fixed-host `(c, e4)` in `IpInv`. -/
theorem fixed_host_conflicts_ipv4_replace
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {ip₀ ip₅ : StackDriven.IpState R MB} {q₀ : Whole.State}
    (hinv₀ : IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 ip₀ q₀)
    (hV4₀ : liveAddrs4 ip₀ = [oldCidr4]) (hGw₀ : liveGateway4 ip₀ = oldGw4)
    (hChanged : liveAddrs4 ip₅ = [newCidr4] ∨ liveGateway4 ip₅ = newGw4) :
    ¬ ∃ e6' q₅, IpInv (StackEffect.Tx.ipMem R MB) c e4 e6' g4 g6 ip₅ q₅ := by
  rintro ⟨e6', q₅, hinv₅⟩
  rcases hChanged with hV4₅ | hGw₅
  · obtain ⟨s0, hs0, _, ht0⟩ := hinv₀.addr4; obtain ⟨s5, hs5, _, ht5⟩ := hinv₅.addr4
    have he0 : liveAddrs4 ip₀ = e4 := by
      have : s0 = ip₀.host.v4.to_slice := Result.ok_injective hs0.symm
      subst this; simpa only [Array.val_to_slice, liveAddrs4] using ht0
    have he5 : liveAddrs4 ip₅ = e4 := by
      have : s5 = ip₅.host.v4.to_slice := Result.ok_injective hs5.symm
      subst this; simpa only [Array.val_to_slice, liveAddrs4] using ht5
    exact absurd (congrArg Cidr4.address (List.cons.inj (hV4₀.symm.trans (he0.trans (he5.symm.trans hV4₅)))).1) (by decide)
  · have hEq : oldGw4 = newGw4 := by
      rw [← hGw₀, ← hGw₅]; change ip₀.host.config.gateway4 = ip₅.host.config.gateway4
      rw [hinv₀.cfgEq, hinv₅.cfgEq]
    exact absurd hEq (by decide)

/-- 2a. Any nonempty installed IPv4 static route table conflicts with `IpInv.routes4Empty`. -/
theorem routes4Empty_conflicts_installed_route4 {ip : StackDriven.IpState R MB}
    (hNe : ip.host.routes4_len ≠ 0#usize) :
    ¬ ∃ c e4 e6 g4 g6 q, IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 ip q := by
  rintro ⟨_, _, _, _, _, _, hinv⟩; exact hNe hinv.routes4Empty

/-- 2b. Any nonempty installed IPv6 static route table conflicts with `IpInv.routes6Empty`. -/
theorem routes6Empty_conflicts_installed_route6 {ip : StackDriven.IpState R MB}
    (hNe : ip.host.routes6_len ≠ 0#usize) :
    ¬ ∃ c e4 e6 g4 g6 q, IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 ip q := by
  rintro ⟨_, _, _, _, _, _, hinv⟩; exact hNe hinv.routes6Empty

/-- 3a. Bulk-clearing `redirect4_set := false` in `Ip.configured` breaks `PathsInv`
at unchanged `q` whenever `q.paths.routes` holds a real IPv4 Redirect entry. -/
theorem configured_breaks_pathsInv_with_redirect
    {c : Config} {ip ip' : StackDriven.IpState R MB} {q : Whole.State}
    (hb : IpLiveBounds ip) (hCfg : applyIpRoutesCall ip .configured = ok ip')
    {e : RouteEntry} (he : e ∈ q.paths.routes) (hv4 : e.key.ipv6 = false)
    (hRedirGw : e.gateway ≠ natBytes 4 c.gateway4.val) :
    ¬ PathsInv c (redirOf ip'.host) q.paths := by
  obtain ⟨ip1, h1, -, -, hred, -⟩ := apply_configured_exact hb
  have hEq : ip' = ip1 := Result.ok_injective (hCfg.symm.trans h1)
  subst hEq; intro hPaths
  have hmem := (hPaths.2.2.1 e he).2 hv4
  simp only [redirOf, hred, Bool.false_eq_true, ↓reduceIte] at hmem
  rcases hmem with ⟨_, _, _, _, hnone, _, _⟩ | ⟨_, hgw⟩
  · cases hnone
  · exact hRedirGw hgw

/-- 3b. No silent `Whole.HostStep` (`below = []`, `above = []`, `down = []`,
`q.held = none`, `q.reasm = []`) removes or alters any entry in `q.paths.routes`. -/
theorem static_hostStep_excludes_bulk_redirect_clear
    {hosts : Whole.Hosts} {ch : Whole.Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (hStep : Whole.HostStep hosts ch q ev q')
    (hBelow : (Whole.whole hosts ch).below ev = [])
    (hAbove : (Whole.whole hosts ch).above ev = [])
    (hDown : (Whole.whole hosts ch).down ev = [])
    (hHeld : q.held = none) (hReasm : q.reasm = []) :
    q'.paths.routes = q.paths.routes := by
  cases ev with
  | recv4 | recv6 | reject6 | icmp4 | icmp6 | frag4 | discardOverlap4 | evictReasm4
  | frag6 | evictReasm6 | linkFailure | linkUnreachable | linkMtu | linkAddress
  | send4Unsent | send6Unsent | outUnsent => simp [Whole.whole, Machines.Rfc.ofSteps] at hBelow
  | send4 | send6 | send4Refused | send6Refused | handBack4 | handBack6
  | advice | maxSizes | setAcquiring4 | pathTooBig => simp [Whole.whole, Machines.Rfc.ofSteps] at hAbove
  | out => simp [Whole.whole, Machines.Rfc.ofSteps] at hDown
  | releaseHeld => simp [Whole.HostStep, Whole.Step, hHeld] at hStep
  | completeReasm4 | completeReasmIcmp4 | dropReasm4 | expireReasm4
  | completeReasm6 | completeReasmIcmp6 | completeReasmReject6 | dropReasm6 | expireReasm6 =>
    simp [Whole.HostStep, Whole.Step, hReasm] at hStep
  | errorBack => simp [Whole.HostStep, Whole.Step] at hStep; rw [hStep]
  | outTooBig => obtain ⟨_, _, _, _, hq'⟩ := hStep; rw [hq']
  | raise => obtain ⟨_, hR, hq'⟩ := hStep; rw [hq']; exact hR.2.2.2.2.2.2.1
  | forget => obtain ⟨_, hF, hq'⟩ := hStep; rw [hq']; exact hF.2.2.2.1
  | age => obtain ⟨_, _, hq'⟩ := hStep; rw [hq']

/-- 4a. Bulk-clearing `pmtu4` to `NO_PMTU4` in `Ip.configured` breaks `Pmtu4Related`
at unchanged `q` whenever `q.pmtu4` holds any learned IPv4 bucket. -/
theorem configured_breaks_pmtu4Related_when_learned
    {ip ip' : StackDriven.IpState R MB} {q : Whole.State}
    (hb : IpLiveBounds ip) (hCfg : applyIpRoutesCall ip .configured = ok ip')
    {i : Nat} {p : BitVec 32 × Nat} (hLearned : q.pmtu4.entry i = some p) :
    ¬ Pmtu4Related (StackEffect.Tx.ipMem R MB) ip'.host q.aged q.pmtu4 := by
  obtain ⟨ip1, h1, -, -, -, -, -, -, -, hAllNo, -⟩ := apply_configured_exact hb
  have hEq : ip' = ip1 := Result.ok_injective (hCfg.symm.trans h1)
  subst hEq; rintro ⟨entries, view, hest, _, _⟩
  have hEqEnt : entries = ip'.host.pmtu4.to_slice := Result.ok_injective view.read.symm
  subst hEqEnt
  have hAt := congrArg (fun c => c.entry i) hest
  dsimp only [IpLayerPmtu.estimates4, IpLayerPmtu.ipv4CacheAtN] at hAt
  rw [hLearned, Array.val_to_slice] at hAt
  cases hg : (ip'.host.pmtu4.val.take ip'.host.path_mtu_entries.1.val)[i]? with
  | none => simp [hg] at hAt
  | some row =>
    have hno : row = NO_PMTU4 := hAllNo row (List.mem_of_mem_take (List.mem_of_getElem? hg))
    simp [hg, hno, NO_PMTU4] at hAt

/-- 4b. No silent `Whole.HostStep` (`q.held = none`, `q.reasm = []`) can clear
an unexpired IPv4 PMTU bucket in `q.pmtu4`. -/
theorem static_hostStep_excludes_bulk_pmtu4_clear
    {hosts : Whole.Hosts} {ch : Whole.Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (hStep : Whole.HostStep hosts ch q ev q')
    (hBelow : (Whole.whole hosts ch).below ev = [])
    (hAbove : (Whole.whole hosts ch).above ev = [])
    (hHeld : q.held = none) (hReasm : q.reasm = [])
    {i : Nat} {p : BitVec 32 × Nat} (hLearned : q.pmtu4.entry i = some p)
    (hUnexpired : ∀ now keep4 keep6, ev = .age now keep4 keep6 →
      ¬ Ipv4PmtuIncreaseAllowed now (q.pmtu4.tooBigAt i) none) :
    q'.pmtu4.entry i = some p := by
  cases ev with
  | recv4 | recv6 | reject6 | icmp4 | icmp6 | frag4 | discardOverlap4 | evictReasm4
  | frag6 | evictReasm6 | linkFailure | linkUnreachable | linkMtu | linkAddress
  | send4Unsent | send6Unsent | outUnsent => simp [Whole.whole, Machines.Rfc.ofSteps] at hBelow
  | send4 | send6 | send4Refused | send6Refused | handBack4 | handBack6
  | advice | maxSizes | setAcquiring4 | pathTooBig => simp [Whole.whole, Machines.Rfc.ofSteps] at hAbove
  | releaseHeld => simp [Whole.HostStep, Whole.Step, hHeld] at hStep
  | completeReasm4 | completeReasmIcmp4 | dropReasm4 | expireReasm4
  | completeReasm6 | completeReasmIcmp6 | completeReasmReject6 | dropReasm6 | expireReasm6 =>
    simp [Whole.HostStep, Whole.Step, hReasm] at hStep
  | errorBack => simp [Whole.HostStep, Whole.Step] at hStep; rw [hStep]; exact hLearned
  | out =>
    obtain ⟨_, _, _, _, _, _, _, hbranch⟩ := hStep
    split at hbranch
    · rw [hbranch]; exact hLearned
    · obtain ⟨_, _, _, hq'⟩ := hbranch; rw [hq']; exact hLearned
  | outTooBig => obtain ⟨_, _, _, _, hq'⟩ := hStep; rw [hq']; exact hLearned
  | raise | forget => obtain ⟨_, _, hq'⟩ := hStep; rw [hq']; exact hLearned
  | age now keep4 keep6 =>
    obtain ⟨hKeep4, _, hq'⟩ := hStep
    have hTrue : keep4 i = true := by
      cases hk : keep4 i with
      | true => rfl
      | false => exact absurd (hKeep4 i hk (by simp [hLearned])) (hUnexpired now keep4 keep6 rfl)
    rw [hq']; simp [Whole.Pmtu4Cache.keep, hTrue, hLearned]

private theorem six_report_preserves_cidrs_and_gateway (v : Whole.Six)
    (r : StackBoundary.AddressReport) :
    (v.report r).configured.map (·.cidr) = v.configured.map (·.cidr) ∧
    (v.report r).gateway = v.gateway := by
  cases r with
  | assigned a | duplicate a _ | invalid a =>
    refine ⟨?_, rfl⟩; simp only [Whole.Six.report, Whole.Six.mark, List.map_map]
    exact List.map_congr_left fun e _ => by dsimp only [Function.comp_def]; split <;> rfl
  | deprecated a | preferred a =>
    refine ⟨?_, rfl⟩; simp only [Whole.Six.report, Whole.Six.deprecate, List.map_map]
    exact List.map_congr_left fun e _ => by dsimp only [Function.comp_def]; split <;> rfl

private theorem step_preserves_six {cfg : HostConfig} {ch : Whole.Choices}
    {q q' : Whole.State} {ev : Whole.Ev} (h : Whole.Step cfg ch q ev q') : q'.six = q.six := by
  cases ev with
  | recv4 | recv6 | handBack4 | send4Unsent | send6Unsent | send6Refused | maxSizes => rw [h.2]
  | reject6 | handBack6 => rw [h.2]; rfl
  | errorBack | linkUnreachable | setAcquiring4 | linkMtu | linkAddress => rw [h]
  | send4Refused => rw [h.2.2]
  | icmp4 | icmp6 | send4 => obtain ⟨_, _, _, _, _, _, hq'⟩ := h; first | (obtain ⟨_, hq''⟩ := hq'; rw [hq'']) | rw [hq']
  | send6 => obtain ⟨_, _, _, _, _, _, _, _, hq'⟩ := h; rw [hq']
  | out => obtain ⟨_, _, _, _, _, _, _, hb⟩ := h; split at hb <;> first | rw [hb] | (obtain ⟨_, _, _, hq'⟩ := hb; rw [hq'])
  | outUnsent | pathTooBig => obtain ⟨_, _, _, hq'⟩ := h; rw [hq']
  | outTooBig | dropReasm4 | dropReasm6 => obtain ⟨_, _, _, _, hq'⟩ := h; rw [hq']
  | frag4 => obtain ⟨_, _, _, _, _, _, _, _, hb⟩ := h; rcases hb with ⟨_, hq'⟩ | ⟨_, hq'⟩ <;> rw [hq']
  | discardOverlap4 => obtain ⟨_, _, _, _, _, _, _, _, _, hq'⟩ := h; rw [hq']
  | evictReasm4 => obtain ⟨_, _, _, _, _, _, _, _, _, hb⟩ := h; rcases hb with ⟨_, hq'⟩ | ⟨_, hq'⟩ <;> rw [hq']
  | completeReasm4 => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq'⟩ := h; rw [hq']
  | completeReasmIcmp4 | completeReasmIcmp6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq'⟩ := h; rw [hq']
  | expireReasm4 => obtain ⟨_, _, _, _, _, _, hq'⟩ := h; rw [hq']
  | frag6 => obtain ⟨_, _, _, _, _, _, _, hb⟩ := h; rcases hb with ⟨_, hq'⟩ | ⟨_, hq'⟩ <;> rw [hq']
  | evictReasm6 => obtain ⟨_, _, _, _, _, _, _, _, hb⟩ := h; rcases hb with ⟨_, hq'⟩ | ⟨_, hq'⟩ <;> rw [hq']
  | completeReasm6 => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq'⟩ := h; rw [hq']
  | completeReasmReject6 => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq'⟩ := h; rw [hq']; rfl
  | releaseHeld => obtain ⟨_, _, _, _, _, _, _, _, _, _, hq'⟩ := h; rw [hq']
  | expireReasm6 => obtain ⟨_, _, _, _, _, _, hq'⟩ := h; rw [hq']; rfl
  | advice | linkFailure | raise | forget | age => obtain ⟨_, _, hq'⟩ := h; rw [hq']

/-- 5a. Every `Whole.HostStep` preserves configured IPv6 CIDRs and configured IPv6 gateway. -/
theorem static_hostStep_excludes_configure6_change
    {hosts : Whole.Hosts} {ch : Whole.Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (hStep : Whole.HostStep hosts ch q ev q') :
    q'.six.configured.map (·.cidr) = q.six.configured.map (·.cidr) ∧ q'.six.gateway = q.six.gateway := by
  cases ev with
  | linkMtu l => rcases hStep with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  | linkAddress r =>
    rcases hStep with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact six_report_preserves_cidrs_and_gateway q.six r
  | _ => have h := step_preserves_six (by simpa [Whole.HostStep] using hStep); rw [h]; exact ⟨rfl, rfl⟩

/-- 5b. Every reachable state of `Whole.HostStep` preserves starting IPv6 CIDRs and gateway. -/
theorem static_runs_excludes_configure6_change
    {hosts : Whole.Hosts} {ch : Whole.Choices} {start : Whole.State → Prop}
    {log : List Whole.Ev} {q : Whole.State} (hStart : ∀ q₀, start q₀ → q₀.six = hosts.six₀)
    (hRun : Machines.Rfc.Runs start (Whole.HostStep hosts ch) log q) :
    q.six.configured.map (·.cidr) = hosts.six₀.configured.map (·.cidr) ∧ q.six.gateway = hosts.six₀.gateway := by
  induction hRun with
  | nil h0 => rw [hStart _ h0]; exact ⟨rfl, rfl⟩
  | snoc _ hStep ih =>
    have h := static_hostStep_excludes_configure6_change hStep; exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩

end StaticObstructions

/-! ## Section 2: Evolving IP Config RFC & Two-Mode Staging Relation -/

section EvolvingConfig

/-- Events of the evolving IP configuration RFC: normal `Whole.Ev` host events
plus the 6 silent direct configuration stages of `applyIpRoutesCall`. -/
inductive IpConfigEv where
  | normal (ev : Whole.Ev)
  | clearAddrs4
  | add4 (cidr : Cidr4) (added : Bool)
  | setRouter4 (router4 : U32)
  | installRoutes (routes4 : List routes.Route4) (routes6 : List routes.Route6)
  | configured (clearedRedir clearedPmtu4 : Bool)
  | configure6 (now : U64) (addrs6 : List Cidr6) (router6 : U128)

def ipConfigHostLog (log : List IpConfigEv) : List Whole.Ev :=
  log.filterMap fun | .normal e => some e | _ => none

theorem ipConfigHostLog_map_normal (log : List Whole.Ev) : ipConfigHostLog (log.map .normal) = log := by
  simp [ipConfigHostLog]

theorem ipConfigHostLog_append (a b : List IpConfigEv) : ipConfigHostLog (a ++ b) = ipConfigHostLog a ++ ipConfigHostLog b := by
  simp [ipConfigHostLog]

/-- Evolving IP RFC extending `Whole.whole` with the 6 silent direct-configuration stages. -/
def ipConfigRfc (hosts : Whole.Hosts) (ch : Whole.Choices) :
    Machines.Rfc IpConfigEv Whole.Below Whole.Up Whole.FromTransport Whole.Down where
  Allowed log := (Whole.whole hosts ch).Allowed (ipConfigHostLog log)
  Finished log := (Whole.whole hosts ch).Finished (ipConfigHostLog log)
  below | .normal e => (Whole.whole hosts ch).below e | _ => []
  above | .normal e => (Whole.whole hosts ch).above e | _ => []
  up | .normal e => (Whole.whole hosts ch).up e | _ => []
  down | .normal e => (Whole.whole hosts ch).down e | _ => []
  time | .normal e => (Whole.whole hosts ch).time e | _ => none
  Due log t := (Whole.whole hosts ch).Due (ipConfigHostLog log) t
  controlOnly log b := (Whole.whole hosts ch).controlOnly (ipConfigHostLog log) b
  Defers | .normal e => (Whole.whole hosts ch).Defers e | _ => False
  Waits | .normal d, .normal e => (Whole.whole hosts ch).Waits d e | _, _ => False

private theorem ipConfig_flatMap_normal {α : Type} (f : Whole.Ev → List α)
    (g : IpConfigEv → List α) (hN : ∀ e, g (.normal e) = f e) (log : List Whole.Ev) :
    (log.map .normal).flatMap g = log.flatMap f := by
  induction log with | nil => rfl | cons _ _ ih => simp [hN, ih]

theorem ipConfig_kept_of_normal {hosts : Whole.Hosts} {log : List Whole.Ev} {calls : List IpControlEv}
    (hKept : Kept (Whole.whole hosts ipChoices) ipControlReading log calls) :
    Kept (ipConfigRfc hosts ipChoices) ipControlReading (log.map .normal) calls where
  allowed := by simpa [ipConfigRfc, ipConfigHostLog_map_normal] using hKept.allowed
  below := by rw [ipConfig_flatMap_normal _ _ (fun _ => rfl)]; exact hKept.below
  above := by rw [ipConfig_flatMap_normal _ _ (fun _ => rfl)]; exact hKept.above
  up := by
    change List.Forall₂ _ (ups calls) ((log.map .normal).flatMap (ipConfigRfc hosts ipChoices).up)
    rw [ipConfig_flatMap_normal _ _ (fun _ => rfl)]; exact hKept.up
  down := by
    change List.Forall₂ _ (downs calls) ((log.map .normal).flatMap (ipConfigRfc hosts ipChoices).down)
    rw [ipConfig_flatMap_normal _ _ (fun _ => rfl)]; exact hKept.down

theorem ipConfig_kept_append_silent {hosts : Whole.Hosts} {g₂ : List IpConfigEv}
    {h₂ : List IpControlEv} {ev : IpConfigEv} (hSilent : ∀ e, ev ≠ .normal e)
    (hKept : Kept (ipConfigRfc hosts ipChoices) ipControlReading g₂ h₂) :
    Kept (ipConfigRfc hosts ipChoices) ipControlReading (g₂ ++ [ev]) h₂ := by
  cases ev with
  | normal e => exact absurd rfl (hSilent e)
  | clearAddrs4 | add4 _ _ | setRouter4 _ | installRoutes _ _ | configured _ _ | configure6 _ _ _ =>
    exact ⟨by simpa [ipConfigRfc, ipConfigHostLog_append, ipConfigHostLog] using hKept.allowed,
      by simpa [ipConfigRfc, List.flatMap_append] using hKept.below,
      by simpa [ipConfigRfc, List.flatMap_append] using hKept.above,
      by simpa [Machines.Rfc.madeUp, ipConfigRfc, List.flatMap_append] using hKept.up,
      by simpa [Machines.Rfc.madeDown, ipConfigRfc, List.flatMap_append] using hKept.down⟩

variable {R MB : Usize}

/-- Two-mode invariant: `.stable` carries full `IpControlAt` at the live config;
`.staged` preserves the pre-change `baseAt` witness for preceding history
together with `IpConfigStable`, `IpLiveBounds`, and `Owes` on `ip.host.icmp`. -/
inductive IpConfigMode (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (ip : StackDriven.IpState R MB) (log : List Whole.Ev)
    (calls : List IpControlEv) (q : Whole.State) (liveOwed : List StackBoundary.Frame) : Prop where
  | stable (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
      (atIp : IpControlAt hosts c e4 e6 g4 g6 ctor ip log calls q) (owedEq : liveOwed = q.owed)
  | staged (baseC : Config) (baseE4 : List Cidr4) (baseE6 : List Cidr6)
      (g4 : List U32) (g6 : List U128) (baseIp : StackDriven.IpState R MB)
      (baseAt : IpControlAt hosts baseC baseE4 baseE6 g4 g6 ctor baseIp log calls q)
      (stableFields : IpConfigStable baseIp ip) (bounds : IpLiveBounds ip)
      (owed : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp liveOwed)

structure IpConfigRelBody (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (ip : StackDriven.IpState R MB) (g₂ : List IpConfigEv) (h₂ : List IpControlEv)
    (q : Whole.State) (liveOwed : List StackBoundary.Frame) : Prop where
  mode : IpConfigMode hosts ctor ip (ipConfigHostLog g₂) h₂ q liveOwed
  kept : Kept (ipConfigRfc hosts ipChoices) ipControlReading g₂ h₂

def IpConfigRel (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (ip : StackDriven.IpState R MB) (g₂ : List IpConfigEv) (h₂ : List IpControlEv) : Prop :=
  ∃ q liveOwed, IpConfigRelBody hosts ctor ip g₂ h₂ q liveOwed

namespace IpConfigRelBody

variable {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
  {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
  {q : Whole.State} {liveOwed : List StackBoundary.Frame}

theorem bounds (r : IpConfigRelBody hosts ctor ip g₂ h₂ q liveOwed) : IpLiveBounds ip := by
  cases r.mode with
  | stable _ _ _ _ _ atIp _ => exact IpLiveBounds.of_ipInv atIp.inv
  | staged _ _ _ _ _ _ _ _ hb _ => exact hb

theorem live_owed (r : IpConfigRelBody hosts ctor ip g₂ h₂ q liveOwed) :
    Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp liveOwed := by
  cases r.mode with
  | stable _ _ _ _ _ atIp hEq => rw [hEq]; exact atIp.inv.owed
  | staged _ _ _ _ _ _ _ _ _ ho => exact ho

theorem step_staged (r : IpConfigRelBody hosts ctor ip g₂ h₂ q liveOwed)
    {ip' : StackDriven.IpState R MB} {ev : IpConfigEv} {liveOwed' : List StackBoundary.Frame}
    (hSilent : ∀ e, ev ≠ .normal e) (hStable : IpConfigStable ip ip')
    (hBounds : IpLiveBounds ip') (hOwed : Owes (StackEffect.Tx.ipMem R MB) ip'.host.icmp liveOwed') :
    IpConfigRelBody hosts ctor ip' (g₂ ++ [ev]) h₂ q liveOwed' := by
  have hLog : ipConfigHostLog (g₂ ++ [ev]) = ipConfigHostLog g₂ := by
    cases ev with
    | normal e => exact absurd rfl (hSilent e)
    | clearAddrs4 | add4 _ _ | setRouter4 _ | installRoutes _ _ | configured _ _ | configure6 _ _ _ =>
      simp [ipConfigHostLog]
  refine ⟨?_, ipConfig_kept_append_silent hSilent r.kept⟩; rw [hLog]
  cases r.mode with
  | stable c e4 e6 g4 g6 atIp _ => exact .staged c e4 e6 g4 g6 ip atIp hStable hBounds hOwed
  | staged c e4 e6 g4 g6 baseIp baseAt hSt _ _ =>
    exact .staged c e4 e6 g4 g6 baseIp baseAt (hSt.trans hStable) hBounds hOwed

end IpConfigRelBody

namespace IpConfigRel

variable {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
  {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}

theorem of_ipControlAt {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {log : List Whole.Ev} {q : Whole.State}
    (atIp : IpControlAt hosts c e4 e6 g4 g6 ctor ip log h₂ q) :
    IpConfigRel hosts ctor ip (log.map .normal) h₂ :=
  ⟨q, q.owed, by rw [ipConfigHostLog_map_normal]; exact .stable c e4 e6 g4 g6 atIp rfl,
    ipConfig_kept_of_normal atIp.kept⟩

theorem of_ipRelHosts {base : Config} {v4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {log : List Whole.Ev} {original : List IpLayerTop.IpEv}
    (rel : IpRelHosts (StackEffect.stackMem R MB) hosts base v4 g4 g6 ctor ip log original) :
    IpConfigRel hosts ctor ip (log.map .normal) (original.map ipHostEvent) := by
  obtain ⟨_, _, _, _, atIp⟩ := IpControlAt.of_hosts rel; exact of_ipControlAt atIp

theorem clearAddrs4_step (rel : IpConfigRel hosts ctor ip g₂ h₂) :
    ∃ ip', applyIpRoutesCall ip .clearAddrs4 = ok ip' ∧
      liveAddrs4 ip' = [] ∧ liveGateway4 ip' = liveGateway4 ip ∧
      liveRoutes4 ip' = liveRoutes4 ip ∧ liveRoutes6 ip' = liveRoutes6 ip ∧
      ip'.host.icmp = ip.host.icmp ∧ IpConfigStable ip ip' ∧
      IpConfigRel hosts ctor ip' (g₂ ++ [.clearAddrs4]) h₂ := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨hrun, hv4, hgw, hr4, hr6, _, _, hicmp, hst, hb'⟩ := apply_clearAddrs4_exact body.bounds
  exact ⟨_, hrun, hv4, hgw, hr4, hr6, hicmp, hst,
    ⟨q, liveOwed, body.step_staged (fun _ h => IpConfigEv.noConfusion h) hst hb' (by rw [hicmp]; exact body.live_owed)⟩⟩

theorem add4_step (rel : IpConfigRel hosts ctor ip g₂ h₂) (cidr : Cidr4) :
    ∃ added ip', applyIpRoutesCall ip (.add4 cidr) = ok ip' ∧
      (added = true → liveAddrs4 ip' = liveAddrs4 ip ++ [cidr] ∧ ∀ e ∈ liveAddrs4 ip', Addr4Ok (liveAddrs4 ip') e) ∧
      (added = false → liveAddrs4 ip' = liveAddrs4 ip) ∧
      liveGateway4 ip' = liveGateway4 ip ∧ liveRoutes4 ip' = liveRoutes4 ip ∧
      liveRoutes6 ip' = liveRoutes6 ip ∧ ip'.host.icmp = ip.host.icmp ∧
      IpConfigStable ip ip' ∧ IpConfigRel hosts ctor ip' (g₂ ++ [.add4 cidr added]) h₂ := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨added, ip', _, hrun, hst, hb', hicmp, hcfg, _, _, hr4, hr4l, hr6, hr6l, _, _, _, _, _, _, _, hT, hF, _⟩ :=
    apply_add4_exact body.bounds cidr
  exact ⟨added, ip', hrun, hT, hF, by simp [liveGateway4, hcfg], by simp [liveRoutes4, hr4, hr4l],
    by simp [liveRoutes6, hr6, hr6l], hicmp, hst,
    ⟨q, liveOwed, body.step_staged (fun _ h => IpConfigEv.noConfusion h) hst hb' (by rw [hicmp]; exact body.live_owed)⟩⟩

theorem setRouter4_step (rel : IpConfigRel hosts ctor ip g₂ h₂) (gw4 : U32) :
    ∃ ip', applyIpRoutesCall ip (.setRouter4 gw4) = ok ip' ∧
      liveGateway4 ip' = gw4 ∧ liveAddrs4 ip' = liveAddrs4 ip ∧
      liveRoutes4 ip' = liveRoutes4 ip ∧ liveRoutes6 ip' = liveRoutes6 ip ∧
      ip'.host.icmp = ip.host.icmp ∧ IpConfigStable ip ip' ∧
      IpConfigRel hosts ctor ip' (g₂ ++ [.setRouter4 gw4]) h₂ := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨hrun, hgw, hv4, hr4, hr6, _, _, hicmp, hst, hb'⟩ := apply_setRouter4_exact body.bounds gw4
  exact ⟨_, hrun, hgw, hv4, hr4, hr6, hicmp, hst,
    ⟨q, liveOwed, body.step_staged (fun _ h => IpConfigEv.noConfusion h) hst hb' (by rw [hicmp]; exact body.live_owed)⟩⟩

theorem installRoutes_step (rel : IpConfigRel hosts ctor ip g₂ h₂) (routing : Routing) :
    ∃ ip', applyIpRoutesCall ip (.installRoutes routing) = ok ip' ∧
      ip'.host.routes4_len.val = min routing.routes4_len.val (min 8 ip.host.route_limits.1.val) ∧
      ip'.host.routes6_len.val = min routing.routes6_len.val (min 8 ip.host.route_limits.2.val) ∧
      liveRoutes4 ip' = routing.routes4.val.take ip'.host.routes4_len.val ∧
      liveRoutes6 ip' = routing.routes6.val.take ip'.host.routes6_len.val ∧
      liveAddrs4 ip' = liveAddrs4 ip ∧ liveGateway4 ip' = liveGateway4 ip ∧
      ip'.host.icmp = ip.host.icmp ∧ IpConfigStable ip ip' ∧
      IpConfigRel hosts ctor ip' (g₂ ++ [.installRoutes (liveRoutes4 ip') (liveRoutes6 ip')]) h₂ := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨ip', hrun, hst, hb', hc4, hc6, hr4, hr6, hicmp, hcfg, hv4, hv4l, _, _, _, _, _, _, _⟩ :=
    apply_installRoutes_exact body.bounds routing
  exact ⟨ip', hrun, hc4, hc6, hr4, hr6, by simp [liveAddrs4, hv4, hv4l], by simp [liveGateway4, hcfg],
    hicmp, hst, ⟨q, liveOwed, body.step_staged (fun _ h => IpConfigEv.noConfusion h) hst hb' (by rw [hicmp]; exact body.live_owed)⟩⟩

theorem configured_step (rel : IpConfigRel hosts ctor ip g₂ h₂) :
    ∃ ip', applyIpRoutesCall ip .configured = ok ip' ∧
      ip'.host.redirect4_set = false ∧ ip'.host.has_pmtu4 = false ∧
      liveAddrs4 ip' = liveAddrs4 ip ∧ liveGateway4 ip' = liveGateway4 ip ∧
      liveRoutes4 ip' = liveRoutes4 ip ∧ liveRoutes6 ip' = liveRoutes6 ip ∧
      ip'.host.icmp = ip.host.icmp ∧ IpConfigStable ip ip' ∧
      IpConfigRel hosts ctor ip' (g₂ ++ [.configured ip.host.redirect4_set ip.host.has_pmtu4]) h₂ := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨ip', hrun, hst, hb', hred, _, hpm, _, _, _, _, _, hicmp, hcfg, hv4, hv4l, _, _, hr4, hr4l, hr6, hr6l, _⟩ :=
    apply_configured_exact body.bounds
  exact ⟨ip', hrun, hred, hpm, by simp [liveAddrs4, hv4, hv4l], by simp [liveGateway4, hcfg],
    by simp [liveRoutes4, hr4, hr4l], by simp [liveRoutes6, hr6, hr6l], hicmp, hst,
    ⟨q, liveOwed, body.step_staged (fun _ h => IpConfigEv.noConfusion h) hst hb' (by rw [hicmp]; exact body.live_owed)⟩⟩

/-- Stage 6: `.configure6` advances `IpConfigRel` silently (`h₂` unchanged) under
the exact documented scope `routes6_len = 0#usize ∨ icmp.len = 0#usize`. -/
theorem configure6_step (rel : IpConfigRel hosts ctor ip g₂ h₂)
    (hScope : ip.host.routes6_len = 0#usize ∨ ip.host.icmp.len = 0#usize)
    (now : U64) (addrs6 : Slice Cidr6) (router6 : U128) :
    ∃ ip', applyIpRoutesCall ip (.configure6 now addrs6 router6) = ok ip' ∧
      ip'.host.six.len.val = min addrs6.length 8 ∧ ip'.host.six.gateway = router6 ∧
      liveAddrs6 ip' = [] ∧ liveGateway6 ip' = IpLayerSix.gatewayOf ip'.host.six ∧
      liveAddrs4 ip' = liveAddrs4 ip ∧ liveGateway4 ip' = liveGateway4 ip ∧
      liveRoutes4 ip' = liveRoutes4 ip ∧ liveRoutes6 ip' = liveRoutes6 ip ∧
      IpConfigStable ip ip' ∧
      IpConfigRel hosts ctor ip' (g₂ ++ [.configure6 now (addrs6.val.take (min addrs6.length 8)) router6]) h₂ := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨ip', hrun, hst, hb', hlen, hgw6, _, _, _, _, hv6, hgw6', _, hv4, hgw4, hr4, hr6, howed'⟩ :=
    apply_configure6_exact body.bounds body.live_owed hScope now addrs6 router6
  exact ⟨ip', hrun, hlen, hgw6, hv6, hgw6', hv4, hgw4, hr4, hr6, hst,
    ⟨q, liveOwed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') []),
      body.step_staged (fun _ h => IpConfigEv.noConfusion h) hst hb' howed'⟩⟩

theorem next_hop4_lookup (rel : IpConfigRel hosts ctor ip g₂ h₂) (src dst : U32) (tos : U8) (now : U64) :
    ∃ staticGateway : Option U32,
      LongestPrefixRoute4
        ((liveRoutes4 ip).map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip.host src dst tos now =
        ok (hop4WithStatic ip.host.config (liveAddrs4 ip) (redirOf ip.host) staticGateway src dst tos) := by
  obtain ⟨_, _, body⟩ := rel; exact ip_next_hop4_live_lookup body.bounds src dst tos now

theorem next_hop6_lookup (rel : IpConfigRel hosts ctor ip g₂ h₂) (dst : U128) (now : U64) :
    ∃ staticGateway : Option U128,
      LongestPrefixRoute6
        ((liveRoutes6 ip).map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop6_at (StackEffect.Tx.ipMem R MB) ip.host dst now =
        ok ((hop6Of (staticGateway.getD (liveGateway6 ip)) (liveAddrs6 ip) dst).map
          (fun gateway => .V6 (core.num.U128.to_be_bytes gateway))) := by
  obtain ⟨_, _, body⟩ := rel; exact ip_next_hop6_live_lookup body.bounds dst now

/-- Actual `take_failed_v6` report-path replay on `IpConfigRel`: surfaces any
populated `ip.failed_v6` token onto `h₂` (`.failedUp`) and preserves `IpConfigRel`. -/
theorem take_failed_v6_step (rel : IpConfigRel hosts ctor ip g₂ h₂) :
    let token := if ip.failed_v6 = 0#u64 then none else some ip.failed_v6
    let next : StackDriven.IpState R MB := { ip with failed_v6 := 0#u64 }
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
      (StackEffect.Tx.ipMem R MB) ip = ok (token, next) ∧
    IpConfigRel hosts ctor next g₂ (h₂ ++ token.toList.map fun t => .failedUp t.val) := by
  intro token next
  refine ⟨IpEffect.ip_take_failed_v6_effect (StackEffect.Tx.ipMem R MB) ip, ?_⟩
  obtain ⟨q, liveOwed, body⟩ := rel
  have hKept' : Kept (ipConfigRfc hosts ipChoices) ipControlReading g₂
      (h₂ ++ token.toList.map fun t => .failedUp t.val) := by
    by_cases empty : ip.failed_v6 = 0#u64
    · simpa only [token, empty, ↓reduceIte, Option.toList_none, List.map_nil, List.append_nil] using body.kept
    · have p := body.kept
      exact ⟨p.allowed, by simpa [token, empty, tookBelow_append, tookBelow] using p.below,
        by simpa [token, empty, tookAbove_append, tookAbove] using p.above,
        by simpa [token, empty] using p.up, by simpa [token, empty] using p.down⟩
  have hKeptBase : ∀ {calls : List IpControlEv} {log : List Whole.Ev},
      Kept (Whole.whole hosts ipChoices) ipControlReading log calls →
      Kept (Whole.whole hosts ipChoices) ipControlReading log
        (calls ++ token.toList.map fun t => .failedUp t.val) := fun hK => by
    by_cases empty : ip.failed_v6 = 0#u64
    · simpa only [token, empty, ↓reduceIte, Option.toList_none, List.map_nil, List.append_nil] using hK
    · exact ⟨hK.allowed, by simpa [token, empty, tookBelow_append, tookBelow] using hK.below,
        by simpa [token, empty, tookAbove_append, tookAbove] using hK.above,
        by simpa [token, empty] using hK.up, by simpa [token, empty] using hK.down⟩
  refine ⟨q, liveOwed, ?_, hKept'⟩
  cases body.mode with
  | stable c e4 e6 g4 g6 atIp hEq =>
    exact .stable c e4 e6 g4 g6 { atIp with
      inv := IpInvFrame.inv_frame atIp.inv [] [] (by ip_frame_same) (by ip_frame_same) (by ip_frame_rest)
      kept := hKeptBase atIp.kept } hEq
  | staged c e4 e6 g4 g6 baseIp baseAt hSt hb ho =>
    obtain ⟨hR, hD, hRt, _, hN, hAcq⟩ := hSt
    exact .staged c e4 e6 g4 g6 { baseIp with failed_v6 := 0#u64 } { baseAt with
      inv := IpInvFrame.inv_frame baseAt.inv [] [] (by ip_frame_same) (by ip_frame_same) (by ip_frame_rest)
      kept := hKeptBase baseAt.kept } ⟨hR, hD, hRt, rfl, hN, hAcq⟩
      ⟨hb.memLaws, hb.v4Len, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen,
        hb.mtuGe, hb.mtuLe, hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩ ho

/-- Actual `ipTakes.pull` step on `IpConfigRel`: natively returns `(.Nothing, ip)`
(`IpLayerSend.pull_spec`) while preserving `IpConfigRel` and leaving any populated
`ip.failed_v6` token and `ip.host.icmp` (`liveOwed`) queue intact for actual
`take_failed_v6` and `prepare`/`emit` replay. -/
theorem pull_step (rel : IpConfigRel hosts ctor ip g₂ h₂) (now : U64) :
    (StackDriven.Prepare.ipTakes R MB).pull ip now = ok (.Nothing, ip) ∧
    IpConfigRel hosts ctor ip g₂ h₂ ∧
    ∃ liveOwed, Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp liveOwed := by
  obtain ⟨q, liveOwed, body⟩ := rel
  exact ⟨IpLayerSend.pull_spec (StackEffect.Tx.ipMem R MB) ip now, ⟨q, liveOwed, body⟩, liveOwed, body.live_owed⟩

/-- Clean `IpInv` re-entry after IPv4 address / default-router replacement +
`.configured`: re-establishes full `IpInv` at the **new** IPv4 config
`(ip'.host.config, liveAddrs4 ip')` when static routes/`owed`/`reasm` are empty
and `liveAddrs4 ip'` is valid. -/
theorem configured_restores_ipInv
    {baseC : Config} {baseE4 : List Cidr4} {baseE6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {baseIp ip' : StackDriven.IpState R MB} {q : Whole.State}
    (hBase : IpInv (StackEffect.Tx.ipMem R MB) baseC baseE4 baseE6 g4 g6 baseIp q)
    (hStable : IpConfigStable baseIp ip')
    (hCfg : ip'.host.config = { baseC with gateway4 := ip'.host.config.gateway4 })
    (hV4Len : ip'.host.v4_len.val ≤ 4) (hV4Ok : ∀ e ∈ liveAddrs4 ip', Addr4Ok (liveAddrs4 ip') e)
    (hR4 : ip'.host.routes4_len = 0#usize) (hR6 : ip'.host.routes6_len = 0#usize)
    (hRed : ip'.host.redirect4_set = false)
    (hLast4 : ip'.host.last4 = (0#u32, none)) (hLast6 : ip'.host.last6 = (0#u128, 0#u128, none))
    (hHasP4 : ip'.host.has_pmtu4 = false) (hAllNo : ∀ row ∈ ip'.host.pmtu4.val, row = NO_PMTU4)
    (hPay4 : ip'.host.payload_max.1.val = baseC.mtu.val - 20)
    (hPay6 : ip'.host.payload_max.2.val = min (IpLayerPmtu.hostMtu6 baseIp.host - 40) 65535)
    (hV6 : ip'.host.v6 = baseIp.host.v6) (hV6l : ip'.host.v6_len = baseIp.host.v6_len)
    (hG4 : ip'.host.groups4 = baseIp.host.groups4) (hG4l : ip'.host.groups4_len = baseIp.host.groups4_len)
    (hG6 : ip'.host.groups6 = baseIp.host.groups6) (hG6l : ip'.host.groups6_len = baseIp.host.groups6_len)
    (hIcmp : ip'.host.icmp = baseIp.host.icmp)
    (hLim : ip'.host.limit = baseIp.host.limit) (hLim4 : ip'.host.limit4 = baseIp.host.limit4)
    (hId4 : ip'.host.ident4 = baseIp.host.ident4) (hId4w : ip'.host.ident4_wake = baseIp.host.ident4_wake)
    (hPmtu6 : ip'.host.pmtu6 = baseIp.host.pmtu6) (hPmtuE : ip'.host.path_mtu_entries = baseIp.host.path_mtu_entries)
    (hHasP6 : ip'.host.has_pmtu6 = baseIp.host.has_pmtu6) (hLinkMtu6 : ip'.host.link_mtu6 = baseIp.host.link_mtu6)
    (hSix : ip'.host.six = baseIp.host.six) (hAddrLim : ip'.host.address_limits = baseIp.host.address_limits)
    (hOwedNil : q.owed = []) (hReasmNil : q.reasm = []) :
    let q' : Whole.State :=
      { q with
        paths := { q.paths with routes := [] }
        pmtu4 := ⟨q.pmtu4.count, fun _ => none, fun _ => none, fun _ => false⟩ }
    IpInv (StackEffect.Tx.ipMem R MB) ip'.host.config (liveAddrs4 ip') baseE6 g4 g6 ip' q' := by
  intro q'; obtain ⟨hReasm, _, _, _, hNow, hAcq⟩ := hStable
  have hMtu : ip'.host.config.mtu = baseC.mtu := by rw [hCfg]
  have hTimeout : ip'.host.config.reassembly_timeout_ms = baseC.reassembly_timeout_ms := by rw [hCfg]
  have hPmtuExp : ip'.host.config.path_mtu_expiry_ms = baseC.path_mtu_expiry_ms := by rw [hCfg]
  have hMtu6Eq : IpLayerPmtu.hostMtu6 ip'.host = IpLayerPmtu.hostMtu6 baseIp.host := by
    simp only [IpLayerPmtu.hostMtu6, hMtu, hLinkMtu6, hBase.cfgEq]
  have hCfg6Eq : (q'.cfg6 (hostOf ip'.host.config (liveAddrs4 ip') baseE6 g4 g6)).mtu6 =
      (q.cfg6 (hostOf baseC baseE4 baseE6 g4 g6)).mtu6 := by
    dsimp only [q', Whole.State.cfg6, HostConfig.withLinkMtu6]; cases q.linkMtu6 <;> simp [hostOf, RfcFormIpReading.ipHostOf, hMtu]
  have hP4View : IpLayerPmtu.Pmtu4View (StackEffect.Tx.ipMem R MB) ip'.host ip'.host.pmtu4.to_slice := by
    obtain ⟨entries0, view0, _, _, _⟩ := hBase.pmtu4
    have hLenEq : ip'.host.pmtu4.to_slice.length = entries0.length := by
      have : entries0 = baseIp.host.pmtu4.to_slice := Result.ok_injective view0.read.symm
      subst this; simp [Array.to_slice, Slice.length]
    refine ⟨rfl, by rw [hPmtuE, hLenEq]; exact view0.fits, by simp [hHasP4], fun _ row hmem => by
      have hno := hAllNo row (by simpa only [Array.val_to_slice] using List.mem_of_mem_take hmem)
      simp [hno, NO_PMTU4]⟩
  have hP4Count : q.pmtu4.count = ip'.host.path_mtu_entries.1.val := by
    obtain ⟨_, _, hest, _, _⟩ := hBase.pmtu4
    simpa [IpLayerPmtu.estimates4, IpLayerPmtu.ipv4CacheAtN, hPmtuE] using congrArg Whole.Pmtu4Cache.count hest
  refine {
    memLaws := hBase.memLaws, cfgEq := rfl
    cfgOk := {
      mtu_ge := by rw [hMtu]; exact hBase.cfgOk.mtu_ge, mtu_le := by rw [hMtu]; exact hBase.cfgOk.mtu_le
      hop_limit_pos := by rw [hCfg]; exact hBase.cfgOk.hop_limit_pos
      reassembly_timeout_pos := by rw [hTimeout]; exact hBase.cfgOk.reassembly_timeout_pos
      any_ip_off := by rw [hCfg]; exact hBase.cfgOk.any_ip_off
      addrs4_ok := hV4Ok, addrs6_ok := hBase.cfgOk.addrs6_ok
      groups4_ok := hBase.cfgOk.groups4_ok, groups6_ok := hBase.cfgOk.groups6_ok }
    pmax := {
      payload4 := by rw [hMtu]; exact hPay4, payload6 := by rw [hCfg6Eq, hBase.pmax.mtu6_eq]; exact hPay6
      mtu6_eq := by rw [hCfg6Eq, hMtu6Eq]; exact hBase.pmax.mtu6_eq
      mtu6_floor := by rw [hCfg6Eq, hMtu]; exact hBase.pmax.mtu6_floor
      mtu6_le := by rw [hCfg6Eq, hMtu]; exact hBase.pmax.mtu6_le }
    addr4 := ⟨ip'.host.v4.to_slice, rfl, by simpa [Array.to_slice, Slice.length] using hV4Len,
      by simp only [Array.val_to_slice, liveAddrs4]⟩
    addr6 := by rw [hV6, hV6l]; exact hBase.addr6
    groups4Len := by rw [hG4l]; exact hBase.groups4Len, groups4Take := by rw [hG4, hG4l]; exact hBase.groups4Take
    groups6Len := by rw [hG6l]; exact hBase.groups6Len, groups6Take := by rw [hG6, hG6l]; exact hBase.groups6Take
    last4 := by intro _ _ h; simp [hLast4] at h, last4Redir := by intro h; simp [hRed] at h
    redirGateway := by intro h; simp [hRed] at h, last6 := by intro _ _ _ h; simp [hLast6] at h
    reasm := by
      have hr := hBase.reasm; rw [hReasmNil] at hr
      change IpLayerReassemble.ReasmInv _ _ _ q.reasm; rw [hReasmNil]
      refine ⟨by rw [hReasm]; exact hr.wf, List.Pairwise.nil, fun ss bs hss hbs => ?_⟩
      rw [hReasm] at hss hbs ⊢; obtain ⟨hE, hAct, _⟩ := hr.matchSlices ss bs hss hbs
      exact ⟨hE, fun i hi hilen hA => by obtain ⟨_, hm, _⟩ := hAct i hi hilen hA; simp at hm,
        fun _ _ hm => by simp at hm⟩
    reasmV4Ok := by intro _ _ hm; simp [q', hReasmNil] at hm
    owed := by rw [hIcmp]; exact hBase.owed, icmpCountHalf := by rw [hIcmp]; exact hBase.icmpCountHalf
    icmpSizeMtu := by rw [hMtu, hIcmp]; exact hBase.icmpSizeMtu, icmpSizeMax := by rw [hIcmp]; exact hBase.icmpSizeMax
    owedOk := by intro _ hm; simp [q', hOwedNil] at hm
    limit := by rw [hLim]; exact hBase.limit, limit4 := by rw [hLim4]; exact hBase.limit4
    limitLeNow := by rw [hLim, hNow]; exact hBase.limitLeNow, nowBelowMax := by rw [hNow]; exact hBase.nowBelowMax
    paths := ⟨hBase.paths.1, by rw [hMtu]; exact hBase.paths.2.1,
      fun _ hm => by simp [q'] at hm, fun _ _ _ _ hr => by simp [redirOf, hRed] at hr⟩
    ident4Valid := by rw [hId4]; exact hBase.ident4Valid
    ident4Clock := by rw [hId4, hNow]; simpa [hostOf, RfcFormIpReading.ipHostOf, hTimeout] using hBase.ident4Clock
    ident4Deadline := by rw [hId4w, hNow]; simpa [hostOf, RfcFormIpReading.ipHostOf, hTimeout] using hBase.ident4Deadline
    sent4Ids := by rw [hId4, hNow]; simpa [hostOf, RfcFormIpReading.ipHostOf, hTimeout] using hBase.sent4Ids
    heldNone := hBase.heldNone, anyIpOff := by rw [hCfg]; exact hBase.anyIpOff
    routes4Empty := hR4, routes6Empty := hR6
    expiry6Min := by rw [hPmtuExp]; exact hBase.expiry6Min, expiry4Min := by rw [hPmtuExp]; exact hBase.expiry4Min
    agedLe := by rw [hNow]; exact hBase.agedLe, slotsFrozen := by rw [hReasm]; exact hBase.slotsFrozen
    ringFrozen := by rw [hIcmp]; exact hBase.ringFrozen
    dataRoom := by rw [hReasm]; simpa [FictionetSpec.Ip.Host.limit4, hostOf, RfcFormIpReading.ipHostOf, hMtu] using hBase.dataRoom
    reassemblyData4 := by rw [hReasm]; exact hBase.reassemblyData4
    sound := by intro _ _ hm; simp [q', hReasmNil] at hm, v4Live := by intro _ _ _ _ _ hm; simp [q', hReasmNil] at hm
    pmtu := by
      obtain ⟨e6s, v6, hcnt, hpth, hok⟩ := hBase.pmtu
      exact ⟨e6s, ⟨by rw [hPmtu6]; exact v6.read, by rw [hPmtuE]; exact v6.fits,
        by rw [hHasP6, hPmtuE]; exact v6.empty⟩, by rw [hPmtuE]; exact hcnt,
        by rw [hPmtuExp, ← hBase.cfgEq]; exact hpth, by rw [hMtu]; exact hok⟩
    pmtu4 := by
      refine ⟨ip'.host.pmtu4.to_slice, hP4View, ?_, fun row hmem => by
        have hno := hAllNo row (by simpa only [Array.val_to_slice] using hmem); simp [hno, NO_PMTU4],
        IpLayerPmtu.times4_of_unlearned (fun row hmem => by
          have hno := hAllNo row (by simpa only [Array.val_to_slice] using hmem); simp [hno, NO_PMTU4])⟩
      dsimp only [q', IpLayerPmtu.estimates4, IpLayerPmtu.ipv4CacheAtN]; rw [hP4Count]
      congr 1 <;> (funext idx; cases hg : (ip'.host.pmtu4.to_slice.val.take ip'.host.path_mtu_entries.1.val)[idx]? with
        | none => rfl
        | some row =>
          have hno := hAllNo row (by simpa only [Array.val_to_slice] using List.mem_of_mem_take (List.mem_of_getElem? hg))
          simp [hno, NO_PMTU4])
    acquiring4 := by rw [hAcq]; exact hBase.acquiring4, sixLen := by rw [hSix]; exact hBase.sixLen
    six := by rw [hSix, hCfg]; exact hBase.six
    sixFit := ⟨by rw [hSix]; exact hBase.sixFit.valid, by rw [hSix, hAddrLim]; exact hBase.sixFit.limit,
      by rw [hSix, hV6]; exact hBase.sixFit.arena, by rw [hSix, hMtu, ← hBase.cfgEq]; exact hBase.sixFit.mtu⟩
    holdNone := by rw [hReasm]; exact hBase.holdNone }

end IpConfigRel

end EvolvingConfig

#print axioms fixed_host_conflicts_ipv4_replace
#print axioms routes4Empty_conflicts_installed_route4
#print axioms routes6Empty_conflicts_installed_route6
#print axioms configured_breaks_pathsInv_with_redirect
#print axioms static_hostStep_excludes_bulk_redirect_clear
#print axioms configured_breaks_pmtu4Related_when_learned
#print axioms static_hostStep_excludes_bulk_pmtu4_clear
#print axioms static_hostStep_excludes_configure6_change
#print axioms static_runs_excludes_configure6_change
#print axioms IpConfigRel.of_ipControlAt
#print axioms IpConfigRel.of_ipRelHosts
#print axioms IpConfigRel.clearAddrs4_step
#print axioms IpConfigRel.add4_step
#print axioms IpConfigRel.setRouter4_step
#print axioms IpConfigRel.installRoutes_step
#print axioms IpConfigRel.configured_step
#print axioms IpConfigRel.configure6_step
#print axioms IpConfigRel.next_hop4_lookup
#print axioms IpConfigRel.next_hop6_lookup
#print axioms IpConfigRel.take_failed_v6_step
#print axioms IpConfigRel.pull_step
#print axioms IpConfigRel.configured_restores_ipInv

end StackGlue.Poll
