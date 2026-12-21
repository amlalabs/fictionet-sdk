import StackProofs.Top.Glue.PollEntryIpConfiguredInv

/-! Unconditional commit recovery over actual native `Stack.configure ... = ok (true, out)`
(`configured_commit_recovers_ip_control`, `_of_stable`, `_of_staged`), first usable
ordinary IP operations on `IpConfiguredControlAt` / `IpConfiguredInv` (live next-hop
lookups with nonempty static routes, `pull`, `take_failed_v6`, `wake`, and `emit`
of both live IPv6 and legacy IPv4 owed ICMP frames), and exact-condition frozen
`IpInv` recovery (`configured_commit_recovers_full_ipInv`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section CommitRecovery

variable {R MB : Usize}

/-- Headline recovery theorem over an actual successful native `Stack.configure`
return `(true, out)`: starting from any `IpConfiguredControlAt` (including every
`.stable` `IpConfigRel` and every prior post-commit state, so repeated commits
compose unconditionally), recovers the effective post-commit control invariant
with current IPv4/IPv6 addresses, default routers, nonempty static routes,
revalidated ICMP obligations, live reassemblies, and preserved reading history. -/
theorem configured_commit_recovers_ip_control
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv} {q : Whole.State}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (live : IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 before.ip g₂ h₂ q) :
    let c' : Config :=
      { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
    ∃ (stages : NativeStackConfigureStages before addrs4 addrs4_len addrs6 addrs6_len routing out) (es₂ : List IpConfigEv),
      IpConfiguredPostCommit before addrs6 addrs6_len routing out ∧
      IpConfiguredControlAt hosts ctor c' (liveAddrs4 out.ip) (liveAddrs6 out.ip)
        (liveRoutes4 out.ip) (liveRoutes6 out.ip) g4 g6 out.ip (g₂ ++ es₂) h₂
        (configuredState q out.ip (stages.rechecked q.owed)) := by
  intro c'
  obtain ⟨stages, es₂, _, _, body, post, -⟩ := stack_configure_post_commit_fields hcfg live.rel
  obtain ⟨_, owes⟩ := stack_configure_post_commit_native stages live.inv.bounds live.inv.owed
  have rel' : IpConfigRel hosts ctor out.ip (g₂ ++ es₂) h₂ := ⟨_, _, body⟩
  exact ⟨stages, es₂, post, {
    rel := rel'
    inv := ipConfiguredInv_of_post_commit live.inv stages post owes
    entries := live.entries
    clock := ipConfigRel_clock rel'
    aged := by show q.aged = out.ip.host.now.val; rw [post.aux.stable.2.2.2.2.1]; exact live.aged }⟩

/-- Direct recovery entry from a `.stable` `IpConfigRelBody`. -/
theorem configured_commit_recovers_ip_control_of_stable
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    {q : Whole.State} {liveOwed : List StackBoundary.Frame}
    {atIp : IpControlAt hosts c e4 e6 g4 g6 ctor before.ip (ipConfigHostLog g₂) h₂ q}
    {owedEq : liveOwed = q.owed}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (body : IpConfigRelBody hosts ctor before.ip g₂ h₂ q liveOwed)
    (hStable : body.mode = .stable c e4 e6 g4 g6 atIp owedEq) :
    let c' : Config :=
      { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
    ∃ (stages : NativeStackConfigureStages before addrs4 addrs4_len addrs6 addrs6_len routing out) (es₂ : List IpConfigEv),
      IpConfiguredPostCommit before addrs6 addrs6_len routing out ∧
      IpConfiguredControlAt hosts ctor c' (liveAddrs4 out.ip) (liveAddrs6 out.ip)
        (liveRoutes4 out.ip) (liveRoutes6 out.ip) g4 g6 out.ip (g₂ ++ es₂) h₂
        (configuredState q out.ip (stages.rechecked q.owed)) :=
  configured_commit_recovers_ip_control hcfg
    (IpConfiguredControlAt.of_ipConfigRel_stable (atIp := atIp) (owedEq := owedEq) body hStable)

/-- Direct recovery entry from a `.staged` `IpConfigRelBody` once a full native
`Stack.configure` commit completes. The staged relation does not say what the state
`before` has of the IPv6 table and the IPv4 path MTUs, which a configuration keeps, so
two premises do. -/
theorem configured_commit_recovers_ip_control_of_staged
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {baseC : Config} {baseE4 : List Cidr4} {baseE6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {baseIp : StackDriven.IpState R MB}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    {q : Whole.State} {liveOwed : List StackBoundary.Frame}
    {baseAt : IpControlAt hosts baseC baseE4 baseE6 g4 g6 ctor baseIp (ipConfigHostLog g₂) h₂ q}
    {hSt : IpConfigStable baseIp before.ip} {hb : IpLiveBounds before.ip}
    {ho : Owes (StackEffect.Tx.ipMem R MB) before.ip.host.icmp liveOwed}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (body : IpConfigRelBody hosts ctor before.ip g₂ h₂ q liveOwed)
    (_hStaged : body.mode = .staged baseC baseE4 baseE6 g4 g6 baseIp baseAt hSt hb ho)
    (hAuxBase : IpConfigAuxPreserved baseIp before.ip)
    (hPmtu4 : before.ip.host.has_pmtu4 = baseIp.host.has_pmtu4 ∧ before.ip.host.pmtu4 = baseIp.host.pmtu4)
    (hSixMtu : SomeUnique before.ip.host.six → 1280 ≤ baseC.mtu.val)
    (hOwedWire : ∀ f ∈ liveOwed, f.bytes.length ≤ baseC.mtu.val ∧ f.tos = 0) :
    let c' : Config :=
      { baseC with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
    ∃ (stages : NativeStackConfigureStages before addrs4 addrs4_len addrs6 addrs6_len routing out) (es₂ : List IpConfigEv),
      IpConfiguredPostCommit before addrs6 addrs6_len routing out ∧
      IpConfiguredControlAt hosts ctor c' (liveAddrs4 out.ip) (liveAddrs6 out.ip)
        (liveRoutes4 out.ip) (liveRoutes6 out.ip) g4 g6 out.ip (g₂ ++ es₂) h₂
        (configuredState q out.ip (stages.rechecked liveOwed)) := by
  intro c'
  obtain ⟨stages⟩ := Stack_configure_native_stages hcfg
  obtain ⟨es₂, body', post⟩ := stack_configure_post_commit_body stages body
  have hAuxAll : IpConfigAuxPreserved baseIp out.ip := hAuxBase.trans post.aux
  have hPay4 : out.ip.host.payload_max.1.val = baseIp.host.config.mtu.val - 20 := by
    rw [post.payloadMax4, hAuxBase.mtuEq]
  have hPay6 : out.ip.host.payload_max.2.val = min (IpLayerPmtu.hostMtu6 baseIp.host - 40) 65535 := by
    rw [post.payloadMax6, hAuxBase.hostMtu6Eq]
  have hWire : ∀ f ∈ stages.rechecked liveOwed, f.bytes.length ≤ baseC.mtu.val ∧ f.tos = 0 := fun f hf => by
    obtain ⟨old, inside, bytes, tos⟩ := stages.rechecked_octets hf
    rw [bytes, tos]; exact hOwedWire old inside
  have hInvBuilt := build_post_commit_inv (IpConfiguredInv.of_ipInv baseAt.inv) hAuxAll post.bounds
    rfl post.gateway6Eq post.v4Ok post.addrs6Eq (fun held => hSixMtu (post.unique_before held))
    post.sixValid post.redirectGateway post.last4Cleared post.last6Cleared.1
    ⟨post.pmtu4Kept.1.trans hPmtu4.1, post.pmtu4Kept.2.trans hPmtu4.2⟩ hPay4 hPay6 body'.live_owed hWire
    (fun noRoutes => stages.rechecked_owed_ok post.bounds noRoutes post.gateway6Eq hOwedWire)
  have hRel' : IpConfigRel hosts ctor out.ip (g₂ ++ es₂) h₂ := ⟨q, _, body'⟩
  refine ⟨stages, es₂, post, {
    rel := hRel'
    inv := by simpa only [post.gateway4Eq] using hInvBuilt
    entries := baseAt.entries
    clock := ipConfigRel_clock hRel'
    aged := by
      show q.aged = out.ip.host.now.val
      rw [hAuxAll.stable.2.2.2.2.1]; exact baseAt.aged }⟩

end CommitRecovery

section OrdinaryOperations

variable {R MB : Usize}

namespace IpConfiguredControlAt

variable {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
  {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv} {q : Whole.State}

/-- Effective IPv4 next-hop lookup on a recovered state, honoring current IPv4
addresses, default router, and nonempty installed IPv4 static routes. -/
theorem next_hop4_lookup
    (live : IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 ip g₂ h₂ q)
    (src dst : U32) (tos : U8) (now : U64) :
    ∃ staticGateway : Option U32,
      LongestPrefixRoute4
        (r4.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip.host src dst tos now =
        ok (hop4WithStatic c e4 (redirOf ip.host) staticGateway src dst tos) := by
  obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop4_live_lookup live.inv.bounds src dst tos now
    (.of_off _ (by rw [live.inv.cfgEq]; exact live.inv.anyIpOff) _)
  have he4 : liveAddrs4 ip = e4 := by
    obtain ⟨s4, hs4, _, ht4⟩ := live.inv.addr4
    have : s4 = ip.host.v4.to_slice := Result.ok_injective hs4.symm
    subst this; simpa only [Array.val_to_slice, liveAddrs4] using ht4
  rw [live.inv.routes4Take] at hlpm
  rw [live.inv.cfgEq, he4] at hrun
  exact ⟨sg, hlpm, hrun⟩

/-- Effective IPv6 next-hop lookup on a recovered state, honoring current IPv6
addresses, default router, and nonempty installed IPv6 static routes. -/
theorem next_hop6_lookup
    (live : IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 ip g₂ h₂ q)
    (dst : U128) (now : U64) :
    ∃ staticGateway : Option U128,
      LongestPrefixRoute6
        (r6.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop6_at (StackEffect.Tx.ipMem R MB) ip.host dst now =
        ok ((hop6Of (staticGateway.getD c.gateway6) e6 dst).map
          (fun gateway => .V6 (core.num.U128.to_be_bytes gateway))) := by
  obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop6_live_lookup live.inv.bounds dst now
  have he6 : liveAddrs6 ip = e6 := by
    obtain ⟨s6, hs6, _, ht6⟩ := live.inv.addr6
    have : s6 = ip.host.v6.to_slice := Result.ok_injective hs6.symm
    subst this; simpa only [Array.val_to_slice, liveAddrs6] using ht6
  rw [live.inv.routes6Take] at hlpm
  rw [show liveGateway6 ip = c.gateway6 from congrArg Config.gateway6 live.inv.cfgEq, he6] at hrun
  exact ⟨sg, hlpm, hrun⟩

/-- Native `ipTakes.pull` step on `IpConfiguredControlAt`. -/
theorem pull_step
    (live : IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 ip g₂ h₂ q) (now : U64) :
    (StackDriven.Prepare.ipTakes R MB).pull ip now = ok (.Nothing, ip) ∧
    IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 ip g₂ h₂ q :=
  ⟨IpLayerSend.pull_spec (StackEffect.Tx.ipMem R MB) ip now, live⟩

/-- Native `take_failed_v6` step on `IpConfiguredControlAt`, surfacing any
populated `failed_v6` failure token onto `h₂` while preserving `IpConfiguredInv`. -/
theorem take_failed_v6_step
    (live : IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 ip g₂ h₂ q) :
    let token := if ip.failed_v6 = 0#u64 then none else some ip.failed_v6
    let next : StackDriven.IpState R MB := { ip with failed_v6 := 0#u64 }
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
      (StackEffect.Tx.ipMem R MB) ip = ok (token, next) ∧
    IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 next g₂
      (h₂ ++ token.toList.map fun t => .failedUp t.val) q := by
  intro token next
  obtain ⟨hRun, hRel'⟩ := live.rel.take_failed_v6_step
  exact ⟨hRun, {
    rel := hRel'
    inv := { live.inv with
      pmax := ⟨live.inv.pmax.payload4, live.inv.pmax.payload6, live.inv.pmax.mtu6_eq,
        live.inv.pmax.mtu6_floor, live.inv.pmax.mtu6_le⟩ }
    entries := live.entries
    clock := live.clock
    aged := live.aged }⟩

/-- Native `Ip.wake` step on `IpConfiguredControlAt`: returns exact `WakePost`
unconditionally, honoring nonempty routes, live IPv4/IPv6 owed ICMP, and live
IPv4/IPv6 reassemblies. -/
theorem wake_step
    (live : IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 ip g₂ h₂ q) :
    ∃ w : U64, WakePost (StackEffect.Tx.ipMem R MB) ip q w := by
  have hlen : q.owed.length = ip.host.icmp.len.val := live.inv.owed.frames_len
  obtain ⟨rCfg, -, hReasm⟩ := live.inv.reasm
  obtain ⟨_, hiff, _⟩ := reasm_wake_spec (StackEffect.Tx.ipMem R MB) rCfg ip.reasm q.reasm hReasm
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨w, hw_ok, hrun⟩ := IpEffect.ip_wake_effect (StackEffect.Tx.ipMem R MB) ip
    (let ⟨o, read, _⟩ := front_spec (StackEffect.Tx.ipMem R MB) ip.host.icmp q.owed live.inv.owed; ⟨o, read⟩)
  have hnil_iff : q.owed = [] ↔ ip.host.icmp.len.val = 0 := by
    rw [← hlen]; exact List.length_eq_zero_iff.symm
  have hmin : q.owed = [] →
      w.val = min (IpEffect.identificationWake ip.host.ident4_wake) (min ip.host.want_wake.val ip.reasm.earliest.val) :=
    fun h => hrun.quiet (hnil_iff.mp h)
  refine ⟨w, {
    wake_eq := hw_ok, effect := hrun
    owed_zero := fun h none hl => hrun.owed (fun hz => h (hnil_iff.mpr hz)) none hl
    owed_deferred := fun h none hl => hrun.deferred_le (fun hz => h (hnil_iff.mpr hz)) none hl
    want_zero := fun h0 => by
      have hw0 : ip.host.want_wake.val = 0 := by rw [h0]; rfl
      have := hrun.bounded; rw [hw0] at this; omega
    le_earliest := hrun.le_earliest, min_eq := hmin
    earliest_eq := fun hnil hmax hidmax => by
      have hw := hmin hnil
      have h1 : ip.host.want_wake.val = U64.max := by rw [hmax, hmax64]
      have hid : IpEffect.identificationWake ip.host.ident4_wake = U64.max := by rw [hidmax]; rfl
      have h2 : ip.reasm.earliest.val ≤ U64.max := by scalar_tac
      have hwe : w = ip.reasm.earliest := UScalar.eq_of_val_eq (by rw [hw, h1, hid]; omega)
      exact ⟨hwe, by rw [hwe]; exact hiff⟩
    max_idle := fun hnil hwmax => by
      have hw := hmin hnil; rw [hw] at hwmax
      have h1 : ip.host.want_wake.val ≤ U64.max := by scalar_tac
      have h2 : ip.reasm.earliest.val ≤ U64.max := by scalar_tac
      exact ⟨hiff.mpr (by omega), UScalar.eq_of_val_eq (by rw [hmax64]; omega)⟩ }⟩

end IpConfiguredControlAt

/-- Native `Ip.emit` continuation on `IpConfiguredInv`: pops the head frame `f`
of `q.owed = f :: rest` (both live IPv6 owed frames and legacy IPv4 owed frames),
writes exact `f.bytes` into `out'`, advances `host.now`, and preserves
`IpConfiguredInv` at `{ q with owed := rest }`. -/
theorem IpConfiguredInv.emit_owed_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {f : StackBoundary.Frame} {rest : List StackBoundary.Frame} {out : Slice U8}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (howed : q.owed = f :: rest) (now : U64) (hlen : out.length = f.bytes.length) :
    ∃ s' out',
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
        (StackEffect.Tx.ipMem R MB) s now out = ok (s', out') ∧
      out'.length = f.bytes.length ∧ wire out'.val = f.bytes ∧
      s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      IpConfiguredInv c e4 e6 r4 r6 g4 g6 s' { q with owed := rest } := by
  let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
  have htick : Host.tick (StackEffect.Tx.ipMem R MB) s.host now = ok (eff, { s.host with now := eff }) :=
    host_tick_spec (StackEffect.Tx.ipMem R MB) s.host now
  have heff_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val :=
    ipEff_val now s.host.now
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  obtain ⟨q_icmp, out', hpop⟩ :=
    pop_into_spec (StackEffect.Tx.ipMem R MB) s.host.icmp f rest out (howed ▸ hinv.owed) hlen
  let s' : StackDriven.IpState R MB :=
    { s with host := { s.host with now := eff, icmp := q_icmp } }
  have hemit : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      (StackEffect.Tx.ipMem R MB) s now out = ok (s', out') := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
    rw [htick, bind_ok]
    change (icmp.Icmp.pop_into (StackEffect.Tx.ipMem R MB) s.host.icmp out >>= fun (i, out1) =>
      ok ({ s with host := { s.host with now := eff, icmp := i } }, out1)) = ok (s', out')
    rw [hpop.run, bind_tc_ok]
  refine ⟨s', out', hemit, hpop.out_length, hpop.out_wire, heff_val, { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl
    owed := hpop.owes
    icmpCountHalf := by show q_icmp.count.val + q_icmp.count.val ≤ Usize.max; rw [hpop.count_eq]; exact hinv.icmpCountHalf
    icmpSizeMtu := by show c.mtu.val ≤ q_icmp.size.val; rw [hpop.size_eq]; exact hinv.icmpSizeMtu
    icmpSizeMax := by show q_icmp.size.val ≤ 65535; rw [hpop.size_eq]; exact hinv.icmpSizeMax
    owedWire := fun x hx => hinv.owedWire x (by rw [howed]; exact List.mem_cons_of_mem _ hx)
    owedOk6 := fun hr6 x hx hne => hinv.owedOk6 hr6 x (by rw [howed]; exact List.mem_cons_of_mem _ hx) hne
    limitLeNow := Nat.le_trans hinv.limitLeNow heff_ge
    nowBelowMax := by show eff.val < U64.max; have := hinv.nowBelowMax; omega
    ident4Clock := hinv.ident4Clock.advance heff_ge
    ident4Deadline := hinv.ident4Deadline.trans (Nat.add_le_add_right heff_ge _)
    sent4Ids := hinv.sent4Ids.advance heff_ge
    agedLe := Nat.le_trans hinv.agedLe heff_ge
    ringFrozen := by show q.ring = q_icmp.count.val; rw [hpop.count_eq]; exact hinv.ringFrozen }⟩

end OrdinaryOperations

section FrozenCommitRecovery

variable {R MB : Usize}

/-- Full frozen-`IpInv` recovery over an actual 6-stage `Stack.configure` commit
under the exact minimal representability conditions (empty installed routes,
`SixFitBounds` on the new IPv6 table, a default router that is no broadcast address if
a Redirect stays in force, no legacy IPv4 owed frames, and no legacy IPv4 reassemblies — retaining live IPv6 owed ICMP and live IPv6 reassemblies). -/
theorem configured_commit_recovers_full_ipInv
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv} {q : Whole.State}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (live : IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 before.ip g₂ h₂ q)
    (hNoR4 : routing.routes4_len = 0#usize ∨ before.ip.host.route_limits.1 = 0#usize)
    (hNoR6 : routing.routes6_len = 0#usize ∨ before.ip.host.route_limits.2 = 0#usize)
    (hSixLim : min addrs6_len.val 8 ≤ before.ip.host.address_limits.2.val)
    (hSixArena : min addrs6_len.val 8 ≤ 4)
    (hSixMtu : min addrs6_len.val 8 ≠ 0 → 1280 ≤ before.ip.host.config.mtu.val)
    (hRouter : out.ip.host.redirect4_set = true → routing.gateway4 ≠ 0#u32 ∧
      bcastHop4 (liveAddrs4 out.ip) routing.gateway4 = false)
    (hNoOwed4 : ∀ f ∈ q.owed, f.nextHop.length ≠ 4)
    (hNoReasm4 : ∀ k r, (k, r) ∈ q.reasm → ¬ ∃ src dst proto id, k = .v4 src dst proto id) :
    let c' : Config :=
      { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
    ∃ (stages : NativeStackConfigureStages before addrs4 addrs4_len addrs6 addrs6_len routing out) (es₂ : List IpConfigEv),
      IpConfigRel hosts ctor out.ip (g₂ ++ es₂) h₂ ∧
      IpInv (StackEffect.Tx.ipMem R MB) c' (liveAddrs4 out.ip) (liveAddrs6 out.ip) g4 g6 out.ip
        (configuredState q out.ip (stages.rechecked q.owed)) ∧
      ReasmV6Inv (hostOf c' (liveAddrs4 out.ip) (liveAddrs6 out.ip) g4 g6) q.reasm := by
  intro c'
  obtain ⟨stages, es₂, post, live'⟩ := configured_commit_recovers_ip_control hcfg live
  have hr4Nil : liveRoutes4 out.ip = [] := by
    have hz : out.ip.host.routes4_len.val = 0 := by
      rw [post.routes4LenEq]
      rcases hNoR4 with h | h <;> simp [h]
    simp [liveRoutes4, hz]
  have hr6Nil : liveRoutes6 out.ip = [] := by
    have hz : out.ip.host.routes6_len.val = 0 := by
      rw [post.routes6LenEq]
      rcases hNoR6 with h | h <;> simp [h]
    simp [liveRoutes6, hz]
  have hSixFit : SixFitBounds out.ip := {
    limit := by rw [post.sixLenEq, post.aux.addressLimitsEq]; exact hSixLim
    arena := by rw [post.sixLenEq]; exact hSixArena
    mtu := fun hne => by
      rw [post.sixLenEq] at hne
      rw [post.aux.mtuEq]; exact hSixMtu hne }
  exact ⟨stages, es₂, live'.rel, live'.to_ipInv hr4Nil hr6Nil hSixFit hRouter
    (stages.rechecked_six post.bounds hNoOwed4) hNoReasm4, live'.entries⟩

end FrozenCommitRecovery

#print axioms configured_commit_recovers_ip_control
#print axioms configured_commit_recovers_ip_control_of_stable
#print axioms configured_commit_recovers_ip_control_of_staged
#print axioms IpConfiguredControlAt.next_hop4_lookup
#print axioms IpConfiguredControlAt.next_hop6_lookup
#print axioms IpConfiguredControlAt.pull_step
#print axioms IpConfiguredControlAt.take_failed_v6_step
#print axioms IpConfiguredControlAt.wake_step
#print axioms IpConfiguredInv.emit_owed_native
#print axioms configured_commit_recovers_full_ipInv

end StackGlue.Poll
