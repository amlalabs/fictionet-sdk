import StackProofs.Top.Glue.PollEntryIpConfiguredOwedKept
import IpLayer.Lemmas.Reconfig.Inv

/-! Evolved post-commit IP state invariant (`IpConfiguredInv`), control relation
(`IpConfiguredControlAt`), post-commit invariant builder (`build_post_commit_inv`,
`ipConfiguredInv_of_post_commit`), and exact-condition bridge back to frozen
`IpInv` (`IpConfiguredInv.to_ipInv`, `IpConfiguredControlAt.to_ipInv`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedInvariant

variable {R MB : Usize}

/-- The three `SixFit` bounds not enforced by `Stack.configure` itself (which
clips `addrs6_len` to `IFACE_MAX_ADDR_COUNT = 8`, whereas `Host.v6` has 4 slots
and IPv6 activation requires `mtu ≥ 1280`). `SixFit.valid` holds unconditionally
from `Stack.configure`'s `Ip.addrs_valid` check. -/
structure SixFitBounds (ip : StackDriven.IpState R MB) : Prop where
  limit : ip.host.six.len.val ≤ ip.host.address_limits.2.val
  arena : ip.host.six.len.val ≤ 4
  mtu : ip.host.six.len.val ≠ 0 → 1280 ≤ ip.host.config.mtu.val

private theorem assigned_count_le (six : Configured6) (small : six.len.val ≤ 8) :
    (IpLayerSix.assignedFrom six 0).length ≤ six.len.val := by
  rw [IpLayerSix.assignedFrom, List.length_append]
  exact IpLayerSix.assignedFrom_length_le six small

/-- The table and the addresses held of `SixRel` are those of `ConfiguredSix` when there
is a place for every configured address. -/
theorem ConfiguredSix.of_sixRel {six : Configured6} {e6 : List Cidr6} {gateway6 : U128} {room : Nat}
    {v : Whole.Six} (h : SixRel six e6 gateway6 v) (small : six.len.val ≤ 8) (fits : six.len.val ≤ room) :
    ConfiguredSix six e6 gateway6 room v where
  configured := h.configured; held := h.held; gateway := h.gateway; router := h.router
  default := h.default
  held_assigned := by
    rw [List.take_of_length_le, h.held_assigned]
    rw [IpLayerReconfig.assigned_configuredOf six v h.configured, List.length_map]
    exact (assigned_count_le six small).trans fits

theorem ConfiguredSix.to_sixRel {six : Configured6} {e6 : List Cidr6} {gateway6 : U128} {room : Nat}
    {v : Whole.Six} (h : ConfiguredSix six e6 gateway6 room v) (small : six.len.val ≤ 8)
    (fits : six.len.val ≤ room) : SixRel six e6 gateway6 v where
  configured := h.configured; held := h.held; gateway := h.gateway; router := h.router
  default := h.default
  held_assigned := by
    rw [h.held_assigned, List.take_of_length_le]
    rw [IpLayerReconfig.assigned_configuredOf six v h.configured, List.length_map]
    exact (assigned_count_le six small).trans fits

/-- Smallest evolved state invariant for post-commit IP states. Keeps the
compatible fields of `IpInv` verbatim and relaxes only the field groups
incompatible with native `Stack.configure`:
1. `routes4Len`/`routes4Take` and `routes6Len`/`routes6Take` replace `routes4Empty`/`routes6Empty`;
2. `sixValid` holds unconditionally while `SixFitBounds` is factored out;
3. `owedWire` and `owedOk6` retain live IPv4 and IPv6 owed ICMP frames in `Owes`
   while certifying `OwedFrameOk` for all surviving IPv6 frames;
4. `reasm` retains live IPv4 and IPv6 reassembly storage and timeout alignment
   without requiring old IPv4 reassembly destinations to match replaced IPv4 addresses;
5. `paths` and `redirGateway` do not ask for a default router while a Redirect is in force:
   its path may go by a static route instead;
6. `six` says IP holds the addresses reported unique, as many as it has places for;
7. `owedOk6` asks for a first hop only while no static IPv6 route is installed. -/
structure IpConfiguredInv
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) : Prop where
  memLaws : MemLaws (StackEffect.Tx.ipMem R MB)
  cfgEq : s.host.config = c
  cfgOk : ConfigOk c e4 e6 g4 g6
  pmax : PayloadMax c e4 e6 g4 g6 s q
  addr4 : ∃ s4, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4 ∧
    s.host.v4_len.val ≤ s4.length ∧ s4.val.take s.host.v4_len.val = e4
  addr6 : ∃ s6, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 ∧
    s.host.v6_len.val ≤ s6.length ∧ s6.val.take s.host.v6_len.val = e6
  groups4Len : s.host.groups4_len.val ≤ 8
  groups4Take : s.host.groups4.val.take s.host.groups4_len.val = g4
  groups6Len : s.host.groups6_len.val ≤ 8
  groups6Take : s.host.groups6.val.take s.host.groups6_len.val = g6
  last4 : ∀ d nh, s.host.last4 = (d, some nh) →
    s.host.redirect4_set = false ∧
    ∀ src tos, src.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src)) = true →
      hop4For c e4 none src d tos = some nh
  last4Redir : s.host.redirect4_set = true → s.host.last4 = (0#u32, none)
  redirGateway : s.host.redirect4_set = true → bcastHop4 e4 s.host.redirect4_gw = false
  last6 : ∀ src dst nh, s.host.last6 = (src, dst, some nh) →
    e6.any (fun e => decide (e.address = src)) = true ∧ hop6Of c.gateway6 e6 dst = some nh
  reasm : ∃ reasmCfg : HostConfig,
    (∀ k, FictionetSpec.Ip.Host.timeout reasmCfg k =
      FictionetSpec.Ip.Host.timeout (hostOf c e4 e6 g4 g6) k) ∧
    ReasmInv (StackEffect.Tx.ipMem R MB) reasmCfg s.reasm q.reasm
  owed : Owes (StackEffect.Tx.ipMem R MB) s.host.icmp q.owed
  icmpCountHalf : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max
  icmpSizeMtu : c.mtu.val ≤ s.host.icmp.size.val
  icmpSizeMax : s.host.icmp.size.val ≤ 65535
  owedWire : ∀ f ∈ q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0
  owedOk6 : r6 = [] → ∀ f ∈ q.owed, f.nextHop.length ≠ 4 →
    OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f
  limit : LimitInv s.host.limit q.errors6
  limit4 : s.host.limit4.tokens.val ≤ 10
  limitLeNow : s.host.limit.last.val ≤ s.host.now.val
  nowBelowMax : s.host.now.val < U64.max
  paths : ConfiguredPaths c (redirOf s.host) q.paths
  ident4Valid : IpLayerId4.Valid s.host.ident4
  ident4Clock : IpLayerId4.TableAt s.host.ident4 s.host.now.val (hostOf c e4 e6 g4 g6).mdl
  ident4Deadline : s.host.ident4_wake.val ≤ s.host.now.val + (hostOf c e4 e6 g4 g6).mdl
  sent4Ids : Ipv4IdHistory (hostOf c e4 e6 g4 g6).mdl s.host.now.val
    (IpLayerId4.windows s.host.ident4) q.sent4
  heldNone : q.held = none
  anyIpOff : c.any_ip = false
  routes4Len : s.host.routes4_len.val ≤ 8
  routes4Take : liveRoutes4 s = r4
  routes6Len : s.host.routes6_len.val ≤ 8
  routes6Take : liveRoutes6 s = r6
  expiry6Min : 300000 ≤ c.path_mtu_expiry_ms.2.val
  expiry4Min : 600000 ≤ c.path_mtu_expiry_ms.1.val
  agedLe : q.aged ≤ s.host.now.val
  slotsFrozen : q.slots = s.reasm.count.val
  ringFrozen : q.ring = s.host.icmp.count.val
  dataRoom : FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ s.reasm.data_max.val + 20
  reassemblyData4 : q.reassembly_data4 = some s.reasm.data_max.val
  sound : ∀ k r, (k, r) ∈ q.reasm → IpLayerRuns.Sound r
  v4Live : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ q.reasm → r.abandoned = false
  pmtu : Pmtu6Related (StackEffect.Tx.ipMem R MB) s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths
  pmtu4 : Pmtu4Related (StackEffect.Tx.ipMem R MB) s.host q.aged q.pmtu4
  acquiring4 : q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true)
  sixLen : s.host.six.len.val ≤ 8
  six : ConfiguredSix s.host.six e6 c.gateway6 (min 4 s.host.address_limits.2.val) q.six
  sixValid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
    e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  holdNone : s.reasm.holding = s.reasm.count

/-- Every frozen `IpInv` embeds directly into `IpConfiguredInv` with empty static routes. -/
theorem IpConfiguredInv.of_ipInv
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 s q) :
    IpConfiguredInv c e4 e6 [] [] g4 g6 s q where
  memLaws := h.memLaws; cfgEq := h.cfgEq; cfgOk := h.cfgOk; pmax := h.pmax
  addr4 := h.addr4; addr6 := h.addr6
  groups4Len := h.groups4Len; groups4Take := h.groups4Take
  groups6Len := h.groups6Len; groups6Take := h.groups6Take
  last4 := h.last4; last4Redir := h.last4Redir; redirGateway := fun hs => (h.redirGateway hs).2; last6 := h.last6
  reasm := ⟨hostOf c e4 e6 g4 g6, fun _ => rfl, h.reasm⟩
  owed := h.owed; icmpCountHalf := h.icmpCountHalf
  icmpSizeMtu := h.icmpSizeMtu; icmpSizeMax := h.icmpSizeMax
  owedWire := fun f hf => ⟨(h.owedOk f hf).1, (h.owedOk f hf).2.1⟩
  owedOk6 := fun _ f hf _ => h.owedOk f hf
  limit := h.limit; limit4 := h.limit4; limitLeNow := h.limitLeNow; nowBelowMax := h.nowBelowMax
  paths := .of_pathsInv h.paths; ident4Valid := h.ident4Valid; ident4Clock := h.ident4Clock
  ident4Deadline := h.ident4Deadline; sent4Ids := h.sent4Ids; heldNone := h.heldNone
  anyIpOff := h.anyIpOff
  routes4Len := by rw [h.routes4Empty]; decide
  routes4Take := by simp [liveRoutes4, h.routes4Empty]
  routes6Len := by rw [h.routes6Empty]; decide
  routes6Take := by simp [liveRoutes6, h.routes6Empty]
  expiry6Min := h.expiry6Min; expiry4Min := h.expiry4Min; agedLe := h.agedLe
  slotsFrozen := h.slotsFrozen; ringFrozen := h.ringFrozen; dataRoom := h.dataRoom
  reassemblyData4 := h.reassemblyData4; sound := h.sound; v4Live := h.v4Live
  pmtu := h.pmtu; pmtu4 := h.pmtu4; acquiring4 := h.acquiring4
  sixLen := h.sixLen; sixValid := h.sixFit.valid; holdNone := h.holdNone
  six := .of_sixRel h.six h.sixLen (Nat.le_min.mpr
    ⟨by simpa [Array.to_slice, Slice.length] using h.sixFit.arena s.host.v6.to_slice rfl, h.sixFit.limit⟩)

/-- Extract `IpLiveBounds` from `IpConfiguredInv`. -/
theorem IpConfiguredInv.bounds
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q) : IpLiveBounds s := by
  have hv4 : s.host.v4_len.val ≤ 4 := by
    obtain ⟨s4, hs4, hle, _⟩ := h.addr4
    have : s4 = s.host.v4.to_slice := Result.ok_injective hs4.symm
    subst this; simpa [Array.to_slice, Slice.length] using hle
  have hv6 : s.host.v6_len.val ≤ 4 := by
    obtain ⟨s6, hs6, hle, _⟩ := h.addr6
    have : s6 = s.host.v6.to_slice := Result.ok_injective hs6.symm
    subst this; simpa [Array.to_slice, Slice.length] using hle
  have hMtuLo : 576 ≤ s.host.config.mtu.val := by
    rw [h.cfgEq]; have := h.cfgOk.mtu_ge; split at this <;> omega
  have hMtuHi : s.host.config.mtu.val ≤ 65535 := by rw [h.cfgEq]; exact h.cfgOk.mtu_le
  have hMtu6Lo : 576 ≤ IpLayerPmtu.hostMtu6 s.host := by
    rw [← h.pmax.mtu6_eq]; have := h.pmax.mtu6_floor; rw [h.cfgEq] at hMtuLo; omega
  have hMtu6Hi : IpLayerPmtu.hostMtu6 s.host ≤ 65535 := by
    rw [← h.pmax.mtu6_eq]; have := h.pmax.mtu6_le; rw [h.cfgEq] at hMtuHi; omega
  exact ⟨h.memLaws, hv4, hv6, h.routes4Len, h.routes6Len, h.sixLen,
    hMtuLo, hMtuHi, hMtu6Lo, hMtu6Hi, h.icmpCountHalf⟩

/-- Every `IpConfigRel` state keeps its native clock aligned with the latest RFC time. -/
theorem ipConfigRel_clock {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : IpConfigRel hosts ctor ip g₂ h₂) :
    ip.host.now.val = (Whole.whole hosts ipChoices).latest (ipConfigHostLog g₂) := by
  obtain ⟨_, _, body⟩ := rel
  cases body.mode with
  | stable _ _ _ _ _ atIp _ => exact atIp.clock
  | staged _ _ _ _ _ _ baseAt hSt _ _ => rw [hSt.2.2.2.2.1]; exact baseAt.clock

/-- Effective post-commit IP control relation: retains exact `IpConfigRel` /
`Kept (ipConfigRfc ...)` reading history together with the evolved post-commit
invariant `IpConfiguredInv`, `ReasmV6Inv`, and aligned clock/aging. -/
structure IpConfiguredControlAt (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (ip : StackDriven.IpState R MB) (g₂ : List IpConfigEv) (h₂ : List IpControlEv)
    (q : Whole.State) : Prop where
  rel : IpConfigRel hosts ctor ip g₂ h₂
  inv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 ip q
  entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm
  clock : ip.host.now.val = (Whole.whole hosts ipChoices).latest (ipConfigHostLog g₂)
  aged : q.aged = ip.host.now.val

/-- Embed any frozen `IpControlAt` directly into `IpConfiguredControlAt`. -/
theorem IpConfiguredControlAt.of_ipControlAt
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {ip : StackDriven.IpState R MB} {log : List Whole.Ev} {h₂ : List IpControlEv}
    {q : Whole.State} (atIp : IpControlAt hosts c e4 e6 g4 g6 ctor ip log h₂ q) :
    IpConfiguredControlAt hosts ctor c e4 e6 [] [] g4 g6 ip (log.map .normal) h₂ q where
  rel := IpConfigRel.of_ipControlAt atIp
  inv := IpConfiguredInv.of_ipInv atIp.inv
  entries := atIp.entries
  clock := by rw [ipConfigHostLog_map_normal]; exact atIp.clock
  aged := atIp.aged

/-- Embed any `.stable`-mode `IpConfigRelBody` into `IpConfiguredControlAt`. -/
theorem IpConfiguredControlAt.of_ipConfigRel_stable
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    {q : Whole.State} {liveOwed : List StackBoundary.Frame}
    {atIp : IpControlAt hosts c e4 e6 g4 g6 ctor ip (ipConfigHostLog g₂) h₂ q}
    {owedEq : liveOwed = q.owed}
    (body : IpConfigRelBody hosts ctor ip g₂ h₂ q liveOwed)
    (_hStable : body.mode = .stable c e4 e6 g4 g6 atIp owedEq) :
    IpConfiguredControlAt hosts ctor c e4 e6 [] [] g4 g6 ip g₂ h₂ q where
  rel := ⟨q, liveOwed, body⟩
  inv := IpConfiguredInv.of_ipInv atIp.inv
  entries := atIp.entries
  clock := atIp.clock
  aged := atIp.aged

end EvolvedInvariant

section BuildersAndFrozenBridge

variable {R MB : Usize}

/-- The link reported some address of the table unique. -/
def SomeUnique (six : Configured6) : Prop := ∃ place ∈ placesOf six, place.2.1 = true

theorem someUnique_iff {six : Configured6} : SomeUnique six ↔ IpLayerSix.assignedFrom six 0 ≠ [] := by
  constructor
  · rintro ⟨⟨cidr, unique, deprecated⟩, inside, rfl⟩ none_
    have member : cidr ∈ IpLayerSix.assignedFrom six 0 := by
      unfold IpLayerSix.assignedFrom IpLayerSix.holdFrom
      cases deprecated
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨inside, rfl⟩, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨inside, rfl⟩, rfl⟩)
    rw [none_] at member; cases member
  · intro some_
    obtain ⟨cidr, member⟩ := List.exists_mem_of_ne_nil _ some_
    unfold IpLayerSix.assignedFrom IpLayerSix.holdFrom at member
    rcases List.mem_append.mp member with h | h <;>
    · obtain ⟨place, kept, _⟩ := List.mem_map.mp h
      obtain ⟨inside, unique⟩ := List.mem_filter.mp kept
      exact ⟨place, inside, (Bool.and_eq_true _ _ ▸ unique).1⟩

/-- An address IP holds after a configuration was reported unique before it. -/
theorem IpConfiguredPostCommit.unique_before {before out : Stack R MB} {addrs6 : Array Cidr6 8#usize}
    {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing} {floor : Nat}
    (post : IpConfiguredPostCommit before addrs6 addrs6_len routing out floor)
    (held : liveAddrs6 out.ip ≠ []) : SomeUnique before.ip.host.six := by
  have unique : SomeUnique out.ip.host.six := someUnique_iff.mpr fun none_ => held (by
    rw [post.addrs6Eq, installedSix, none_]; simp)
  obtain ⟨place, inside, reported⟩ := unique
  have flag := (List.of_mem_zip (List.of_mem_zip inside).2).1
  rw [post.sixAssigned, reported] at flag
  obtain ⟨cidr, _, was⟩ := List.mem_map.mp flag
  unfold reportedSix at was
  cases found : (placesOf before.ip.host.six).find? fun place => decide (place.1.address = cidr.address) with
  | none => rw [found] at was; cases was
  | some old => rw [found] at was; exact ⟨old, List.mem_of_find?_eq_some found, was⟩

/-- `IpConfiguredInv` after a configuration, from `IpConfiguredInv` of any state before it:
the fields `IpConfigAuxPreserved` keeps come from before, the others from the premises. -/
theorem build_post_commit_inv
    {baseIp outIp : StackDriven.IpState R MB}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {owed : List StackBoundary.Frame}
    (hPrev : IpConfiguredInv c e4 e6 r4 r6 g4 g6 baseIp q)
    (hAux : IpConfigAuxPreserved baseIp outIp)
    (hBounds : IpLiveBounds outIp)
    (hGw4 : outIp.host.config.gateway4 = liveGateway4 outIp)
    (hGw6 : liveGateway6 outIp = IpLayerSix.gatewayOf outIp.host.six)
    (hV4Ok : ∀ e ∈ liveAddrs4 outIp, Addr4Ok (liveAddrs4 outIp) e)
    (hAddrs6 : liveAddrs6 outIp = installedSix outIp.host.six (min 4 outIp.host.address_limits.2.val))
    (hMtu6 : liveAddrs6 outIp ≠ [] → 1280 ≤ c.mtu.val)
    (hSixValid : ∀ e ∈ outIp.host.six.addresses.val.take outIp.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hRedGw : outIp.host.redirect4_set = true →
      bcastHop4 (liveAddrs4 outIp) outIp.host.redirect4_gw = false)
    (hLast4 : outIp.host.last4 = (0#u32, none))
    (hLast6 : outIp.host.last6 = (0#u128, 0#u128, none))
    (hPmtu4 : outIp.host.has_pmtu4 = baseIp.host.has_pmtu4 ∧ outIp.host.pmtu4 = baseIp.host.pmtu4)
    (hPay4 : outIp.host.payload_max.1.val = baseIp.host.config.mtu.val - 20)
    (hPay6 : outIp.host.payload_max.2.val = min (IpLayerPmtu.hostMtu6 baseIp.host - 40) 65535)
    (hOwedOut : Owes (StackEffect.Tx.ipMem R MB) outIp.host.icmp owed)
    (hOwedWire : ∀ f ∈ owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0)
    (hOwedOk6 : liveRoutes6 outIp = [] → ∀ f ∈ owed, f.nextHop.length ≠ 4 →
      OwedFrameOk { c with gateway4 := liveGateway4 outIp, gateway6 := IpLayerSix.gatewayOf outIp.host.six }
        (liveAddrs4 outIp) (liveAddrs6 outIp) g4 g6 (redirOf outIp.host) f) :
    let c' : Config :=
      { c with gateway4 := liveGateway4 outIp, gateway6 := IpLayerSix.gatewayOf outIp.host.six }
    IpConfiguredInv c' (liveAddrs4 outIp) (liveAddrs6 outIp) (liveRoutes4 outIp) (liveRoutes6 outIp)
      g4 g6 outIp (configuredState q outIp owed) := by
  intro c'
  have hCfgEq : outIp.host.config = c' := by
    rw [hAux.configEq_of_gateways, hPrev.cfgEq, hGw4]
    change { c with gateway4 := liveGateway4 outIp, gateway6 := liveGateway6 outIp } = c'
    rw [hGw6]
  have hMtu : c'.mtu = c.mtu := rfl
  have hTimeout : c'.reassembly_timeout_ms = c.reassembly_timeout_ms := rfl
  have hPmtuExp : c'.path_mtu_expiry_ms = c.path_mtu_expiry_ms := rfl
  have hMtu6Eq : IpLayerPmtu.hostMtu6 outIp.host = IpLayerPmtu.hostMtu6 baseIp.host :=
    hAux.hostMtu6Eq
  have hCfg6Eq : ((configuredState q outIp owed).cfg6
        (hostOf c' (liveAddrs4 outIp) (liveAddrs6 outIp) g4 g6)).mtu6 =
      (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 := by
    dsimp only [configuredState, Whole.State.cfg6, HostConfig.withLinkMtu6]
    cases q.linkMtu6 <;> simp [hostOf, RfcFormIpReading.ipHostOf, c']
  have hReasmEq : outIp.reasm = baseIp.reasm := hAux.stable.1
  have hNowEq : outIp.host.now = baseIp.host.now := hAux.stable.2.2.2.2.1
  have hAcqEq : outIp.host.acquiring4 = baseIp.host.acquiring4 := hAux.stable.2.2.2.2.2
  have hMtuLo : 576 ≤ c'.mtu.val := by
    rw [hMtu]; have := hPrev.cfgOk.mtu_ge; split at this <;> omega
  have hInstalled : ∀ e ∈ IpLayerSix.assignedFrom outIp.host.six 0, addsSix e = true := fun e he => by
    obtain ⟨short, unicast, specified, remote⟩ := hSixValid e (IpLayerReconfig.mem_assignedFrom he)
    simp only [addsSix, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨⟨⟨short, unicast⟩, specified⟩, remote⟩
  have hHeld : liveAddrs6 outIp =
      (IpLayerSix.assignedFrom outIp.host.six 0).take (min 4 outIp.host.address_limits.2.val) := by
    rw [hAddrs6, installedSix, List.filter_eq_self.mpr hInstalled]
  refine {
    memLaws := hPrev.memLaws, cfgEq := hCfgEq
    cfgOk := {
      mtu_ge := by
        split
        · exact hMtuLo
        · exact hMtu6 ‹_›
      mtu_le := hPrev.cfgOk.mtu_le
      hop_limit_pos := hPrev.cfgOk.hop_limit_pos
      reassembly_timeout_pos := hPrev.cfgOk.reassembly_timeout_pos
      addrs4_ok := hV4Ok
      addrs6_ok := fun e he => by
        rw [hHeld] at he
        exact hSixValid e (IpLayerReconfig.mem_assignedFrom (List.mem_of_mem_take he))
      groups4_ok := hPrev.cfgOk.groups4_ok, groups6_ok := hPrev.cfgOk.groups6_ok }
    pmax := {
      payload4 := by rw [hPay4, hPrev.cfgEq]
      payload6 := by rw [hPay6, hCfg6Eq, hPrev.pmax.mtu6_eq]
      mtu6_eq := by rw [hCfg6Eq, hMtu6Eq]; exact hPrev.pmax.mtu6_eq
      mtu6_floor := by rw [hCfg6Eq]; exact hPrev.pmax.mtu6_floor
      mtu6_le := by rw [hCfg6Eq]; exact hPrev.pmax.mtu6_le }
    addr4 := ⟨outIp.host.v4.to_slice, rfl, by simpa [Array.to_slice, Slice.length] using hBounds.v4Len,
      by simp only [Array.val_to_slice, liveAddrs4]⟩
    addr6 := ⟨outIp.host.v6.to_slice, rfl, by simpa [Array.to_slice, Slice.length] using hBounds.v6Len,
      by simp only [Array.val_to_slice, liveAddrs6]⟩
    groups4Len := by rw [hAux.groups4LenEq]; exact hPrev.groups4Len
    groups4Take := by rw [hAux.groups4Eq, hAux.groups4LenEq]; exact hPrev.groups4Take
    groups6Len := by rw [hAux.groups6LenEq]; exact hPrev.groups6Len
    groups6Take := by rw [hAux.groups6Eq, hAux.groups6LenEq]; exact hPrev.groups6Take
    last4 := fun _ _ h => by simp [hLast4] at h
    last4Redir := fun _ => hLast4
    redirGateway := hRedGw
    last6 := fun _ _ _ h => by simp [hLast6] at h
    reasm := by
      obtain ⟨rCfg, hTo, hR⟩ := hPrev.reasm
      exact ⟨rCfg, fun k => by rw [hTo k]; cases k <;> rfl, by rw [hReasmEq]; exact hR⟩
    owed := hOwedOut, icmpCountHalf := hBounds.icmpCountHalf
    icmpSizeMtu := by rw [hAux.icmpSizeEq]; exact hPrev.icmpSizeMtu
    icmpSizeMax := by rw [hAux.icmpSizeEq]; exact hPrev.icmpSizeMax
    owedWire := hOwedWire
    owedOk6 := hOwedOk6
    limit := by rw [hAux.limitEq]; exact hPrev.limit
    limit4 := by rw [hAux.limit4Eq]; exact hPrev.limit4
    limitLeNow := by rw [hAux.limitEq, hNowEq]; exact hPrev.limitLeNow
    nowBelowMax := by rw [hNowEq]; exact hPrev.nowBelowMax
    paths := hPrev.paths.configured rfl
    ident4Valid := by rw [hAux.ident4Eq]; exact hPrev.ident4Valid
    ident4Clock := by
      rw [hAux.ident4Eq, hNowEq]
      simpa [hostOf, RfcFormIpReading.ipHostOf, hTimeout] using hPrev.ident4Clock
    ident4Deadline := by
      rw [hAux.ident4WakeEq, hNowEq]
      simpa [hostOf, RfcFormIpReading.ipHostOf, hTimeout] using hPrev.ident4Deadline
    sent4Ids := by
      rw [hAux.ident4Eq, hNowEq]
      simpa [configuredState, hostOf, RfcFormIpReading.ipHostOf, hTimeout] using hPrev.sent4Ids
    heldNone := hPrev.heldNone, anyIpOff := hPrev.anyIpOff
    routes4Len := hBounds.routes4Len, routes4Take := rfl
    routes6Len := hBounds.routes6Len, routes6Take := rfl
    expiry6Min := hPrev.expiry6Min, expiry4Min := hPrev.expiry4Min
    agedLe := by rw [hNowEq]; exact hPrev.agedLe
    slotsFrozen := by rw [hReasmEq]; exact hPrev.slotsFrozen
    ringFrozen := by rw [hAux.icmpCountEq]; exact hPrev.ringFrozen
    dataRoom := by
      rw [hReasmEq]
      simpa [FictionetSpec.Ip.Host.limit4, hostOf, RfcFormIpReading.ipHostOf, hMtu] using hPrev.dataRoom
    reassemblyData4 := by rw [hReasmEq]; exact hPrev.reassemblyData4
    sound := hPrev.sound, v4Live := hPrev.v4Live
    pmtu := by
      obtain ⟨e6s, v6, hcnt, hpth, hok⟩ := hPrev.pmtu
      exact ⟨e6s, ⟨by rw [hAux.pmtu6Eq]; exact v6.read,
          by rw [hAux.pathMtuEntriesEq]; exact v6.fits,
          by rw [hAux.hasPmtu6Eq, hAux.pathMtuEntriesEq]; exact v6.empty⟩,
        by rw [hAux.pathMtuEntriesEq]; exact hcnt,
        by rw [hCfgEq, hPmtuExp, ← hPrev.cfgEq]; exact hpth, hok⟩
    pmtu4 := by
      obtain ⟨e4s, v4, hest, hrow, htimes⟩ := hPrev.pmtu4
      refine ⟨e4s, ?_, ?_, ?_, ?_⟩
      · unfold IpLayerPmtu.Pmtu4View
        rw [hPmtu4.1, hPmtu4.2, hAux.pathMtuEntriesEq]; exact v4
      · rw [hCfgEq, hAux.pathMtuEntriesEq]; rw [hPrev.cfgEq] at hest; exact hest
      · rw [hCfgEq]; rw [hPrev.cfgEq] at hrow; exact hrow
      · rw [hCfgEq, hAux.pathMtuEntriesEq]; rw [hPrev.cfgEq] at htimes; exact htimes
    acquiring4 := by rw [hAcqEq]; exact hPrev.acquiring4
    sixLen := hBounds.sixLen
    six := {
      configured := rfl, held := rfl
      held_assigned := by
        rw [IpLayerReconfig.assigned_configuredOf outIp.host.six _ rfl, ← List.map_take, ← hHeld]; rfl
      gateway := rfl, router := rfl
      default := IpLayerReconfig.gatewayOf_eq outIp.host.six }
    sixValid := hSixValid
    holdNone := by rw [hReasmEq]; exact hPrev.holdNone }

/-- `IpConfiguredInv` after a successful native configuration, from `IpConfiguredInv`
before it, with the messages the two rechecks of this run keep. -/
theorem ipConfiguredInv_of_post_commit
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State}
    (hPrev : IpConfiguredInv c e4 e6 r4 r6 g4 g6 before.ip q)
    (stages : NativeStackConfigureStages before addrs4 addrs4_len addrs6 addrs6_len routing out)
    (post : IpConfiguredPostCommit before addrs6 addrs6_len routing out)
    (hOwedOut : Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp (stages.rechecked q.owed)) :
    let c' : Config :=
      { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
    IpConfiguredInv c' (liveAddrs4 out.ip) (liveAddrs6 out.ip) (liveRoutes4 out.ip) (liveRoutes6 out.ip)
      g4 g6 out.ip (configuredState q out.ip (stages.rechecked q.owed)) := by
  have hMtu6 : liveAddrs6 out.ip ≠ [] → 1280 ≤ c.mtu.val := fun held => by
    have room : min 4 before.ip.host.address_limits.2.val ≠ 0 := fun zero => held (by
      rw [post.addrs6Eq, post.aux.addressLimitsEq, zero]; rfl)
    have had : e6 ≠ [] := fun none_ => by
      have six := hPrev.six.held_assigned
      rw [hPrev.six.held, none_, IpLayerReconfig.assigned_configuredOf _ _ hPrev.six.configured] at six
      have empty := List.take_eq_nil_iff.mp six.symm
      exact someUnique_iff.mp (post.unique_before held)
        (List.map_eq_nil_iff.mp (empty.resolve_left room))
    have := hPrev.cfgOk.mtu_ge
    rwa [ite_eq_right had] at this
  have hWire : ∀ f ∈ stages.rechecked q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 := fun f hf => by
    obtain ⟨old, inside, bytes, tos⟩ := stages.rechecked_octets hf
    rw [bytes, tos]; exact hPrev.owedWire old inside
  have hBuilt := build_post_commit_inv hPrev post.aux post.bounds rfl post.gateway6Eq
    post.v4Ok post.addrs6Eq hMtu6 post.sixValid post.redirectGateway post.last4Cleared
    post.last6Cleared.1 post.pmtu4Kept post.payloadMax4 post.payloadMax6 hOwedOut hWire
    (fun noRoutes => stages.rechecked_owed_ok post.bounds noRoutes post.gateway6Eq hPrev.owedWire)
  simpa only [post.gateway4Eq] using hBuilt

private theorem slotMatches_v6_transfer {cfg₁ cfg₂ : HostConfig}
    {dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    {k : FictionetSpec.Ip.Host.Key} {qr : FictionetSpec.Ip.Host.Reassembly}
    (hTo : FictionetSpec.Ip.Host.timeout cfg₁ k = FictionetSpec.Ip.Host.timeout cfg₂ k)
    (hNotV4 : ¬ ∃ src dst proto id, k = .v4 src dst proto id)
    (h : SlotMatches cfg₁ dataMax bs i sl k qr) :
    SlotMatches cfg₂ dataMax bs i sl k qr := by
  have hVer6 : sl.key.version = .V6 := by
    cases hv : sl.key.version with
    | V6 => rfl
    | V4 => exfalso; exact hNotV4 ⟨_, _, _, _, by rw [h.keyEq, keyOf, hv]⟩
  refine {
    keyEq := h.keyEq, keyCanon := h.keyCanon, phaseMatch := h.phaseMatch
    deadlineEq := by rw [← hTo]; exact h.deadlineEq
    firstEq := h.firstEq
    timeoutEq := by rw [← hTo]; exact h.timeoutEq
    lastWitness := h.lastWitness
    gathering := fun hG => by
      have hg := h.gathering hG
      refine {
        total_last := hg.total_last, reach_eq := hg.reach_eq, fragments_ok := hg.fragments_ok
        blocks_marked := hg.blocks_marked, data_held := hg.data_held
        ecn_eq := hg.ecn_eq, ecn_no_mix := hg.ecn_no_mix
        head_zero_iff := hg.head_zero_iff, zero_source_route := hg.zero_source_route
        zero_kept := fun z hz => by have hk := hg.zero_kept z hz; simpa only [hVer6] using hk } }

private theorem reasmInv_v6_transfer {cfg₁ cfg₂ : HostConfig}
    {r : reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (hTo : ∀ k, FictionetSpec.Ip.Host.timeout cfg₁ k = FictionetSpec.Ip.Host.timeout cfg₂ k)
    (hNoV4 : ∀ k r', (k, r') ∈ qr → ¬ ∃ src dst proto id, k = .v4 src dst proto id)
    (h : ReasmInv (StackEffect.Tx.ipMem R MB) cfg₁ r qr) :
    ReasmInv (StackEffect.Tx.ipMem R MB) cfg₂ r qr := by
  refine { wf := h.wf, pairwise := h.pairwise, matchSlices := fun ss bs h1 h2 => ?_ }
  obtain ⟨he, hact, hmem⟩ := h.matchSlices ss bs h1 h2
  refine ⟨he, fun i hi hl ha => ?_, fun k r' hk => ?_⟩
  · obtain ⟨r', hm, hsm⟩ := hact i hi hl ha
    exact ⟨r', hm, slotMatches_v6_transfer (hTo _) (hNoV4 _ _ hm) hsm⟩
  · obtain ⟨i, hi⟩ := hmem k r' hk
    exact ⟨i, { hi with slot_matches := slotMatches_v6_transfer (hTo _) (hNoV4 _ _ hk) hi.slot_matches }⟩

/-- Exact minimal representability bridge from `IpConfiguredInv` to frozen `IpInv`:
requires empty installed routes (`r4 = [] ∧ r6 = []`), `SixFitBounds`, a default
router that is no broadcast address while a Redirect is in force, no legacy
IPv4 owed frames, and no legacy IPv4 reassemblies — while retaining live IPv6
MLDv2 owed frames and live IPv6 reassemblies. -/
theorem IpConfiguredInv.to_ipInv
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (hR4Empty : r4 = []) (hR6Empty : r6 = [])
    (hSixFit : SixFitBounds s)
    (hRouter : s.host.redirect4_set = true → c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false)
    (hNoOwed4 : ∀ f ∈ q.owed, f.nextHop.length ≠ 4)
    (hNoReasm4 : ∀ k r, (k, r) ∈ q.reasm → ¬ ∃ src dst proto id, k = .v4 src dst proto id) :
    IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 s q := by
  have hr4Zero : s.host.routes4_len = 0#usize := by
    have hl : (liveRoutes4 s).length = 0 := by rw [h.routes4Take, hR4Empty]; rfl
    have hle : s.host.routes4_len.val ≤ s.host.routes4.val.length := by
      have h8 : (8#usize : Usize).val = 8 := rfl
      have := h.routes4Len; have := s.host.routes4.property; omega
    simp only [liveRoutes4, List.length_take, Nat.min_eq_left hle] at hl
    exact UScalar.eq_of_val_eq hl
  have hr6Zero : s.host.routes6_len = 0#usize := by
    have hl : (liveRoutes6 s).length = 0 := by rw [h.routes6Take, hR6Empty]; rfl
    have hle : s.host.routes6_len.val ≤ s.host.routes6.val.length := by
      have h8 : (8#usize : Usize).val = 8 := rfl
      have := h.routes6Len; have := s.host.routes6.property; omega
    simp only [liveRoutes6, List.length_take, Nat.min_eq_left hle] at hl
    exact UScalar.eq_of_val_eq hl
  obtain ⟨rCfg, hTo, hReasm⟩ := h.reasm
  exact {
    memLaws := h.memLaws, cfgEq := h.cfgEq, cfgOk := h.cfgOk, pmax := h.pmax
    addr4 := h.addr4, addr6 := h.addr6
    groups4Len := h.groups4Len, groups4Take := h.groups4Take
    groups6Len := h.groups6Len, groups6Take := h.groups6Take
    last4 := h.last4, last4Redir := h.last4Redir, redirGateway := fun hs => ⟨(hRouter hs).2, h.redirGateway hs⟩, last6 := h.last6
    reasm := reasmInv_v6_transfer hTo hNoReasm4 hReasm
    reasmV4Ok := fun k r hm hv4 => absurd hv4 (hNoReasm4 k r hm)
    owed := h.owed, icmpCountHalf := h.icmpCountHalf
    icmpSizeMtu := h.icmpSizeMtu, icmpSizeMax := h.icmpSizeMax
    owedOk := fun f hf => h.owedOk6 hR6Empty f hf (hNoOwed4 f hf)
    limit := h.limit, limit4 := h.limit4, limitLeNow := h.limitLeNow, nowBelowMax := h.nowBelowMax
    paths := ⟨h.paths.failed, h.paths.learned, fun e he => ⟨h.paths.entries6 e he, h.paths.entries4 e he⟩,
      fun rs rd rt rg hr => ⟨(hRouter (by
        cases hs : s.host.redirect4_set
        · simp [redirOf, hs] at hr
        · rfl)).1, h.paths.inForce rs rd rt rg hr⟩⟩
    ident4Valid := h.ident4Valid, ident4Clock := h.ident4Clock
    ident4Deadline := h.ident4Deadline, sent4Ids := h.sent4Ids, heldNone := h.heldNone
    anyIpOff := h.anyIpOff, routes4Empty := hr4Zero, routes6Empty := hr6Zero
    expiry6Min := h.expiry6Min, expiry4Min := h.expiry4Min, agedLe := h.agedLe
    slotsFrozen := h.slotsFrozen, ringFrozen := h.ringFrozen, dataRoom := h.dataRoom
    reassemblyData4 := h.reassemblyData4, sound := h.sound, v4Live := h.v4Live
    pmtu := h.pmtu, pmtu4 := h.pmtu4, acquiring4 := h.acquiring4
    sixLen := h.sixLen, six := h.six.to_sixRel h.sixLen (Nat.le_min.mpr ⟨hSixFit.arena, hSixFit.limit⟩)
    sixFit := {
      valid := h.sixValid, limit := hSixFit.limit
      arena := fun s6 hs6 => by
        have : s6 = s.host.v6.to_slice := Result.ok_injective hs6.symm
        subst this; simpa [Array.to_slice, Slice.length] using hSixFit.arena
      mtu := hSixFit.mtu }
    holdNone := h.holdNone }

/-- Direct bridge from `IpConfiguredControlAt` to frozen `IpInv`. -/
theorem IpConfiguredControlAt.to_ipInv
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv} {q : Whole.State}
    (live : IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 ip g₂ h₂ q)
    (hR4Empty : r4 = []) (hR6Empty : r6 = []) (hSixFit : SixFitBounds ip)
    (hRouter : ip.host.redirect4_set = true → c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false)
    (hNoOwed4 : ∀ f ∈ q.owed, f.nextHop.length ≠ 4)
    (hNoReasm4 : ∀ k r, (k, r) ∈ q.reasm → ¬ ∃ src dst proto id, k = .v4 src dst proto id) :
    IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 ip q :=
  live.inv.to_ipInv hR4Empty hR6Empty hSixFit hRouter hNoOwed4 hNoReasm4

end BuildersAndFrozenBridge

#print axioms IpConfiguredInv.of_ipInv
#print axioms IpConfiguredInv.bounds
#print axioms ipConfigRel_clock
#print axioms IpConfiguredControlAt.of_ipControlAt
#print axioms IpConfiguredControlAt.of_ipConfigRel_stable
#print axioms build_post_commit_inv
#print axioms IpConfiguredPostCommit.unique_before
#print axioms ipConfiguredInv_of_post_commit
#print axioms IpConfiguredInv.to_ipInv
#print axioms IpConfiguredControlAt.to_ipInv

end StackGlue.Poll
