import StackProofs.Top.Glue.PollEntryIpNativeHeader
import StackProofs.Top.Glue.PollStaticRouteSendReplay

/-! Proof-only Redirect-eviction companion to provisional static-route IPv4
send replay:
1. For a cleared IPv4 Redirect (`some (rs, rd, rt, rg) → none`), defines the
   persistent route projection `redirectEvictedPaths` that drops only the
   cleared Redirect key while preserving PMTU (`paths`), `failed`, `positive`,
   every IPv6 lookup, and every distinct IPv4 lookup (including the distinct
   SEND key);
2. Establishes `ConfiguredPaths c none` on `redirectEvictedPaths` and proves
   `staticRoutePathView_restore_evict` and `staticRouteSendReplay_send4_evict`
   as companions to `staticRoutePathView_restore` and
   `staticRouteSendReplay_send4`, retaining the actual `sent4` history after
   discarding the provisional send cache;
3. Connects both the unchanged-Redirect and cleared-Redirect outcomes of
   `ipNativeEvolvedInv_wrap4_core` to the parametric `IpNativeEvolvedInv`
   rebuild after discarding the provisional send cache. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderRedirectEvict

/-- Path key of an active IPv4 Redirect entry. -/
def redirectPathKey (rs rd : U32) (rt : U8) : PathKey :=
  ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩

/-- Persistent routing state with only the cleared IPv4 Redirect key evicted.
Refines the key-eviction policy of `firstHop4_of_hop4For_evict` while leaving
PMTU (`paths`), `failed`, `positive`, and every other cached route entry intact. -/
def redirectEvictedPaths (st : HostPaths) (rs rd : U32) (rt : U8) : HostPaths :=
  { st with routes := st.routes.filter (fun entry => decide (entry.key ≠ redirectPathKey rs rd rt)) }

theorem redirectEvictedPaths_failed (st : HostPaths) (rs rd : U32) (rt : U8) :
    (redirectEvictedPaths st rs rd rt).failed = st.failed := rfl

theorem redirectEvictedPaths_positive (st : HostPaths) (rs rd : U32) (rt : U8) :
    (redirectEvictedPaths st rs rd rt).positive = st.positive := rfl

theorem redirectEvictedPaths_paths (st : HostPaths) (rs rd : U32) (rt : U8) :
    (redirectEvictedPaths st rs rd rt).paths = st.paths := rfl

theorem redirectEvictedPaths_sendLimit (cfg : HostConfig) (st : HostPaths)
    (rs rd : U32) (rt : U8) (k : PathKey) :
    (redirectEvictedPaths st rs rd rt).sendLimit cfg k = st.sendLimit cfg k := rfl

private theorem findKey_after_filter_of_kept {rows : List RouteEntry} {keep : RouteEntry → Bool}
    {k : PathKey} {entry : RouteEntry}
    (hFind : rows.find? (fun row => decide (row.key = k)) = some entry)
    (hKeep : keep entry = true) :
    (rows.filter keep).find? (fun row => decide (row.key = k)) = some entry := by
  induction rows with
  | nil => simp at hFind
  | cons row rest ih =>
    by_cases same : row.key = k
    · simp [same] at hFind
      subst row
      simp [hKeep, same]
    · simp [same] at hFind
      cases kept : keep row <;> simp [kept, same, ih hFind]

/-- Evicting the cleared Redirect key restores `ConfiguredPaths c none` from
`ConfiguredPaths c (some (rs, rd, rt, rg))` without altering PMTU, `failed`, or
`positive` fields. -/
theorem redirectEvictedPaths_pathsInv {c : Config} {st : HostPaths}
    {rs rd : U32} {rt : U8} {rg : U32}
    (valid : ConfiguredPaths c (some (rs, rd, rt, rg)) st) :
    ConfiguredPaths c none (redirectEvictedPaths st rs rd rt) := by
  refine ⟨valid.failed, valid.learned,
    fun entry member => valid.entries6 entry (List.mem_filter.mp member).1, ?_,
    fun _ _ _ _ impossible => by cases impossible⟩
  intro entry member hv4
  obtain ⟨origMember, kept⟩ := List.mem_filter.mp member
  have distinct : entry.key ≠ redirectPathKey rs rd rt := of_decide_eq_true kept
  rcases valid.entries4 entry origMember hv4 with ⟨rs', rd', rt', rg', hsome, hkey, _⟩ | hdefault
  · have hEq := Option.some.inj hsome
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
    exact False.elim (distinct hkey)
  · exact Or.inr hdefault

/-- Lookup at the cleared Redirect key returns `none` after eviction. -/
theorem redirectEvictedPaths_lookup_evicted (st : HostPaths) (rs rd : U32) (rt : U8) :
    (redirectEvictedPaths st rs rd rt).route (redirectPathKey rs rd rt) = none := by
  rw [HostPaths.route, List.find?_eq_none]
  intro entry member matched
  obtain ⟨_, kept⟩ := List.mem_filter.mp member
  exact (of_decide_eq_true kept) (of_decide_eq_true matched)

/-- Lookup at any key other than the cleared Redirect key is unchanged. -/
theorem redirectEvictedPaths_lookup_other {st : HostPaths} {rs rd : U32} {rt : U8} {k : PathKey}
    (other : k ≠ redirectPathKey rs rd rt) :
    (redirectEvictedPaths st rs rd rt).route k = st.route k := by
  cases found : st.route k with
  | none =>
    rw [HostPaths.route, List.find?_eq_none]
    have miss := List.find?_eq_none.mp found
    intro entry member
    exact miss entry (List.mem_filter.mp member).1
  | some entry =>
    have key : entry.key = k :=
      of_decide_eq_true (List.find?_some (p := fun row : RouteEntry => decide (row.key = k)) found)
    refine findKey_after_filter_of_kept found ?_
    simp [key, other]

/-- Every IPv6 route lookup is unaffected by evicting an IPv4 Redirect key. -/
theorem redirectEvictedPaths_lookup_v6 {st : HostPaths} {rs rd : U32} {rt : U8} {k : PathKey}
    (ipv6 : k.ipv6 = true) :
    (redirectEvictedPaths st rs rd rt).route k = st.route k :=
  redirectEvictedPaths_lookup_other (fun same => by
    have hfalse : k.ipv6 = false := congrArg PathKey.ipv6 same
    rw [ipv6] at hfalse
    cases hfalse)

/-- A distinct IPv4 `(src, dst, tos)` tuple yields a distinct `PathKey` from
`redirectPathKey rs rd rt`. -/
theorem redirectPathKey_ne_of_v4 {rs rd src dst : U32} {rt tos : U8}
    (distinct : ¬ (rs = src ∧ rd = dst ∧ rt = tos)) :
    (⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ : PathKey) ≠
      redirectPathKey rs rd rt := by
  intro same
  have hsrc : natBytes 4 src.val = natBytes 4 rs.val := congrArg PathKey.source same
  have hdst : natBytes 4 dst.val = natBytes 4 rd.val := congrArg PathKey.destination same
  have htos : tos.val = rt.val := congrArg PathKey.tos same
  exact distinct
    ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hsrc.symm),
     UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hdst.symm),
     UScalar.eq_of_val_eq htos.symm⟩

/-- Every IPv4 lookup at a distinct `(src, dst, tos)` tuple (in particular, the
distinct SEND key when `wrap4` clears the Redirect) is unchanged. -/
theorem redirectEvictedPaths_lookup_distinct_v4 {st : HostPaths}
    {rs rd src dst : U32} {rt tos : U8}
    (distinct : ¬ (rs = src ∧ rd = dst ∧ rt = tos)) :
    (redirectEvictedPaths st rs rd rt).route
        ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ =
      st.route ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ :=
  redirectEvictedPaths_lookup_other (redirectPathKey_ne_of_v4 distinct)

/-- Every IPv4 lookup at a distinct `(src, dst)` pair is unchanged for all TOS values. -/
theorem redirectEvictedPaths_lookup_distinct_pair {st : HostPaths}
    {rs rd src dst : U32} {rt : U8}
    (distinct : ¬ (rs = src ∧ rd = dst)) (tos : U8) :
    (redirectEvictedPaths st rs rd rt).route
        ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ =
      st.route ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ :=
  redirectEvictedPaths_lookup_distinct_v4 (fun ⟨hs, hd, _⟩ => distinct ⟨hs, hd⟩)

/-- A same-address IPv4 lookup with a different TOS value keeps its route lookup. -/
theorem redirectEvictedPaths_lookup_same_pair_diff_tos {st : HostPaths}
    {rs rd : U32} {rt tos : U8}
    (diffTos : tos ≠ rt) :
    (redirectEvictedPaths st rs rd rt).route
        ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, tos.val⟩ =
      st.route ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, tos.val⟩ :=
  redirectEvictedPaths_lookup_distinct_v4 (fun ⟨_, _, ht⟩ => diffTos ht.symm)

/-- Discarding the provisional send cache into `redirectEvictedPaths` preserves
`ConfiguredPaths c none` and all non-route path fields (`failed`, `positive`, `paths`).
Companion to `staticRoutePathView_restore` for the cleared-Redirect case. -/
theorem staticRoutePathView_restore_evict {c : Config} {cfg : HostConfig} {st after : HostPaths}
    {rs rd : U32} {rt : U8} {rg : U32} {k : PathKey} {hop : List UInt8}
    (valid : ConfiguredPaths c (some (rs, rd, rt, rg)) st)
    (sent : CacheAfterSend cfg (staticRoutePathView st (some (rs, rd, rt, rg)) k.ipv6) k hop after) :
    ConfiguredPaths c none { after with routes := (redirectEvictedPaths st rs rd rt).routes } ∧
      ({ after with routes := (redirectEvictedPaths st rs rd rt).routes } : HostPaths) =
        redirectEvictedPaths st rs rd rt := by
  have failed : after.failed = st.failed := sent.1
  have positive : after.positive = st.positive := sent.2.1
  have paths : after.paths = st.paths := sent.2.2.1
  have restored :
      ({ after with routes := (redirectEvictedPaths st rs rd rt).routes } : HostPaths) =
        redirectEvictedPaths st rs rd rt := by
    cases st
    cases after
    simp_all [redirectEvictedPaths]
  exact ⟨restored.symm ▸ redirectEvictedPaths_pathsInv valid, restored⟩

private theorem cacheAfterSend_cons_local (cfg : HostConfig) (st : HostPaths) (k : PathKey)
    (hop : List UInt8) :
    CacheAfterSend cfg st k hop { st with routes := ⟨k, hop⟩ :: st.routes } := by
  refine ⟨rfl, rfl, rfl, fun _ member => (List.mem_cons.mp member).symm, fun _ => ?_⟩
  simp [HostPaths.route]

/-- Provisional IPv4 send replay followed by discarding the provisional send
cache and evicting the cleared Redirect key from the persistent route list. -/
def StaticRouteSendReplayEvict (cfg : HostConfig) (q : Whole.State)
    (rs rd : U32) (rt : U8) (rg : U32) (ev : Whole.Ev) (after : Whole.State) : Prop :=
  ∃ transient, Whole.Step cfg ipChoices
    { q with paths := staticRoutePathView q.paths (some (rs, rd, rt, rg)) false } ev transient ∧
    after = { transient with
      paths := { transient.paths with routes := (redirectEvictedPaths q.paths rs rd rt).routes } }

/-- Companion to `staticRouteSendReplay_send4` when `wrap4` clears an active
IPv4 Redirect: replays the exact IPv4 wire list in the provisional view,
discards the provisional send cache into `redirectEvictedPaths`, establishes
`ConfiguredPaths c none`, and retains the actual `sent4` history along with `sent6`,
`owed`, `aged`, and all non-route path fields. -/
theorem staticRouteSendReplay_send4_evict {c : Config} {cfg : HostConfig} {q : Whole.State}
    {rs rd : U32} {rt : U8} {rg : U32} {now clock : Nat} {req : Send}
    {hop : List UInt8} {datagram : Ipv4Datagram} {wire : List Ipv4Datagram}
    {frames : List StackBoundary.Frame} {keep : Nat → Bool}
    (valid : ConfiguredPaths c (some (rs, rd, rt, rg)) q.paths)
    (mayForget : ∀ i, keep i = false → (q.pmtu4.entry i).isSome = true →
      Ipv4PmtuIncreaseAllowed now (q.pmtu4.tooBigAt i) none)
    (built : Ipv4Built cfg clock req datagram
      (floorHeld := (q.pmtu4.keep keep).floorHeld (addr4 req.destination)))
    (receiverFits : cfg.discover4 = true → datagram.header.totalLength.toNat ≤ req.receiverLimit.getD 576)
    (wireFacts : let mtu := Whole.sendLimit4 cfg q.paths q.pmtu4 req
      (datagram.header.totalLength.toNat ≤ mtu ∧ wire = [datagram]) ∨
      (cfg.discover4 = true ∧ datagram.header.df = true ∧ mtu < datagram.header.totalLength.toNat ∧
        datagram.header.totalLength.toNat ≤ cfg.mtu4 ∧ IncreaseAllowed cfg q.paths now (sendKey req) ∧
        wire = [datagram]) ∨
      (mtu < datagram.header.totalLength.toNat ∧ Ipv4Fragmentation mtu datagram wire))
    (first : FirstHop cfg (staticRoutePathView q.paths (some (rs, rd, rt, rg)) false) (sendKey req) hop)
    (hands : HandsLink4 cfg (.sent hop wire) frames)
    (unique : Ipv4IdentificationUniqueEach (q.sent4 ++ wire.head?.toList.map (now, cfg.mdl, ·))) :
    let after := { q with
      paths := redirectEvictedPaths q.paths rs rd rt
      sent4 := q.sent4 ++ wire.head?.toList.map (now, cfg.mdl, ·) }
    StaticRouteSendReplayEvict cfg q rs rd rt rg
        (.send4 now clock req (.sent hop wire) frames .sent) after ∧
      ConfiguredPaths c none after.paths ∧
      after.paths.paths = q.paths.paths ∧
      after.paths.failed = q.paths.failed ∧
      after.paths.positive = q.paths.positive ∧
      after.sent4 = q.sent4 ++ wire.head?.toList.map (now, cfg.mdl, ·) ∧
      after.sent6 = q.sent6 ∧
      after.owed = q.owed ∧
      after.aged = q.aged := by
  let view := staticRoutePathView q.paths (some (rs, rd, rt, rg)) false
  let key := sendKey req
  have family : key.ipv6 = false := built.1
  let transientPaths : HostPaths := { view with routes := ⟨key, hop⟩ :: view.routes }
  let transient : Whole.State := { q with
    paths := transientPaths
    sent4 := q.sent4 ++ wire.head?.toList.map (now, cfg.mdl, ·) }
  have cache := cacheAfterSend_cons_local cfg view key hop
  obtain ⟨evictedValid, restore⟩ :=
    staticRoutePathView_restore_evict (k := key) valid (by simpa [family] using cache)
  have replay : Whole.Step cfg ipChoices { q with paths := view }
      (.send4 now clock req (.sent hop wire) frames .sent) transient := by
    refine Whole.StepSend4Facts.step (paths := transientPaths)
      ⟨(by intro impossible; cases impossible), ?_, hands, rfl, ?_, ?_⟩
    · exact ⟨keep, mayForget, datagram, ⟨built, first, cache, receiverFits⟩, wireFacts⟩
    · cases wire <;> exact unique
    · cases wire <;> rfl
  refine ⟨⟨transient, replay, congrArg (fun paths => { transient with paths := paths }) restore.symm⟩,
    ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact restore ▸ evictedValid

/-- Persistent route state after discarding the provisional send cache of an
IPv4 `wrap4`: unchanged when the Redirect stays intact, or with only the
cleared Redirect key evicted when `some (rs, rd, rt, rg) → none`. -/
def persistentPathsAfterWrap4 (st : HostPaths)
    (redirBefore redirAfter : Option (U32 × U32 × U8 × U32)) : HostPaths :=
  match redirBefore, redirAfter with
  | some (rs, rd, rt, _), none => redirectEvictedPaths st rs rd rt
  | _, _ => st

theorem persistentPathsAfterWrap4_same (st : HostPaths)
    (redir : Option (U32 × U32 × U8 × U32)) :
    persistentPathsAfterWrap4 st redir redir = st := by
  cases redir <;> rfl

theorem persistentPathsAfterWrap4_cleared (st : HostPaths) (rs rd : U32) (rt : U8) (rg : U32) :
    persistentPathsAfterWrap4 st (some (rs, rd, rt, rg)) none =
      redirectEvictedPaths st rs rd rt := rfl

theorem persistentPathsAfterWrap4_paths (st : HostPaths)
    (redirBefore redirAfter : Option (U32 × U32 × U8 × U32)) :
    (persistentPathsAfterWrap4 st redirBefore redirAfter).paths = st.paths := by
  cases redirBefore <;> cases redirAfter <;> rfl

theorem persistentPathsAfterWrap4_failed (st : HostPaths)
    (redirBefore redirAfter : Option (U32 × U32 × U8 × U32)) :
    (persistentPathsAfterWrap4 st redirBefore redirAfter).failed = st.failed := by
  cases redirBefore <;> cases redirAfter <;> rfl

theorem persistentPathsAfterWrap4_positive (st : HostPaths)
    (redirBefore redirAfter : Option (U32 × U32 × U8 × U32)) :
    (persistentPathsAfterWrap4 st redirBefore redirAfter).positive = st.positive := by
  cases redirBefore <;> cases redirAfter <;> rfl

/-- Unified provisional IPv4 send replay across both the unchanged-Redirect and
cleared-Redirect outcomes: discards the provisional send cache into
`persistentPathsAfterWrap4`, establishes `ConfiguredPaths c redirAfter`, and retains
the actual `sent4` history, `sent6`, `owed`, `aged`, and non-route path fields. -/
theorem staticRouteSendReplay_send4_of_redirect_branch {c : Config} {cfg : HostConfig}
    {q : Whole.State} {redirBefore redirAfter : Option (U32 × U32 × U8 × U32)}
    {now clock : Nat} {req : Send} {hop : List UInt8} {datagram : Ipv4Datagram}
    {wire : List Ipv4Datagram} {frames : List StackBoundary.Frame} {keep : Nat → Bool}
    (valid : ConfiguredPaths c redirBefore q.paths)
    (branch : redirAfter = redirBefore ∨
      ∃ rs rd rt rg, redirBefore = some (rs, rd, rt, rg) ∧ redirAfter = none)
    (mayForget : ∀ i, keep i = false → (q.pmtu4.entry i).isSome = true →
      Ipv4PmtuIncreaseAllowed now (q.pmtu4.tooBigAt i) none)
    (built : Ipv4Built cfg clock req datagram
      (floorHeld := (q.pmtu4.keep keep).floorHeld (addr4 req.destination)))
    (receiverFits : cfg.discover4 = true → datagram.header.totalLength.toNat ≤ req.receiverLimit.getD 576)
    (wireFacts : let mtu := Whole.sendLimit4 cfg q.paths q.pmtu4 req
      (datagram.header.totalLength.toNat ≤ mtu ∧ wire = [datagram]) ∨
      (cfg.discover4 = true ∧ datagram.header.df = true ∧ mtu < datagram.header.totalLength.toNat ∧
        datagram.header.totalLength.toNat ≤ cfg.mtu4 ∧ IncreaseAllowed cfg q.paths now (sendKey req) ∧
        wire = [datagram]) ∨
      (mtu < datagram.header.totalLength.toNat ∧ Ipv4Fragmentation mtu datagram wire))
    (first : FirstHop cfg (staticRoutePathView q.paths redirBefore false) (sendKey req) hop)
    (hands : HandsLink4 cfg (.sent hop wire) frames)
    (unique : Ipv4IdentificationUniqueEach (q.sent4 ++ wire.head?.toList.map (now, cfg.mdl, ·))) :
    let ev := Whole.Ev.send4 now clock req (.sent hop wire) frames .sent
    let after := { q with
      paths := persistentPathsAfterWrap4 q.paths redirBefore redirAfter
      sent4 := q.sent4 ++ wire.head?.toList.map (now, cfg.mdl, ·) }
    ConfiguredPaths c redirAfter after.paths ∧
      after.paths.paths = q.paths.paths ∧
      after.paths.failed = q.paths.failed ∧
      after.paths.positive = q.paths.positive ∧
      after.sent4 = q.sent4 ++ wire.head?.toList.map (now, cfg.mdl, ·) ∧
      after.sent6 = q.sent6 ∧
      after.owed = q.owed ∧
      after.aged = q.aged ∧
      ((redirAfter = redirBefore ∧ after.paths = q.paths ∧
          StaticRouteSendReplay cfg q redirBefore false ev after) ∨
        (∃ rs rd rt rg, redirBefore = some (rs, rd, rt, rg) ∧ redirAfter = none ∧
          after.paths = redirectEvictedPaths q.paths rs rd rt ∧
          StaticRouteSendReplayEvict cfg q rs rd rt rg ev after)) := by
  dsimp only
  rcases branch with rfl | ⟨rs, rd, rt, rg, rfl, rfl⟩
  · have hsame := persistentPathsAfterWrap4_same q.paths redirAfter
    obtain ⟨hrep, hpaths⟩ := staticRouteSendReplay_send4 valid mayForget built receiverFits
      wireFacts first hands unique
    refine ⟨hsame.symm ▸ hpaths, persistentPathsAfterWrap4_paths _ _ _,
      persistentPathsAfterWrap4_failed _ _ _, persistentPathsAfterWrap4_positive _ _ _,
      rfl, rfl, rfl, rfl, Or.inl ⟨rfl, hsame, ?_⟩⟩
    simpa [hsame] using hrep
  · obtain ⟨hrep, hpaths, _, _, _, _, _, _, _⟩ :=
      staticRouteSendReplay_send4_evict valid mayForget built receiverFits
        wireFacts first hands unique
    refine ⟨hpaths, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inr ⟨rs, rd, rt, rg, rfl, rfl, rfl, hrep⟩⟩

variable {R MB : Usize}

/-- Direct parametric `IpNativeEvolvedInv` rebuild consuming the exact Redirect
disjunction and `hmkInv` callback returned by `ipNativeEvolvedInv_wrap4_core`
across both the unchanged-Redirect and cleared-Redirect branches. -/
theorem ipNativeEvolvedInv_wrap4_rebuild_of_redirect_branch
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {host_new : Host (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)}
    {mdl : Nat} {dg : Ipv4Datagram} {src32 dst32 : U32} {tos : U8}
    (hPaths : ConfiguredPaths c (redirOf s.host) q.paths)
    (hredir : redirOf host_new = redirOf s.host ∨
      ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
        redirOf host_new = none ∧ q.owed = [] ∧
        ¬ (rs = src32 ∧ rd = dst32 ∧ rt = tos))
    (hmkInv : ∀ paths_fin, ConfiguredPaths c (redirOf host_new) paths_fin →
      paths_fin.paths = q.paths.paths →
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new }
        { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, mdl, dg)] }) :
    let paths_fin := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new)
    ConfiguredPaths c (redirOf host_new) paths_fin ∧
      paths_fin.paths = q.paths.paths ∧
      paths_fin.failed = q.paths.failed ∧
      paths_fin.positive = q.paths.positive ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new }
        { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, mdl, dg)] } ∧
      ((redirOf host_new = redirOf s.host ∧ paths_fin = q.paths) ∨
        (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
          redirOf host_new = none ∧ q.owed = [] ∧
          ¬ (rs = src32 ∧ rd = dst32 ∧ rt = tos) ∧
          paths_fin = redirectEvictedPaths q.paths rs rd rt ∧
          paths_fin.route (redirectPathKey rs rd rt) = none ∧
          paths_fin.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, tos.val⟩ =
            q.paths.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, tos.val⟩)) := by
  dsimp only
  set paths_fin := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new)
  have hpmtu : paths_fin.paths = q.paths.paths := persistentPathsAfterWrap4_paths _ _ _
  have hfailed : paths_fin.failed = q.paths.failed := persistentPathsAfterWrap4_failed _ _ _
  have hpos : paths_fin.positive = q.paths.positive := persistentPathsAfterWrap4_positive _ _ _
  rcases hredir with hsame | ⟨rs, rd, rt, rg, hwas, hnow, howed, hne⟩
  · have hpf : paths_fin = q.paths := by
      simp only [paths_fin, hsame, persistentPathsAfterWrap4_same]
    have hinvP : ConfiguredPaths c (redirOf host_new) paths_fin := by
      rw [hsame, hpf]; exact hPaths
    exact ⟨hinvP, hpmtu, hfailed, hpos, hmkInv paths_fin hinvP hpmtu, Or.inl ⟨hsame, hpf⟩⟩
  · have hpf : paths_fin = redirectEvictedPaths q.paths rs rd rt := by
      simp only [paths_fin, hwas, hnow, persistentPathsAfterWrap4_cleared]
    have hinvP : ConfiguredPaths c (redirOf host_new) paths_fin := by
      rw [hnow, hpf]
      exact redirectEvictedPaths_pathsInv (hwas ▸ hPaths)
    exact ⟨hinvP, hpmtu, hfailed, hpos, hmkInv paths_fin hinvP hpmtu,
      Or.inr ⟨rs, rd, rt, rg, hwas, hnow, howed, hne, hpf,
        by rw [hpf]; exact redirectEvictedPaths_lookup_evicted q.paths rs rd rt,
        by rw [hpf]; exact redirectEvictedPaths_lookup_distinct_v4 hne⟩⟩

/-- End-to-end IPv4 `wrap4` provisional static-route replay and
`IpNativeEvolvedInv` rebuild across both the unchanged-Redirect and
cleared-Redirect branches: connects `ipNativeEvolvedInv_wrap4_core` with any
provisional `FirstHop` witness under `hostConfigWithStatic`, discards the
provisional send cache into `persistentPathsAfterWrap4`, retains the actual
`sent4` history, and rebuilds `IpNativeEvolvedInv`. -/
theorem ipNativeEvolvedInv_wrap4_static_replay_rebuild
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {most4 : U32}
    {sg4 : Option U32} {hop : List UInt8}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (httl_nz : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (hdst0 : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (hmost4_cap : Host.payload_max4 (ipMem R MB) s.host (core.num.U32.from_be_bytes da) = ok most4)
    (hle_pay : rq.payload.val ≤ most4.val)
    (ready : IpEffect.Ready4 (ipMem R MB) s.host rq
      (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (now : U64) (out : Slice U8) (hout_val : out.length = 20 + rq.payload.val)
    (hfirst : FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) (senderOf c e4 e6 r4 r6 s.host.now rq))
      (staticRoutePathView q.paths (redirOf s.host) false)
      ⟨false, natBytes 4 (core.num.U32.from_be_bytes sa).val,
        natBytes 4 (core.num.U32.from_be_bytes da).val, rq.tos.val⟩ hop) :
    let src32 := core.num.U32.from_be_bytes sa
    let dst32 := core.num.U32.from_be_bytes da
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) (senderOf c e4 e6 r4 r6 s.host.now rq)
    ∃ host_new out' dg q',
      let fr : StackBoundary.Frame := ⟨hop, wire out'.val, rq.tos.val⟩
      let ev : Whole.Ev := .send4 host_new.now.val 0
        (sendOf rq (wire (out.val.drop 20))) (.sent hop [dg]) [fr] .sent
      (ipLayer R MB).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      out'.length = out.length ∧
      out'.val.drop 20 = out.val.drop 20 ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      q'.sent4 = q.sent4 ++ [(host_new.now.val, cfg.mdl, dg)] ∧
      q'.sent6 = q.sent6 ∧
      q'.owed = q.owed ∧
      q'.aged = q.aged ∧
      q'.paths.paths = q.paths.paths ∧
      q'.paths.failed = q.paths.failed ∧
      q'.paths.positive = q.paths.positive ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new } q' ∧
      ((redirOf host_new = redirOf s.host ∧ q'.paths = q.paths ∧
          StaticRouteSendReplay cfg q (redirOf s.host) false ev q') ∨
        (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
          redirOf host_new = none ∧ q.owed = [] ∧
          ¬ (rs = src32 ∧ rd = dst32 ∧ rt = rq.tos) ∧
          q'.paths = redirectEvictedPaths q.paths rs rd rt ∧
          q'.paths.route (redirectPathKey rs rd rt) = none ∧
          q'.paths.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ =
            q.paths.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ ∧
          StaticRouteSendReplayEvict cfg q rs rd rt rg ev q')) := by
  dsimp only
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  set cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) (senderOf c e4 e6 r4 r6 s.host.now rq)
  obtain ⟨hmtu_lo, _⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  obtain ⟨entries, pmtuView, pmtuRead, pmtuFloor, pmtuTimes⟩ := hinv.pmtu4
  obtain ⟨most4', cap', most4Value⟩ :=
    IpLayerPmtu.payload_max4_native (ipMem R MB) s.host entries pmtuView dst32
  have hmost4_eq : most4' = most4 := by
    simpa using cap'.symm.trans hmost4_cap
  subst hmost4_eq
  set e4slot := IpLayerPmtu.pathSlot4 entries s.host.path_mtu_entries.1.val dst32 with he4slot
  have hslotFloor : e4slot.mtu ≠ 0#u16 → 68 ≤ e4slot.mtu.val :=
    IpLayerPmtu.pathSlot4_floor entries _ dst32 (fun row hmem hne => (pmtuFloor row hmem hne).1)
  have hmost4_link : most4'.val ≤ c.mtu.val - 20 := by
    rw [most4Value, hinv.pmax.payload4]
    split <;> omega
  have cacheLimit : q.pmtu4.limit c.mtu.val dst32.bv = most4'.val + 20 := by
    rw [← IpLayerPmtu.limit_estimates4, pmtuRead, aged, ← IpLayerPmtu.ipv4CacheAt_eq_N,
      IpLayerPmtu.ipv4CacheAt_limit, most4Value, hinv.pmax.payload4]
    by_cases holds : IpLayerPmtu.holds4 e4slot dst32 s.host.now s.host.config.path_mtu_expiry_ms.1
    · have h68 := hslotFloor holds.1
      simp only [← he4slot, holds, ↓reduceIte]
      omega
    · simp only [← he4slot, holds, ↓reduceIte]
      omega
  obtain ⟨host_new, out', dg, hwrap, hlen, hdrop, hnow_new, hnow_eff, _, hbuilt,
      henc, htot, htos, huniq', hredir_n, hmkInv⟩ :=
    ipNativeEvolvedInv_wrap4_core hinv pmtuView hsrc_eq hdst_eq httl_nz hsrc_ok hdst0 hdst_nlb
      (hle_pay.trans hmost4_link) ready now out hout_val
  let req := sendOf rq (wire (out.val.drop 20))
  let fr : StackBoundary.Frame := ⟨hop, wire out'.val, rq.tos.val⟩
  let keep4 := IpLayerPmtu.keep4At entries host_new.now.val s.host.config.path_mtu_expiry_ms.1
  let eff := if callNow now > s.host.now then callNow now else s.host.now
  have hlater : s.host.now.val ≤ host_new.now.val := by
    rw [hnow_new]
    exact Nat.le_max_right _ _
  have hheld : (q.pmtu4.keep keep4).floorHeld (addr4 req.destination) =
      IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
        dst32 eff s.host.config.path_mtu_expiry_ms.1 := by
    simp only [req, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf,
      IpLayerSend.ipWire_eq_wire]
    rw [← u32_from_be_bytes_wire da, addr4_natBytes]
    change (IpLayerPmtu.estimates4 (q.pmtu4.keep keep4)).floorHeld dst32.bv = _
    unfold keep4
    rw [IpLayerPmtu.estimates4_keep, pmtuRead,
      ← IpLayerPmtu.ipv4CacheAtN_age (aged.le.trans hlater),
      hnow_eff, ← IpLayerPmtu.ipv4CacheAt_eq_N, IpLayerPmtu.ipv4CacheAt_floorHeld]
    rfl
  have hkey_eq : sendKey req =
      ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
    simp [req, sendKey, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
      RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
  have hlimit : Whole.sendLimit4 cfg q.paths q.pmtu4 req = most4'.val + 20 := by
    have hsend : q.paths.sendLimit (hostOf c e4 e6 g4 g6) (sendKey req) = c.mtu.val := by
      rw [sendLimit_hostOf]
      simp [req, sendKey, RfcFormIpReading.ipSendOf, hdst_eq]
    have hdst : addr4 req.destination = dst32.bv := by
      simp only [req, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf,
        IpLayerSend.ipWire_eq_wire]
      rw [← u32_from_be_bytes_wire da, addr4_natBytes]
    change Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 req = _
    unfold Whole.sendLimit4
    have hdisc : (hostOf c e4 e6 g4 g6).discover4 = false := rfl
    rw [hdisc, ite_eq_right (by decide), hsend, hdst, cacheLimit]
  have hfit : dg.header.totalLength.toNat ≤ Whole.sendLimit4 cfg q.paths q.pmtu4 req := by
    rw [hlimit, htot, hlen, hout_val]
    omega
  have hhands : HandsLink4 cfg (.sent hop [dg]) [fr] := by
    refine ⟨rfl, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, forall_eq]
    refine ⟨rfl, henc, ?_, htos.symm⟩
    change (wire out'.val).length ≤ c.mtu.val
    rw [wire_length]
    change out'.length ≤ c.mtu.val
    rw [hlen, hout_val]
    omega
  have hbranch : redirOf host_new = redirOf s.host ∨
      ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧ redirOf host_new = none :=
    hredir_n.imp id (fun ⟨rs, rd, rt, rg, hwas, hnow, _, _⟩ => ⟨rs, rd, rt, rg, hwas, hnow⟩)
  obtain ⟨_, _, _, _, _, _, _, _, hrep_branch⟩ :=
    staticRouteSendReplay_send4_of_redirect_branch (cfg := cfg) (wire := [dg])
      hinv.paths hbranch
      (fun i drop occupied => IpLayerPmtu.keep4At_dropped pmtuRead pmtuTimes i drop occupied)
      (by rw [hheld]; exact hbuilt)
      (fun h => by simp [cfg, hostConfigTaking, hostConfigWithStatic, hostOf, RfcFormIpReading.ipHostOf] at h)
      (Or.inl ⟨hfit, rfl⟩)
      (hkey_eq.symm ▸ hfirst)
      hhands
      huniq'
  obtain ⟨_, hpmtu, hfailed, hpos, hInv', hreb_branch⟩ :=
    ipNativeEvolvedInv_wrap4_rebuild_of_redirect_branch hinv.paths hredir_n hmkInv
  let q' : Whole.State := { q with
    paths := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new)
    sent4 := q.sent4 ++ [(host_new.now.val, cfg.mdl, dg)] }
  refine ⟨host_new, out', dg, q', hwrap, hlen, hdrop, hnow_new, rfl, rfl, rfl, rfl,
    hpmtu, hfailed, hpos, hInv', ?_⟩
  rcases hreb_branch with ⟨hsame, hpf⟩ |
    ⟨rs, rd, rt, rg, hwas, hnow, howed, hne, hpf, hl_evict, hl_send⟩
  · rcases hrep_branch with ⟨_, _, hrep⟩ | ⟨_, _, _, _, hwas', hnow', _, _⟩
    · exact Or.inl ⟨hsame, hpf, hrep⟩
    · rw [hsame, hwas'] at hnow'
      cases hnow'
  · rcases hrep_branch with ⟨hsame, _, _⟩ | ⟨rs', rd', rt', rg', hwas', _, _, hrep⟩
    · rw [hsame, hwas] at hnow
      cases hnow
    · have hEq := Option.some.inj (hwas.symm.trans hwas')
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
      exact Or.inr ⟨rs, rd, rt, rg, hwas, hnow, howed, hne, hpf, hl_evict, hl_send, hrep⟩

end NativeHeaderRedirectEvict

#print axioms redirectPathKey
#print axioms redirectEvictedPaths
#print axioms redirectEvictedPaths_failed
#print axioms redirectEvictedPaths_positive
#print axioms redirectEvictedPaths_paths
#print axioms redirectEvictedPaths_sendLimit
#print axioms redirectEvictedPaths_pathsInv
#print axioms redirectEvictedPaths_lookup_evicted
#print axioms redirectEvictedPaths_lookup_other
#print axioms redirectEvictedPaths_lookup_v6
#print axioms redirectPathKey_ne_of_v4
#print axioms redirectEvictedPaths_lookup_distinct_v4
#print axioms redirectEvictedPaths_lookup_distinct_pair
#print axioms redirectEvictedPaths_lookup_same_pair_diff_tos
#print axioms staticRoutePathView_restore_evict
#print axioms StaticRouteSendReplayEvict
#print axioms staticRouteSendReplay_send4_evict
#print axioms persistentPathsAfterWrap4
#print axioms persistentPathsAfterWrap4_same
#print axioms persistentPathsAfterWrap4_cleared
#print axioms persistentPathsAfterWrap4_paths
#print axioms persistentPathsAfterWrap4_failed
#print axioms persistentPathsAfterWrap4_positive
#print axioms staticRouteSendReplay_send4_of_redirect_branch
#print axioms ipNativeEvolvedInv_wrap4_rebuild_of_redirect_branch
#print axioms ipNativeEvolvedInv_wrap4_static_replay_rebuild

end StackGlue.Poll
