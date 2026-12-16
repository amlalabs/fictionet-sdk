import StackProofs.Top.Glue.PollEntryIpConfiguredPathsHop

/-! The IPv4 first hop of a host that may hold a Redirect with no default router: the
equivalences with the native lookup `hop4For`, over `ConfiguredPaths`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {c : Config} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}

/-- With a default router, or with no Redirect, the clause is `PathsInv`. -/
theorem ConfiguredPaths.pathsInv (h : ConfiguredPaths c redir st)
    (router : redir = none ∨ c.gateway4 ≠ 0#u32) : PathsInv c redir st :=
  ⟨h.failed, h.learned, fun e he => ⟨h.entries6 e he, h.entries4 e he⟩,
    fun rs rd rt rg hr => ⟨router.resolve_left (fun none => by rw [none] at hr; cases hr),
      h.inForce rs rd rt rg hr⟩⟩

private theorem path_eq_iff (rs rd src dst : U32) (rt tos : U8) :
    (⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ : PathKey) =
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ ↔
    rs = src ∧ rd = dst ∧ rt = tos := by
  constructor
  · intro same
    have h1 := congrArg PathKey.source same
    have h2 := congrArg PathKey.destination same
    have h3 := congrArg PathKey.tos same
    exact ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h1),
      UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h2), UScalar.eq_of_val_eq h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- The native lookup with a Redirect and no default router: the Redirect's path alone has a
next hop off the link. -/
private theorem hop4For_noRouter {e4 : List Cidr4} {rs rd rg : U32} {rt : U8} (none4 : c.gateway4 = 0#u32)
    (src dst : U32) (tos : U8) :
    hop4For c e4 (some (rs, rd, rt, rg)) src dst tos =
      if direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) then some dst
      else if rs = src ∧ rd = dst ∧ rt = tos then gatewayHop4 e4 rg else none := by
  unfold hop4For; simp only [none4, ↓reduceIte]

private theorem firstHop4_iff_noRouter {e4 : List Cidr4} {rs rd rg : U32} {rt : U8}
    (h : ConfiguredPaths c (some (rs, rd, rt, rg)) st) (none4 : c.gateway4 = 0#u32)
    (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (src dst : U32) (tos : U8) (hop : List UInt8) :
    FirstHop (hostOf c e4 e6 g4 g6) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
      ∃ y, hop4For c e4 (some (rs, rd, rt, rg)) src dst tos = some y ∧ hop = natBytes 4 y.val := by
  have link : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
      direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
    simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
  rw [hop4For_noRouter none4]
  constructor
  · intro first
    cases first with
    | onLink here => rw [link] at here; exact ⟨dst, by simp [here], rfl⟩
    | cached e remote found _ legal =>
      have off := remote
      rw [link] at remote
      have inside : e ∈ st.routes := List.mem_of_find?_eq_some found
      have key : e.key = ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ := by
        simpa [HostPaths.route] using List.find?_some found
      rcases h.entries4 e inside (by rw [key]) with ⟨rs', rd', rt', rg', same, ekey, gateway⟩ | ⟨router, _⟩
      · cases same
        have path := (path_eq_iff _ _ _ _ _ _).mp (ekey.symm.trans key)
        have usable := not_bcastHop4_of_legal c e4 e6 g4 g6 _ rfl off rg (gateway ▸ legal)
        exact ⟨rg, by simp [remote, path, gatewayHop4, usable], gateway⟩
      · exact absurd none4 router
    | byDefault _ _ _ listed _ _ =>
      simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, none4] at listed
  · rintro ⟨y, found, rfl⟩
    cases here : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
    | true =>
      simp only [here, ↓reduceIte, Option.some.injEq] at found
      subst found; exact .onLink (link.trans here)
    | false =>
      have off := link.trans here
      simp only [here, Bool.false_eq_true, ↓reduceIte] at found
      split_ifs at found with path
      obtain ⟨rfl, rfl, rfl⟩ := path
      unfold gatewayHop4 at found
      split_ifs at found with broadcast
      cases found
      refine .cached ⟨_, natBytes 4 rg.val⟩ off (h.inForce _ _ _ _ rfl) (fun old => ?_)
        (legal_of_not_bcastHop4 c e4 e6 g4 g6 _ rfl rg (Bool.eq_false_iff.mpr broadcast))
      unfold Replaceable at old; rw [h.failed] at old; exact List.not_mem_nil old.2.1

/-- The first hop of an IPv4 path is the one the native lookup gives, with a default router
beside the Redirect or without. -/
theorem ConfiguredPaths.firstHop4_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (h : ConfiguredPaths c redir st) (src dst : U32) (tos : U8) (hop : List UInt8) :
    FirstHop (hostOf c e4 e6 g4 g6) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
      ∃ y, hop4For c e4 redir src dst tos = some y ∧ hop = natBytes 4 y.val := by
  by_cases router : c.gateway4 = 0#u32
  · cases redir with
    | none => exact IpLayerV4.firstHop4_iff_hop4For c e4 e6 g4 g6 none st (h.pathsInv (.inl rfl)) src dst tos hop
    | some r => exact firstHop4_iff_noRouter h router e6 g4 g6 src dst tos hop
  · exact IpLayerV4.firstHop4_iff_hop4For c e4 e6 g4 g6 redir st (h.pathsInv (.inr router)) src dst tos hop

/-- A send along the path the native lookup gives keeps the clause; where the lookup gives
nothing, the path has no first hop. -/
theorem ConfiguredPaths.firstHop4_of (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (h : ConfiguredPaths c redir st) (src dst : U32) (tos : U8) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    match hop4For c e4 redir src dst tos with
    | some y =>
      FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) ∧
        ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) st' ∧
          ConfiguredPaths c redir st'
    | none => ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st k hop := by
  intro k
  by_cases router : redir = none ∨ c.gateway4 ≠ 0#u32
  · have old := firstHop4_of_hop4For c e4 e6 g4 g6 redir st (h.pathsInv router) src dst tos
    cases found : hop4For c e4 redir src dst tos with
    | none => rw [found] at old; exact old
    | some y =>
      rw [found] at old
      obtain ⟨first, st', after, kept⟩ := old
      exact ⟨first, st', after, .of_pathsInv kept⟩
  · have first := h.firstHop4_iff c e4 e6 g4 g6 redir st src dst tos
    cases found : hop4For c e4 redir src dst tos with
    | none =>
      rintro ⟨hop, here⟩
      obtain ⟨y, some', _⟩ := (first hop).mp here
      rw [found] at some'; cases some'
    | some y =>
      refine ⟨(first _).mpr ⟨y, found, rfl⟩, st, CacheAfterSendFields.spec
        { failed_eq := rfl, positive_eq := rfl, paths_eq := rfl, routes_from := fun _ inside => .inl inside,
          route_cached := fun off => ?_ }, h⟩
      obtain ⟨some', none4⟩ := not_or.mp router
      obtain ⟨⟨rs, rd, rt, rg⟩, rfl⟩ := Option.ne_none_iff_exists'.mp some'
      rw [hop4For_noRouter (not_not.mp none4)] at found
      have link : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
          direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
        simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
      have off' : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
        link.symm.trans off
      simp only [off', Bool.false_eq_true, ↓reduceIte] at found
      split_ifs at found with path
      obtain ⟨rfl, rfl, rfl⟩ := path
      unfold gatewayHop4 at found
      split_ifs at found
      cases found
      exact h.inForce _ _ _ _ rfl

/-- A send along another path may drop the Redirect, as the native cache does when no
message is owed. -/
theorem ConfiguredPaths.firstHop4_evict (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (rs rd : U32) (rt : U8) (rg : U32)
    (st : HostPaths) (h : ConfiguredPaths c (some (rs, rd, rt, rg)) st)
    (src dst : U32) (tos : U8) (other : ¬ (rs = src ∧ rd = dst ∧ rt = tos))
    (y : U32) (found : hop4For c e4 (some (rs, rd, rt, rg)) src dst tos = some y) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) ∧
      ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) st' ∧
        ConfiguredPaths c none st' := by
  intro k
  by_cases router : c.gateway4 = 0#u32
  · refine ⟨(h.firstHop4_iff c e4 e6 g4 g6 _ st src dst tos _).mpr ⟨y, found, rfl⟩,
      { st with routes := [] }, CacheAfterSendFields.spec
        { failed_eq := rfl, positive_eq := rfl, paths_eq := rfl, routes_from := (fun _ inside => nomatch inside),
          route_cached := fun off => ?_ },
      ⟨h.failed, h.learned, (fun _ inside => nomatch inside), (fun _ inside => nomatch inside),
        (fun _ _ _ _ none => nomatch none)⟩⟩
    rw [hop4For_noRouter router] at found
    have link : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
    have off' : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      link.symm.trans off
    simp [off', other] at found
  · obtain ⟨first, st', after, kept⟩ := firstHop4_of_hop4For_evict c e4 e6 g4 g6 rs rd rt rg st
      (h.pathsInv (.inr router)) src dst tos other y found
    exact ⟨first, st', after, .of_pathsInv kept⟩

private theorem route6_filter (paths : HostPaths) {k : PathKey} (v6 : k.ipv6 = true) :
    ({ paths with routes := paths.routes.filter fun e => e.key.ipv6 } : HostPaths).route k = paths.route k := by
  unfold HostPaths.route
  rw [List.find?_filter]
  congr 1; funext e
  by_cases same : e.key = k
  · simp [same, v6]
  · simp [same]

/-- No IPv6 path reads an IPv4 entry. -/
private theorem firstHop6_filter (cfg : HostConfig) (paths : HostPaths) {k : PathKey} (v6 : k.ipv6 = true)
    (hop : List UInt8) :
    FirstHop cfg { paths with routes := paths.routes.filter fun e => e.key.ipv6 } k hop ↔
      FirstHop cfg paths k hop := by
  constructor
  · intro first
    cases first with
    | onLink here => exact .onLink here
    | cached e remote found kept legal => exact .cached e remote (route6_filter paths v6 ▸ found) kept legal
    | byDefault _ remote none listed kept legal =>
      exact .byDefault _ remote (fun e found => none e (route6_filter paths v6 ▸ found)) listed kept legal
  · intro first
    cases first with
    | onLink here => exact .onLink here
    | cached e remote found kept legal => exact .cached e remote ((route6_filter paths v6).trans found) kept legal
    | byDefault _ remote none listed kept legal =>
      exact .byDefault _ remote (fun e found => none e ((route6_filter paths v6).symm.trans found)) listed kept legal

/-- The same for an IPv6 path: its first hop is the one the native lookup gives. -/
theorem ConfiguredPaths.firstHop6_of (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (h : ConfiguredPaths c redir st) (src : List UInt8) (dst : U128) (tos : Nat) :
    match hop6Of c.gateway6 e6 dst with
    | some y =>
      FirstHop (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩ (natBytes 16 y.val) ∧
        ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩
          (natBytes 16 y.val) st' ∧ ConfiguredPaths c redir st'
    | none => ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  have only6 : PathsInv c none { st with routes := st.routes.filter fun e => e.key.ipv6 } :=
    ⟨h.failed, h.learned, fun e inside => ⟨h.entries6 e (List.mem_filter.mp inside).1,
      fun v4 => by rw [(List.mem_filter.mp inside).2] at v4; cases v4⟩, fun _ _ _ _ none => nomatch none⟩
  have old := firstHop6_of_hop6 c e4 e6 g4 g6 none _ only6 src dst tos
  cases found : hop6Of c.gateway6 e6 dst with
  | none =>
    rw [found] at old
    exact fun ⟨hop, first⟩ => old ⟨hop, (firstHop6_filter _ st rfl hop).mpr first⟩
  | some y =>
    rw [found] at old
    have first := (firstHop6_filter _ st (k := ⟨true, src, natBytes 16 dst.val, tos⟩) rfl _).mp old.1
    cases here : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) with
    | true =>
      exact ⟨first, st, CacheAfterSendFields.spec
        { failed_eq := rfl, positive_eq := rfl, paths_eq := rfl, routes_from := fun _ inside => .inl inside,
          route_cached := fun off => by simp [here] at off }, h⟩
    | false =>
      have router : c.gateway6 ≠ 0#u128 ∧ y = c.gateway6 := by
        have off : ¬ (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
            e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
              (dst.bv &&& mask6Of cidr.«prefix».val)) = true) := fun on => by
          have := (direct6_iff c e4 e6 g4 g6 dst).mpr on
          simp [direct, this] at here
        unfold hop6Of at found
        simp only [off, ↓reduceIte] at found
        split_ifs at found with none
        exact ⟨none, (Option.some.inj found).symm⟩
      obtain ⟨some6, rfl⟩ := router
      refine ⟨first, { st with
          routes := ⟨⟨true, src, natBytes 16 dst.val, tos⟩, natBytes 16 c.gateway6.val⟩ :: st.routes },
        CacheAfterSendFields.spec
          { failed_eq := rfl, positive_eq := rfl, paths_eq := rfl
            routes_from := fun e inside => (List.mem_cons.mp inside).symm
            route_cached := fun _ => by simp [HostPaths.route] },
        { failed := h.failed, learned := h.learned
          entries6 := fun e inside v6 => by
            rcases List.mem_cons.mp inside with rfl | old
            · exact ⟨some6, rfl⟩
            · exact h.entries6 e old v6
          entries4 := fun e inside v4 => by
            rcases List.mem_cons.mp inside with rfl | old
            · cases v4
            · exact h.entries4 e old v4
          inForce := fun rs rd rt rg redirect => by
            have kept := h.inForce rs rd rt rg redirect
            simpa [HostPaths.route] using kept }⟩

#print axioms ConfiguredPaths.pathsInv
#print axioms ConfiguredPaths.firstHop4_iff
#print axioms ConfiguredPaths.firstHop4_of
#print axioms ConfiguredPaths.firstHop4_evict
#print axioms ConfiguredPaths.firstHop6_of

end StackGlue.Poll
