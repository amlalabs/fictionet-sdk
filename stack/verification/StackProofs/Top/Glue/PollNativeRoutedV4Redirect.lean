import StackProofs.Top.Glue.PollNativeRoutedRedirectInv
import StackProofs.Top.Glue.PollEntryIpNativeV4Redirect

/-! Routed native IPv4 Redirect handler (`native_v4_handle_redirect_routed`)
directly on `IpNativeRoutedInv` for arbitrary installed IPv4 static routes
`r4`, arbitrary configured default routers (including `0.0.0.0` or broadcast),
arbitrary owed frames `q.owed`, and arbitrary existing Redirect entries (none,
same full `(src, dst, tos)` key, or a different key evicted with its own
independent static-route fallback and owed-frame rerouting). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedV4Redirect

variable {R MB : Usize}

private theorem frameKey_of_onPath4_routed {f : StackBoundary.Frame} {k : PathKey}
    (h : OnPath4 f k) : Whole.frameKey f = k := by
  unfold Whole.frameKey; have hne6 : byteAt f.bytes 0 / 16 ≠ 6 := by rw [h.2.1]; decide
  simp [hne6, h.2.2]

private theorem slice_be32_ok (sl : Slice U8) {bs : List UInt8} (hw : wire sl.val = bs)
    (i0 i1 i2 i3 : Usize) (off : Nat)
    (hi0 : i0.val = off) (hi1 : i1.val = off + 1) (hi2 : i2.val = off + 2) (hi3 : i3.val = off + 3)
    (hlen : off + 4 ≤ sl.length) :
    ∃ b0 b1 b2 b3 : U8,
      Slice.index_usize sl i0 = ok b0 ∧ Slice.index_usize sl i1 = ok b1 ∧
      Slice.index_usize sl i2 = ok b2 ∧ Slice.index_usize sl i3 = ok b3 ∧
      (core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3])).val = be32 bs off := by
  obtain ⟨b0, hb0, hb0v⟩ := slice_idx_ok sl i0 off hi0 (by omega)
  obtain ⟨b1, hb1, hb1v⟩ := slice_idx_ok sl i1 (off + 1) hi1 (by omega)
  obtain ⟨b2, hb2, hb2v⟩ := slice_idx_ok sl i2 (off + 2) hi2 (by omega)
  obtain ⟨b3, hb3, hb3v⟩ := slice_idx_ok sl i3 (off + 3) hi3 (by omega)
  refine ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, ?_⟩
  have hg : ∀ k (hk : k < sl.length), sl.val[k]? = some (sl.val[k]'(by simpa [Slice.length] using hk)) :=
    fun k hk => List.getElem?_eq_getElem (by simpa [Slice.length] using hk)
  rw [u32_from_be_bytes_val, Array.make_val, ← hw]; unfold be32 beNat byteAt wire
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
    List.getElem?_map, hg off (by omega), hg (off + 1) (by omega), hg (off + 2) (by omega), hg (off + 3) (by omega),
    Option.map_some, ← hb0v, ← hb1v, ← hb2v, ← hb3v]; rfl

private theorem source4_eq_natBytes_of_be32 {bs : List UInt8} {u : U32}
    (hlen : 16 ≤ bs.length) (hbe : u.val = be32 bs 12) :
    source4 bs = natBytes 4 u.val := by
  have h4 : (source4 bs).length = 4 := by simp [source4, slice]; omega
  rw [← natBytes_addr4 (source4 bs) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
  have hbn : beNat (source4 bs) 0 4 = u.val := by
    rw [hbe]; unfold source4 be32
    simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [List.getElem?_take, List.getElem?_drop]
  rw [hbn, Nat.mod_eq_of_lt (u32_lt u)]

private theorem firstHop_of_firstHopWithStatic_v4_nil {cfg : HostConfig} {r6 : List routes.Route6}
    {st : HostPaths} {now : Nat} {k : PathKey} {hop : List UInt8}
    (hv4 : k.ipv6 = false) (h : FirstHopWithStatic cfg [] r6 st now k hop) : FirstHop cfg st k hop := by
  cases h with
  | onLink h => exact .onLink h
  | cached e r f u l => exact .cached e r f u l
  | static4 _ _ _ _ m => simp only [List.map_nil, LongestPrefixRoute4] at m; obtain ⟨_, hm, _⟩ := m; cases hm
  | static6 _ hv6 => rw [hv4] at hv6; cases hv6
  | byDefault => exact .byDefault _ ‹_› ‹_› ‹_› ‹_› ‹_›

/-- Route-table update installing the new IPv4 Redirect while keeping all IPv6 route entries. -/
def routedRedirectPaths (st : HostPaths) (kq : PathKey) (gw : U32) : HostPaths :=
  { st with routes := ⟨kq, natBytes 4 gw.val⟩ :: st.routes.filter (fun e => e.key.ipv6) }

theorem routedRedirectPaths_route_hit (st : HostPaths) (kq : PathKey) (gw : U32) :
    (routedRedirectPaths st kq gw).route kq = some ⟨kq, natBytes 4 gw.val⟩ := by
  simp [routedRedirectPaths, HostPaths.route]

theorem routedRedirectPaths_route_v4_miss {st : HostPaths} {kq k : PathKey} {gw : U32}
    (hv4 : k.ipv6 = false) (hne : k ≠ kq) : (routedRedirectPaths st kq gw).route k = none := by
  unfold routedRedirectPaths HostPaths.route
  rw [List.find?_cons, decide_eq_false hne.symm]; dsimp only
  rw [List.find?_eq_none]; intro e he hm; have h6 := (List.mem_filter.mp he).2; rw [of_decide_eq_true hm, hv4] at h6; cases h6

theorem routedRedirectPaths_route_v6 {st : HostPaths} {kq k : PathKey} {gw : U32}
    (hkq4 : kq.ipv6 = false) (hv6 : k.ipv6 = true) : (routedRedirectPaths st kq gw).route k = st.route k := by
  have hne : kq ≠ k := fun h => by rw [h, hv6] at hkq4; cases hkq4
  unfold routedRedirectPaths HostPaths.route
  rw [List.find?_cons, decide_eq_false hne]; dsimp only
  induction st.routes with
  | nil => rfl
  | cons e rest ih =>
    by_cases h6 : e.key.ipv6 = true
    · simp only [List.filter_cons, h6, ↓reduceIte, List.find?_cons]
      by_cases hk : e.key = k
      · simp [hk]
      · rw [decide_eq_false hk]; exact ih
    · have hne_e : e.key ≠ k := fun h => h6 (by rw [h, hv6])
      simp only [List.filter_cons, Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte]
      rw [List.find?_cons, decide_eq_false hne_e]; exact ih

/-- Quoted-path static lookup and sender-matching rule for an IPv4 Redirect. -/
structure RoutedRedirect4Lookup (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (r4 : List routes.Route4)
    (g4 : List U32) (g6 : List U128) (s : StackDriven.IpState R MB) (paths : HostPaths)
    (qsrc qdst : U32) (qtos : U8) (sender : U32) (sgQuoted : Option U32) (hopOpt : Option U32) : Prop where
  longest : LongestPrefixRoute4 (r4.map toSpecRoute4) qdst.bv s.host.now.val (sgQuoted.map UScalar.bv)
  hop_eq : hopOpt = hop4WithStatic c e4 (redirOf s.host) sgQuoted qsrc qdst qtos
  sender_iff : hopOpt = some sender ↔
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sgQuoted none) paths
      (redirectPathKey qsrc qdst qtos) (natBytes 4 sender.val)

/-- Independent fallback evidence for an evicted IPv4 Redirect on a distinct key. -/
structure RoutedRedirect4Evicted (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (paths' : HostPaths) (qsrc qdst : U32) (qtos : U8)
    (oldSrc oldDst : U32) (oldTos : U8) (oldRouter : U32) (sgEvicted backOpt : Option U32) : Prop where
  prior_redir : redirOf s.host = some (oldSrc, oldDst, oldTos, oldRouter)
  distinct_key : ¬ (oldSrc = qsrc ∧ oldDst = qdst ∧ oldTos = qtos)
  evicted_none : paths'.route (redirectPathKey oldSrc oldDst oldTos) = none
  longest : LongestPrefixRoute4 (r4.map toSpecRoute4) oldDst.bv s.host.now.val (sgEvicted.map UScalar.bv)
  fallback_lookup : Host.next_hop4_for_at (ipMem R MB) { s.host with redirect4_set := false }
    oldSrc oldDst oldTos s.host.now = ok backOpt
  fallback_eq : backOpt = hop4WithStatic c e4 none sgEvicted oldSrc oldDst oldTos
  fallback_some : ∀ back, backOpt = some back →
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sgEvicted none) paths'
      (redirectPathKey oldSrc oldDst oldTos) (natBytes 4 back.val) ∧
    FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths' s.host.now.val
      (redirectPathKey oldSrc oldDst oldTos) (natBytes 4 back.val)
  fallback_none : backOpt = none → Routes4NoBcastTie e4 r4 →
    ¬ ∃ hop, FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths' s.host.now.val
      (redirectPathKey oldSrc oldDst oldTos) hop

/-- Full acceptance witness of `v4.handle_redirect` on `IpNativeRoutedInv`. -/
structure RoutedRedirect4Accepted (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (w : List UInt8) (sender : U32)
    (h' : StackHost R MB) (st' : HostPaths) (owed' : List StackBoundary.Frame)
    (sgQuoted : Option U32) (qsrc qdst : U32) (qtos : U8) (gw : U32) : Prop where
  qsrc_eq : source4 ((payload4 w).drop 8) = natBytes 4 qsrc.val
  qdst_eq : v4Dst ((payload4 w).drop 8) = qdst.val
  qtos_eq : v4Tos ((payload4 w).drop 8) = qtos.val
  gw_eq : gw.val = be32 (payload4 w) 4
  remote : direct4 (hostOf c e4 [] [] []) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false
  router_legal : bcastHop4 e4 gw = false
  lookup : RoutedRedirect4Lookup c e4 e6 r4 g4 g6 s q.paths qsrc qdst qtos sender sgQuoted (some sender)
  sender_firstHop_static : FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val
    (redirectPathKey qsrc qdst qtos) (natBytes 4 sender.val)
  host_redir : redirOf h' = some (qsrc, qdst, qtos, gw)
  host_last4 : h'.last4 = (0#u32, none) ∧ h'.last4_until = core.num.U64.MAX
  host_routes_kept : h'.routes4 = s.host.routes4 ∧ h'.routes4_len = s.host.routes4_len ∧
    h'.routes6 = s.host.routes6 ∧ h'.routes6_len = s.host.routes6_len
  host_pmtu_six_kept : h'.pmtu4 = s.host.pmtu4 ∧ h'.pmtu6 = s.host.pmtu6 ∧ h'.six = s.host.six
  paths_eq : st' = routedRedirectPaths q.paths (redirectPathKey qsrc qdst qtos) gw
  v6_routes_kept : ∀ k, k.ipv6 = true → st'.route k = q.paths.route k
  eviction_and_owed :
    ((∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) → rs = qsrc ∧ rd = qdst ∧ rt = qtos) ∧
      owed' = q.owed.map (rerouteFrame (redirectPathKey qsrc qdst qtos) (natBytes 4 gw.val))) ∨
    (∃ oldSrc oldDst oldTos oldRouter sgEvicted backOpt,
      RoutedRedirect4Evicted c e4 e6 r4 r6 g4 g6 s st' qsrc qdst qtos oldSrc oldDst oldTos oldRouter sgEvicted backOpt ∧
      owed' = List.map (rerouteFrame (redirectPathKey qsrc qdst qtos) (natBytes 4 gw.val))
        (match backOpt with
        | none => q.owed
        | some back => q.owed.map (rerouteFrame (redirectPathKey oldSrc oldDst oldTos) (natBytes 4 back.val))))

/-- Acceptance precondition of `v4.handle_redirect` at quoted-route choice `sg`. -/
def RoutedRedirect4AcceptAt (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4)
    (h : StackHost R MB) (sender : U32) (pay : List UInt8) (sg : Option U32) : Prop :=
  28 ≤ pay.length ∧ byteAt pay 1 ≤ 3 ∧
  let q := pay.drop 8
  20 ≤ q.length ∧ v4Version q = 4 ∧ 5 ≤ v4Ihl q ∧ v4HeaderLen q ≤ q.length ∧
  ∃ (qsrc qdst gw : U32) (qtos : U8),
    gw.val = be32 pay 4 ∧ source4 q = natBytes 4 qsrc.val ∧ v4Dst q = qdst.val ∧ v4Tos q = qtos.val ∧
    (∃ l, (hostOf c e4 [] [] []).local4 l = true ∧ sameNet4 (hostOf c e4 [] [] []) l (natBytes 4 gw.val) = true) ∧
    bcastHop4 e4 gw = false ∧
    direct4 (hostOf c e4 [] [] []) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false ∧
    (LongestPrefixRoute4 (r4.map toSpecRoute4) qdst.bv h.now.val (sg.map UScalar.bv) →
      hop4WithStatic c e4 (redirOf h) sg qsrc qdst qtos = some sender)

/-- Complete outcome of `v4.handle_redirect` on `IpNativeRoutedInv`. -/
structure RoutedRedirect4Post (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (t : Nat) (w : List UInt8)
    (link : StackBoundary.LinkCast) (sender : U32) (msg : Slice U8) (h' : StackHost R MB)
    (act : Icmp4Action) (st' : HostPaths) (owed' : List StackBoundary.Frame) (sgQuoted : Option U32) : Prop where
  run : v4.handle_redirect (ipMem R MB) s.host sender msg = ok h'
  route_ok : ∀ gw, sgQuoted = some gw → ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some gw.bv)
  answer : Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sgQuoted none) ipChoices t q.paths w link act [] st'
  rerouted_static : ReroutedWithStatic (hostOf c e4 e6 g4 g6) r4 r6 st' s.host.now.val q.owed owed'
  rerouted_empty_owed : q.owed = [] → owed' = [] ∧
    Whole.Rerouted (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sgQuoted none) st' q.owed owed'
  rerouted_empty_r4 : r4 = [] → sgQuoted = none ∧ Whole.Rerouted (hostOf c e4 e6 g4 g6) st' q.owed owed'
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with paths := st', owed := owed' }
  no_stale : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) → r4 = [] ∨ NoStaleRoute4 (redirOf h') st'
  outcome : (h' = s.host ∧ st' = q.paths ∧ owed' = q.owed ∧
      ¬ RoutedRedirect4AcceptAt c e4 r4 s.host sender (payload4 w) sgQuoted) ∨
    ∃ qsrc qdst qtos gw, RoutedRedirect4Accepted c e4 e6 r4 r6 g4 g6 s q w sender h' st' owed' sgQuoted qsrc qdst qtos gw
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now

private theorem next_hop4_for_routed_host {c : Config} {e4 : List Cidr4} {r4 : List routes.Route4}
    {h : StackHost R MB} (hcfg : h.config = c)
    (haddr : ∃ s4, (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4 ∧
      h.v4_len.val ≤ s4.length ∧ s4.val.take h.v4_len.val = e4)
    (hr4 : h.routes4.val.take h.routes4_len.val = r4) (src dst : U32) (tos : U8) (now : U64) :
    ∃ sg : Option U32, LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (sg.map UScalar.bv) ∧
      Host.next_hop4_for_at (ipMem R MB) h src dst tos now = ok (hop4WithStatic c e4 (redirOf h) sg src dst tos) := by
  obtain ⟨addrs, read, len, same⟩ := haddr
  obtain ⟨sg, selected, spec⟩ := next_hop4_for_at_static_spec (ipMem R MB) h addrs h.routes4.to_slice read len rfl src dst tos now
  obtain ⟨hop, run, exactHop⟩ := ok_of_spec spec; rw [hcfg, same] at exactHop
  have htake : h.routes4.to_slice.val.take h.routes4_len.val = r4 := by simpa only [Array.val_to_slice] using hr4
  rw [htake] at selected; exact ⟨sg, selected, run.trans (congrArg Result.ok exactHop)⟩

private theorem lpm4_nil_none {r4 : List routes.Route4} {dst : BitVec 32} {now : Nat} {sg : Option U32}
    (hr4 : r4 = []) (h : LongestPrefixRoute4 (r4.map toSpecRoute4) dst now (sg.map UScalar.bv)) : sg = none := by
  subst hr4; cases sg with | none => rfl | some g => simp only [List.map_nil, LongestPrefixRoute4] at h; obtain ⟨_, hm, _⟩ := h; cases hm

/-- Native `v4.handle_redirect` on `IpNativeRoutedInv` with arbitrary installed
IPv4/IPv6 routes, zero or unusable default IPv4 router, arbitrary owed frames,
and arbitrary existing Redirect entries (none, same key, or distinct evicted key). -/
theorem native_v4_handle_redirect_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast) (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (sender : U32) (hsender : sender.val = v4Src w)
    (msg : Slice U8) (hmsg : wire msg.val = payload4 w)
    (h8 : 8 ≤ msg.length) (hcv : ChecksumVerifies (payload4 w))
    (ht5 : byteAt (payload4 w) 0 = 5) (t : Nat) :
    ∃ h' act st' owed' sgQuoted,
      RoutedRedirect4Post c e4 e6 r4 r6 g4 g6 s q t w link sender msg h' act st' owed' sgQuoted := by
  let mem := ipMem R MB
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ := specDest_choice c e4 e6 g4 g6 w hw.1 link haddr d_m hdm
  have hmlen : (payload4 w).length = msg.length := by rw [← hmsg, wire_length]
  have hbyte : ∀ i (hi : i < msg.length), byteAt (payload4 w) i = (msg.val[i]'(by simpa [Slice.length] using hi)).val :=
    fun i hi => by rw [← hmsg, byteAt_wire msg.val i (by simpa [Slice.length] using hi)]
  have hdm_src : d_m.header.src = addr4 (source4 w) := by
    obtain ⟨d', _, hm⟩ := meaning4_fields w hw hclean.1
    rw [← Option.some.inj (hm.meaning.symm.trans hdm), hm.src_eq]
  have hsrc_nb : source4 w = natBytes 4 sender.val := source4_eq_natBytes_of_be32 (by have := hw.1; omega) hsender
  have hkeep_sg : ∀ (sg4 : Option U32)
      (hrok : ∀ gw, sg4 = some gw → ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some gw.bv)),
      ¬ RoutedRedirect4AcceptAt c e4 r4 s.host sender (payload4 w) sg4 →
      v4.handle_redirect mem s.host sender msg = ok s.host →
      ((∀ e, ¬ Icmp4HasError d_m.payload e) →
        ∃ act, Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices t q.paths w link act [] q.paths) →
      ∃ h' act st' owed' sg', RoutedRedirect4Post c e4 e6 r4 r6 g4 g6 s q t w link sender msg h' act st' owed' sg' := by
    intro sg4 hrok hnotacc hrun hok_noerr
    have hnil_sg : r4 = [] → sg4 = none := fun hr4 => by
      cases hsg : sg4 with | none => rfl | some g => obtain ⟨_, hl⟩ := hrok g hsg; exact absurd (lpm4_nil_none (sg := some g) hr4 hl) (by simp)
    obtain ⟨act, hans⟩ : ∃ act, Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices t q.paths w link act [] q.paths := by
      by_cases herr : ∃ e, Icmp4HasError d_m.payload e
      · exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun hno => False.elim (by obtain ⟨e, he⟩ := herr; exact hno e he),
          fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
      · push Not at herr; exact hok_noerr (fun e => herr e)
    exact ⟨s.host, act, q.paths, q.owed, sg4,
      { run := hrun, route_ok := hrok, answer := hans, rerouted_static := reroutedWithStatic_refl _ _ _ _ _ _
        rerouted_empty_owed := fun hq => ⟨hq, by rw [hq]; exact .nil⟩
        rerouted_empty_r4 := fun hr4 => ⟨hnil_sg hr4, rerouted_refl _ _ _⟩
        inv := hinv, no_stale := id, outcome := Or.inl ⟨rfl, rfl, rfl, hnotacc⟩, limit_last := rfl, now_kept := rfl }⟩
  have hkeep0 := fun hnotacc hrun hok => hkeep_sg none (fun _ h => by cases h) hnotacc hrun hok
  have herr_disc : ¬ RoutedRedirect4AcceptAt c e4 r4 s.host sender (payload4 w) none →
      v4.handle_redirect mem s.host sender msg = ok s.host → (∃ e, Icmp4HasError (payload4 w) e) →
      ∃ h' act st' owed' sg', RoutedRedirect4Post c e4 e6 r4 r6 g4 g6 s q t w link sender msg h' act st' owed' sg' :=
    fun hnotacc hrun ⟨e, he⟩ => hkeep0 hnotacc hrun (fun hno => False.elim (hno e (by rw [hdm_pay]; exact he)))
  have hdiscard_ans : ∀ (sg4 : Option U32) (x : Icmp4Message), icmp4Meaning d_m.payload = some x →
      Icmp4AllowedAction (hostAddresses (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none))
        (fun g => ∃ l, (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none).local4 l = true ∧
          sameNet4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) l (natBytes 4 g.toNat) = true)
        (fun dst gw => FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) q.paths
          ⟨false, match x with | .redirect _ _ qu => source4 qu | _ => spec_c.getD [],
            natBytes 4 dst.toNat, match x with | .redirect _ _ qu => v4Tos qu | _ => 0⟩ (natBytes 4 gw.toNat))
        (addr4 (spec_c.getD [])) (some (min (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none).mtu4
          (q.paths.sendLimit (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
            ⟨false, spec_c.getD [], source4 w, v4Tos w⟩)))
        none none 0 0 ipChoices.timestamps [] d_m x .discard →
      (∀ e, ¬ Icmp4HasError d_m.payload e) →
      ∃ act, Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices t q.paths w link act [] q.paths :=
    fun _ x hmx hall hnoerr => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
      Answer4ResponseFields.spec (now := t) {
        x := x, dest_spec := spec_c, meaning := hmx, spec_dest := hspec_c, frag_reply := false
        received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
        allowed := hall, outcome := ⟨rfl, rfl⟩ }, fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
  have hia_ok : ∀ (sg4 : Option U32), IcmpAccepted4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) w link :=
    fun _ => ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
      unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩
  by_cases hlt28 : Slice.len msg < 28#usize
  · have hlt28_m : msg.length < 28 := by scalar_tac
    refine herr_disc (fun ha => by have := ha.1; omega) (by unfold v4.handle_redirect; simp [hlt28]) ⟨.shortQuote, ?_⟩
    unfold Icmp4HasError icmpType; dsimp only
    have hq_len : ((payload4 w).drop 8).length = msg.length - 8 := by rw [List.length_drop, hmlen]
    rw [ht5]; refine ⟨by decide, by omega, ?_⟩
    simp only [show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega, ↓reduceIte]
    rw [hq_len]; exact lt_of_lt_of_le (by omega) (le_max_left 20 _)
  have hge28 : 28 ≤ msg.length := by scalar_tac
  obtain ⟨code, hcode, hcodev⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
  have hcode_b : byteAt (payload4 w) 1 = code.val := by rw [hbyte 1 (by omega), hcodev]
  have hmean5_raw : icmp4Meaning d_m.payload = some (.redirect code.bv (BitVec.ofNat 32 (be32 (payload4 w) 4)) ((payload4 w).drop 8)) := by
    rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode; rw [ht5, hcode_b]
    rw [(BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt code)]; rfl) : BitVec.ofNat 8 code.val = code.bv)]
    simp [show ¬ (payload4 w).length < 8 by omega]
  by_cases hcode3 : code > 3#u8
  · have hcgt3 : 3 < code.val := by scalar_tac
    exact hkeep0 (fun ha => by have := ha.2.1; omega) (by unfold v4.handle_redirect; simp only [hlt28, hcode, hcode3, ↓reduceIte, bind_ok])
      (hdiscard_ans none _ hmean5_raw ⟨hown_c, hdst_c, hmean5_raw, Or.inr (Or.inr ⟨Or.inr (by simp; omega), rfl⟩)⟩)
  have hcode_le3 : code.val ≤ 3 := by scalar_tac
  obtain ⟨g0, g1, g2, g3, hg0, hg1, hg2, hg3, hgw_val⟩ := slice_be32_ok msg hmsg 4#usize 5#usize 6#usize 7#usize 4 rfl rfl rfl rfl (by omega)
  let gw : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [g0, g1, g2, g3])
  obtain ⟨qs, hqs, hqs_eq, hqs_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) msg { start := 8#usize } ⦃ sl =>
        sl.val = msg.val.drop 8 ∧ sl.length = msg.length - 8 ⦄ by step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hqs_w : wire qs.val = (payload4 w).drop 8 := by rw [hqs_eq, ← hmsg, wire_drop]
  have hqs_20 : 20 ≤ qs.length := by omega
  have hqs_byte : ∀ i (hi : i < qs.length), byteAt ((payload4 w).drop 8) i =
      (qs.val[i]'(by simpa [Slice.length] using hi)).val :=
    fun i hi => by rw [← hqs_w, byteAt_wire qs.val i (by simpa [Slice.length] using hi)]
  obtain ⟨qb0, hqb0, hqb0v⟩ := slice_idx_ok qs 0#usize 0 rfl (by omega)
  obtain ⟨qver, hqver, hqverv⟩ := ok_of_spec (show qb0 >>> 4#i32 ⦃ v => v.val = qb0.val >>> 4 ⦄ by step as ⟨v, hv, _⟩; exact hv)
  have hqver_w : qver.val = v4Version ((payload4 w).drop 8) := by
    rw [hqverv, Nat.shiftRight_eq_div_pow]; unfold v4Version; rw [hqs_byte 0 (by omega), hqb0v]
  have hqihl_w : (qb0 &&& 15#u8).val = v4Ihl ((payload4 w).drop 8) := by
    rw [UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    unfold v4Ihl; rw [hqs_byte 0 (by omega), hqb0v]
  have hqihl_lt16 : (UScalar.cast .Usize (qb0 &&& 15#u8) : Usize).val < 16 := by
    rw [U8.cast_Usize_val_eq, hqihl_w]; unfold v4Ihl; have := Ipv4Decode.byteAt_lt ((payload4 w).drop 8) 0; omega
  obtain ⟨qhl, hqhl, hqhlv⟩ := ok_of_spec (Usize.mul_spec (x := UScalar.cast .Usize (qb0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  have hqhl_w : qhl.val = v4HeaderLen ((payload4 w).drop 8) := by rw [hqhlv, U8.cast_Usize_val_eq, hqihl_w]; rfl
  have hq_len_w : ((payload4 w).drop 8).length = qs.length := by rw [← hqs_w, wire_length]
  have hmean5 : icmp4Meaning d_m.payload = some (.redirect code.bv gw.bv ((payload4 w).drop 8)) := by
    rw [hmean5_raw, ← hgw_val, (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt gw)]; rfl) : BitVec.ofNat 32 gw.val = gw.bv)]
  let redirTail : U32 → U32 → U8 → Result (StackHost R MB) := fun qsrc qdst qtos => do
    let o ← Host.next_hop4_for_at mem s.host qsrc qdst qtos s.host.now
    match o with
    | none => ok s.host
    | some hop =>
      if hop != sender then ok s.host else do
        let i21 ← redirStage1 mem s.host qsrc qdst qtos; let i22 ← icmp.Icmp.reroute4 mem i21 qsrc qdst qtos gw
        ok { s.host with
          last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
          redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos, redirect4_set := true, redirect4_gw := gw }
  let redirBody : Result (StackHost R MB) := do
    let b ← v4.on_arrival_net mem s.host gw
    if b then
      let b2 ← v4.broadcast_hop4 mem s.host gw
      if b2 then ok s.host else
        let q_tos ← Slice.index_usize qs 1#usize
        let i13 ← Slice.index_usize qs 12#usize; let i14 ← Slice.index_usize qs 13#usize; let i15 ← Slice.index_usize qs 14#usize; let i16 ← Slice.index_usize qs 15#usize
        let q_src ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [i13, i14, i15, i16]))
        let i17 ← Slice.index_usize qs 16#usize; let i18 ← Slice.index_usize qs 17#usize; let i19 ← Slice.index_usize qs 18#usize; let i20 ← Slice.index_usize qs 19#usize
        let q_dst ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [i17, i18, i19, i20]))
        let b1 ← Host.is_direct4 mem s.host q_src q_dst; if b1 then ok s.host else redirTail q_src q_dst q_tos
    else ok s.host
  have hpre_eq : v4.handle_redirect mem s.host sender msg =
      (if (((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)
       then ok s.host else redirBody) := by
    unfold v4.handle_redirect
    simp only [hlt28, hcode, hcode3, hg0, hg1, hg2, hg3, hqs, hqb0, hqver, hqhl, lift, bind_ok, ↓reduceIte, gw, redirBody, redirTail]; rfl
  by_cases hbadq : ((((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)) = true
  · have hrun0 : v4.handle_redirect mem s.host sender msg = ok s.host := by rw [hpre_eq]; simp only [hbadq, ↓reduceIte]
    simp only [Bool.or_eq_true] at hbadq
    rcases hbadq with ((h1 | h2) | h3) | h4
    · exfalso; have : qs.length < 20 := by scalar_tac
      omega
    · have hne4 : v4Version ((payload4 w).drop 8) ≠ 4 := fun h => by
        have : qver = 4#u8 := UScalar.eq_of_val_eq (by rw [hqver_w, h]; rfl); simp [this] at h2
      exact hkeep0 (fun ha => hne4 ha.2.2.2.1) hrun0 (hdiscard_ans none _ hmean5 ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inr ⟨Or.inl (by unfold quotedProtocol; simp [hne4]), rfl⟩)⟩)
    · have hlt5 : v4Ihl ((payload4 w).drop 8) < 5 := by have : (qb0 &&& 15#u8).val < 5 := by scalar_tac
                                                        omega
      exact hkeep0 (fun ha => by have := ha.2.2.2.2.1; omega) hrun0 (hdiscard_ans none _ hmean5 ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inr ⟨Or.inl (by unfold quotedProtocol; simp [show ¬ v4Ihl ((payload4 w).drop 8) ≥ 5 by omega]), rfl⟩)⟩)
    · have hlt_hl : ((payload4 w).drop 8).length < v4HeaderLen ((payload4 w).drop 8) := by have : qs.length < qhl.val := by scalar_tac
                                                                                           omega
      refine herr_disc (fun ha => by have := ha.2.2.2.2.2.1; omega) hrun0 ⟨.shortQuote, ?_⟩
      unfold Icmp4HasError icmpType; dsimp only; rw [ht5]; refine ⟨by decide, by omega, ?_⟩
      simp only [show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega, ↓reduceIte]
      exact lt_of_lt_of_le hlt_hl (le_max_right 20 _)
  have hbadq_f : ((((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)) = false :=
    Bool.eq_false_iff.mpr hbadq
  simp only [Bool.or_eq_true, not_or] at hbadq
  have hv4_q : v4Version ((payload4 w).drop 8) = 4 := by
    have : qver = 4#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hbadq.1.1.2); rw [← hqver_w, this]; rfl
  have hihl5_q : 5 ≤ v4Ihl ((payload4 w).drop 8) := by have : ¬ (qb0 &&& 15#u8).val < 5 := fun h => hbadq.1.2 (by scalar_tac); omega
  have hqp_some : quotedProtocol ((payload4 w).drop 8) ≠ none := by
    unfold quotedProtocol; have hc1 : ((payload4 w).drop 8).length ≥ 20 := by omega
    simp only [hc1, hv4_q, hihl5_q, and_self, ↓reduceIte]; intro h; cases h
  have hupdate_ans : ∀ (sg4 : Option U32) (st1 : HostPaths),
      RedirectReceived4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) q.paths (source4 w)
        ⟨false, source4 ((payload4 w).drop 8), natBytes 4 (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat,
          v4Tos ((payload4 w).drop 8)⟩ (natBytes 4 gw.bv.toNat) st1 →
      (∀ e, ¬ Icmp4HasError d_m.payload e) →
      Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices t q.paths w link
        (.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv (code.bv.toNat = 1 ∨ code.bv.toNat = 3)) [] st1 :=
    fun sg4 _ hout hnoerr => ⟨fun _ => ⟨d_m, hdm, fun _ =>
      Answer4ResponseFields.spec (now := t) {
        x := _, dest_spec := spec_c, meaning := hmean5, spec_dest := hspec_c, frag_reply := false
        received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
        allowed := ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩, outcome := ⟨rfl, hout⟩ },
      fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩, fun hnia => False.elim (hnia (hia_ok sg4))⟩
  obtain ⟨bon, hbon, hbon_spec⟩ := ok_of_spec (on_arrival_net_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq gw)
  cases bon with
  | false =>
    exact hkeep0 (fun ha => by
        obtain ⟨_, _, gw', _, hgw', _, _, _, hl, _⟩ := ha.2.2.2.2.2.2
        have : gw' = gw := UScalar.eq_of_val_eq (hgw'.trans hgw_val.symm); subst this; exact hbon_spec rfl hl)
      (by rw [hpre_eq, hbadq_f]; simp [redirBody, hbon])
      (hdiscard_ans none _ hmean5 ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inl (by dsimp only; rw [UScalar.bv_toNat]; exact hbon_spec rfl), rfl⟩)⟩)
  | true =>
    obtain ⟨qtos, hqtos, hqtosv⟩ := slice_idx_ok qs 1#usize 1 rfl (by omega)
    obtain ⟨s0, s1, s2, s3, hs0, hs1, hs2, hs3, hqsrc_be⟩ := slice_be32_ok qs hqs_w 12#usize 13#usize 14#usize 15#usize 12 rfl rfl rfl rfl (by omega)
    obtain ⟨d0, d1, d2, d3, hd0, hd1, hd2, hd3, hqdst_be⟩ := slice_be32_ok qs hqs_w 16#usize 17#usize 18#usize 19#usize 16 rfl rfl rfl rfl (by omega)
    let qsrc : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [s0, s1, s2, s3])
    let qdst : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [d0, d1, d2, d3])
    have hqtos_w : v4Tos ((payload4 w).drop 8) = qtos.val := by unfold v4Tos; rw [hqs_byte 1 (by omega), hqtosv]
    have hqsrc_w : source4 ((payload4 w).drop 8) = natBytes 4 qsrc.val := source4_eq_natBytes_of_be32 (by omega) hqsrc_be
    have hqdst_v : v4Dst ((payload4 w).drop 8) = qdst.val := hqdst_be.symm
    have hqdst_bv : (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat = qdst.val := by
      rw [hqdst_v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt qdst)]
    let kq : PathKey := redirectPathKey qsrc qdst qtos
    obtain ⟨bb, hbb, hbb_eq⟩ := ok_of_spec (broadcast_hop4_spec mem s.host s4 hs4 hs4le gw)
    rw [hs4eq] at hbb_eq
    cases bb
    case true =>
      exact hkeep0 (fun ha => by
          obtain ⟨_, _, gw', _, hgw', _, _, _, _, hnb, _⟩ := ha.2.2.2.2.2.2
          have : gw' = gw := UScalar.eq_of_val_eq (hgw'.trans hgw_val.symm); subst this; rw [hnb] at hbb_eq; cases hbb_eq)
        (by rw [hpre_eq, hbadq_f]; simp [redirBody, hbon, hbb]) (fun hnoerr =>
        ⟨_, hupdate_ans none q.paths ⟨(fun hacc => by
          exfalso; obtain ⟨_, _, hrem, _, hleg⟩ := hacc; dsimp only at hrem hleg; rw [UScalar.bv_toNat] at hleg
          have hnb := bcastHop4_false_of_legal hleg rfl hrem; rw [hnb] at hbb_eq; cases hbb_eq), fun _ => Or.inl rfl⟩ hnoerr⟩)
    have hgw_nb : bcastHop4 e4 gw = false := hbb_eq.symm
    obtain ⟨bdir, hbdir, hbdir_eq⟩ := ok_of_spec (is_direct4_spec mem s.host e6 g4 g6 s4 hs4 hs4le qsrc qdst)
    rw [hinv.cfgEq, hs4eq] at hbdir_eq
    have hstep_dir : v4.handle_redirect mem s.host sender msg = if bdir then ok s.host else redirTail qsrc qdst qtos := by
      rw [hpre_eq, hbadq_f]; simp only [Bool.false_eq_true, ↓reduceIte, redirBody, hbon, hbb, hqtos, hs0, hs1, hs2, hs3,
        hd0, hd1, hd2, hd3, hbdir, lift, bind_ok, qsrc, qdst]
    cases bdir with
    | true =>
      exact hkeep0 (fun ha => by
          obtain ⟨qs', qd', _, _, _, hqs', hqd', _, _, _, hnd, _⟩ := ha.2.2.2.2.2.2
          have h1 : qs' = qsrc := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (hqs'.symm.trans hqsrc_w))
          have h2 : qd' = qdst := UScalar.eq_of_val_eq (hqd'.symm.trans hqdst_v); subst h1; subst h2
          rw [← direct4_indep c e4 e6 g4 g6] at hnd; rw [← hbdir_eq] at hnd; cases hnd)
        (by rw [hstep_dir]; rfl) (fun hnoerr =>
        ⟨_, hupdate_ans none q.paths ⟨(fun hacc => by
          exfalso; have hdt := hacc.2.2.1; dsimp only at hdt; rw [hqsrc_w, hqdst_bv] at hdt
          change direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false at hdt
          rw [← hbdir_eq] at hdt; cases hdt), fun _ => Or.inl rfl⟩ hnoerr⟩)
    | false =>
      have hndir0 : direct4 (hostOf c e4 [] [] []) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false := by
        rw [← direct4_indep c e4 e6 g4 g6]; exact hbdir_eq.symm
      obtain ⟨sg4, hsg4, hnh_at⟩ := next_hop4_for_routed_host hinv.cfgEq hinv.addr4 hinv.routes4Take qsrc qdst qtos s.host.now
      have hrok_sg : ∀ g, sg4 = some g → ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some g.bv) :=
        fun g hg => by subst hg; exact ⟨qdst.bv, hsg4⟩
      have hfh_iff := firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed (e6 := e6) (g4 := g4) (g6 := g6)
        hinv.paths hinv.redirUsable hns sg4 (fun hr4 => lpm4_nil_none hr4 hsg4) qsrc qdst qtos (natBytes 4 sender.val)
      change Host.next_hop4_for_at mem s.host qsrc qdst qtos s.host.now = _ at hnh_at
      have hreject_sender : hop4WithStatic c e4 (redirOf s.host) sg4 qsrc qdst qtos ≠ some sender →
          ¬ FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) q.paths kq (natBytes 4 sender.val) →
          v4.handle_redirect mem s.host sender msg = ok s.host →
          ∃ h' act st' owed' sg', RoutedRedirect4Post c e4 e6 r4 r6 g4 g6 s q t w link sender msg h' act st' owed' sg' :=
        fun hne_hop hnofh hrun => hkeep_sg sg4 hrok_sg (fun ha => by
            obtain ⟨qs', qd', _, qt', _, hqs', hqd', hqt', _, _, _, hhp⟩ := ha.2.2.2.2.2.2
            have h1 : qs' = qsrc := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (hqs'.symm.trans hqsrc_w))
            have h2 : qd' = qdst := UScalar.eq_of_val_eq (hqd'.symm.trans hqdst_v)
            have h3 : qt' = qtos := UScalar.eq_of_val_eq (hqt'.symm.trans hqtos_w); subst h1; subst h2; subst h3
            exact hne_hop (hhp hsg4))
          hrun (hdiscard_ans sg4 _ hmean5 ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inr (by
            dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, hdm_src, hsrc_nb, addr4_natBytes sender, UScalar.bv_toNat]
            exact hnofh), rfl⟩)⟩)
      cases hhop : hop4WithStatic c e4 (redirOf s.host) sg4 qsrc qdst qtos with
      | none =>
        exact hreject_sender (by rw [hhop]; simp) (fun found => by obtain ⟨_, hy, _⟩ := hfh_iff.mp found; rw [hhop] at hy; cases hy)
          (by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, redirTail, hnh_at, hhop, bind_ok])
      | some hop =>
        by_cases hne : hop != sender
        · exact hreject_sender (by rw [hhop]; simp [bne_iff_ne.mp hne]) (fun found => by
              obtain ⟨y, hy, hnb⟩ := hfh_iff.mp found; rw [hhop, Option.some.injEq] at hy; subst hy
              exact bne_iff_ne.mp hne (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hnb.symm)))
            (by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, redirTail, hnh_at, hhop, hne, bind_ok])
        · have hhop_eq : hop = sender := by by_contra h; exact hne (bne_iff_ne.mpr h)
          subst hhop_eq
          have hgw_r4_nil : r4 = [] → c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false := by
            intro hr4; have hsg_n := lpm4_nil_none hr4 hsg4; subst hsg_n
            have hhop4 : hop4For c e4 (redirOf s.host) qsrc qdst qtos = some hop := hhop
            unfold hop4For at hhop4; rw [hndir0] at hhop4
            cases hro : redirOf s.host with
            | none =>
              rw [hro] at hhop4; simp only [Bool.false_eq_true, ↓reduceIte] at hhop4
              unfold gatewayHop4 at hhop4; split_ifs at hhop4 with h1 h2; exact ⟨h1, by simpa using h2⟩
            | some q0 =>
              rcases q0 with ⟨rs, rd, rt, rg⟩
              have hset : s.host.redirect4_set = true := by unfold redirOf at hro; split_ifs at hro with hs; exact hs
              exact ⟨(hinv.paths.2.2.2 rs rd rt rg hro).1 hr4, (hinv.redirRouter hset).1 hr4⟩
          let kold : PathKey := redirectPathKey s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos
          let hNoRedir : StackHost R MB := { s.host with redirect4_set := false }
          let repCond : Bool := s.host.redirect4_set &&
            (((s.host.redirect4_src != qsrc) || (s.host.redirect4_dst != qdst)) || (s.host.redirect4_tos != qtos))
          have hstage1_ex : ∃ (i21 : _) (owed1 : _) (backOpt sgOld : Option U32),
              redirStage1 mem s.host qsrc qdst qtos = ok i21 ∧ i21.count = s.host.icmp.count ∧ i21.size = s.host.icmp.size ∧
              Owes mem i21 owed1 ∧ (∀ f ∈ owed1, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0) ∧
              owed1 = (match backOpt with | none => q.owed | some back => q.owed.map (rerouteFrame kold (natBytes 4 back.val))) ∧
              ((repCond = false ∧ backOpt = none) ∨ (repCond = true ∧
                LongestPrefixRoute4 (r4.map toSpecRoute4) s.host.redirect4_dst.bv s.host.now.val (sgOld.map UScalar.bv) ∧
                Host.next_hop4_for_at mem hNoRedir s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos s.host.now = ok backOpt ∧
                backOpt = hop4WithStatic c e4 none sgOld s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos)) := by
            by_cases hrep : repCond = true
            · obtain ⟨sg1, hsg1, hnh1⟩ := next_hop4_for_routed_host (h := hNoRedir)
                hinv.cfgEq hinv.addr4 hinv.routes4Take s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos s.host.now
              change Host.next_hop4_for_at mem hNoRedir _ _ _ _ = ok (hop4WithStatic c e4 none sg1 _ _ _) at hnh1
              have hst1 : redirStage1 mem s.host qsrc qdst qtos = (do
                  let o ← Host.next_hop4_for_at mem hNoRedir s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos s.host.now
                  match o with | none => ok s.host.icmp | some back => icmp.Icmp.reroute4 mem s.host.icmp s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos back) := by
                unfold redirStage1; simp only [show (s.host.redirect4_set && (((s.host.redirect4_src != qsrc) || (s.host.redirect4_dst != qdst)) ||
                  (s.host.redirect4_tos != qtos))) = true from hrep, ↓reduceIte]; rfl
              cases ho1 : hop4WithStatic c e4 none sg1 s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos with
              | none => exact ⟨s.host.icmp, q.owed, none, sg1, by rw [hst1, hnh1, ho1, bind_ok], rfl, rfl, hinv.owed, hinv.owedWire, rfl, Or.inr ⟨hrep, hsg1, ho1 ▸ hnh1, ho1.symm⟩⟩
              | some back =>
                obtain ⟨i21, hr1⟩ := reroute4_spec mem hinv.memLaws s.host.icmp q.owed s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos back hinv.owed hinv.icmpCountHalf
                exact ⟨i21, q.owed.map (rerouteFrame kold (natBytes 4 back.val)), some back, sg1, by rw [hst1, hnh1, ho1, bind_ok]; exact hr1.run,
                  hr1.count_eq, hr1.size_eq, hr1.owes, fun f' hf' => by obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'; exact ⟨by rw [rerouteFrame_bytes]; exact (hinv.owedWire f hf).1, by rw [rerouteFrame_tos]; exact (hinv.owedWire f hf).2⟩,
                  rfl, Or.inr ⟨hrep, hsg1, ho1 ▸ hnh1, ho1.symm⟩⟩
            · exact ⟨s.host.icmp, q.owed, none, none, by unfold redirStage1; simp [show (s.host.redirect4_set && (((s.host.redirect4_src != qsrc) || (s.host.redirect4_dst != qdst)) || (s.host.redirect4_tos != qtos))) = false from Bool.eq_false_iff.mpr hrep],
                rfl, rfl, hinv.owed, hinv.owedWire, rfl, Or.inl ⟨Bool.eq_false_iff.mpr hrep, rfl⟩⟩
          obtain ⟨i21, owed1, backOpt, sgOld, hi21, hc21, hsz21, howes21, hwire21, hoved1_eq, hstage1_ev⟩ := hstage1_ex
          obtain ⟨i22, hr2⟩ := reroute4_spec mem hinv.memLaws i21 owed1 qsrc qdst qtos gw howes21 (by rw [hc21]; exact hinv.icmpCountHalf)
          let h' : StackHost R MB := { s.host with
            last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
            redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos, redirect4_set := true, redirect4_gw := gw }
          let st' : HostPaths := routedRedirectPaths q.paths kq gw
          let owed' : List StackBoundary.Frame := owed1.map (rerouteFrame kq (natBytes 4 gw.val))
          have hp' : RoutedPathsInv c r4 (redirOf h') st' := by
            refine ⟨hinv.paths.1, hinv.paths.2.1, ?_, ?_⟩
            · intro e he; simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at he
              rcases he with rfl | ⟨horig, hv6⟩
              · exact ⟨(fun hc => nomatch hc), (fun _ => Or.inl ⟨qsrc, qdst, qtos, gw, by simp [redirOf, h'], rfl, rfl⟩)⟩
              · exact ⟨(hinv.paths.2.2.1 e horig).1, fun hv4 => by rw [hv6] at hv4; cases hv4⟩
            · intro rs rd rt rg hro; simp only [redirOf, h', ↓reduceIte, Option.some.injEq] at hro
              obtain ⟨rfl, rfl, rfl, rfl⟩ : qsrc = rs ∧ qdst = rd ∧ qtos = rt ∧ gw = rg :=
                ⟨congrArg Prod.fst hro, congrArg (fun x => x.2.1) hro, congrArg (fun x => x.2.2.1) hro, congrArg (fun x => x.2.2.2) hro⟩
              exact ⟨fun hr4 => (hgw_r4_nil hr4).1, routedRedirectPaths_route_hit q.paths kq gw⟩
          have hno_stale' : NoStaleRoute4 (redirOf h') st' := fun e he hv4 => by
            simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at he
            rcases he with rfl | ⟨_, hv6⟩
            · exact ⟨qsrc, qdst, qtos, gw, by simp [redirOf, h'], rfl, rfl⟩
            · rw [hv6] at hv4; cases hv4
          have hinv' : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with paths := st', owed := owed' } :=
            { hinv with
              pmax := hinv.pmax.frame rfl rfl rfl, last4 := fun _ _ hl => by simp [h'] at hl
              last4Redir := fun _ => rfl, redirRouter := fun _ => ⟨fun hr4 => (hgw_r4_nil hr4).2, hgw_nb⟩
              routeCache := ⟨fun _ => rfl, hinv.routeCache.last6_valid⟩, owed := hr2.owes, paths := hp'
              icmpCountHalf := by show i22.count.val + i22.count.val ≤ _; rw [hr2.count_eq, hc21]; exact hinv.icmpCountHalf
              icmpSizeMtu := by show c.mtu.val ≤ i22.size.val; rw [hr2.size_eq, hsz21]; exact hinv.icmpSizeMtu
              icmpSizeMax := by show i22.size.val ≤ 65535; rw [hr2.size_eq, hsz21]; exact hinv.icmpSizeMax
              owedWire := fun f' hf' => by obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'; exact ⟨by rw [rerouteFrame_bytes]; exact (hwire21 f hf).1, by rw [rerouteFrame_tos]; exact (hwire21 f hf).2⟩
              ringFrozen := by show q.ring = i22.count.val; rw [hr2.count_eq, hc21]; exact hinv.ringFrozen }
          have hfh_kq_static : FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 st' s.host.now.val kq (natBytes 4 gw.val) :=
            firstHopWithStatic_of_hop4WithStatic_routed hp' hinv'.redirUsable (Or.inr hno_stale') hsg4
              (by unfold hop4WithStatic; simp [hndir0, redirOf, h', gatewayHop4, hgw_nb])
          have hne_old_of_rep : repCond = true → ¬ (s.host.redirect4_src = qsrc ∧ s.host.redirect4_dst = qdst ∧ s.host.redirect4_tos = qtos) :=
            fun hrt ⟨h1, h2, h3⟩ => by simp only [repCond, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hrt; rcases hrt.2 with (h | h) | h <;> [exact h h1; exact h h2; exact h h3]
          have hhop_old_eq : ∀ (sgO : Option U32), repCond = true →
              hop4WithStatic c e4 (redirOf h') sgO s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos =
                hop4WithStatic c e4 none sgO s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos := fun sgO hrt => by
            have hne' : ¬ (qsrc = s.host.redirect4_src ∧ qdst = s.host.redirect4_dst ∧ qtos = s.host.redirect4_tos) :=
              fun ⟨h1, h2, h3⟩ => hne_old_of_rep hrt ⟨h1.symm, h2.symm, h3.symm⟩
            unfold hop4WithStatic; simp only [redirOf, h', ↓reduceIte, hne']
          have hrerouted_both : ReroutedWithStatic (hostOf c e4 e6 g4 g6) r4 r6 st' s.host.now.val q.owed owed' ∧
              (r4 = [] → Whole.Rerouted (hostOf c e4 e6 g4 g6) st' q.owed owed') := by
            have hmain : ∀ (P : PathKey → List UInt8 → Prop),
                (∀ k0 nh, k0.ipv6 = false → FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 st' s.host.now.val k0 nh → P k0 nh) →
                List.Forall₂ (fun f f' => f'.bytes = f.bytes ∧ f'.tos = f.tos ∧ (f'.nextHop = f.nextHop ∨ P (Whole.frameKey f) f'.nextHop)) q.owed owed' := by
              intro P hP
              let stepF : StackBoundary.Frame → StackBoundary.Frame := fun f =>
                rerouteFrame kq (natBytes 4 gw.val) (backOpt.elim f (fun back => rerouteFrame kold (natBytes 4 back.val) f))
              have hstep12 : ∀ f,
                  (stepF f).bytes = f.bytes ∧ (stepF f).tos = f.tos ∧ ((stepF f).nextHop = f.nextHop ∨ P (Whole.frameKey f) (stepF f).nextHop) := by
                intro f
                rcases Option.eq_none_or_eq_some backOpt with hbo | ⟨back, hbo⟩
                · dsimp only [stepF]; rw [hbo, Option.elim_none]; refine ⟨rerouteFrame_bytes _ _ _, rerouteFrame_tos _ _ _, ?_⟩
                  by_cases hon : OnPath4 f kq
                  · right; rw [rerouteFrame_of _ _ _ hon, frameKey_of_onPath4_routed hon]; exact hP kq _ rfl hfh_kq_static
                  · left; rw [rerouteFrame_of_not _ _ _ hon]
                · dsimp only [stepF]; rw [hbo, Option.elim_some]
                  have ⟨hrt, hsgO, _, hbeq⟩ := hstage1_ev.resolve_left (fun h => by rw [h.2] at hbo; cases hbo)
                  refine ⟨by rw [rerouteFrame_bytes, rerouteFrame_bytes], by rw [rerouteFrame_tos, rerouteFrame_tos], ?_⟩
                  by_cases hon2 : OnPath4 (rerouteFrame kold (natBytes 4 back.val) f) kq
                  · right; have hon2f : OnPath4 f kq := by unfold OnPath4 at hon2 ⊢; rw [rerouteFrame_bytes] at hon2; exact hon2
                    rw [rerouteFrame_of _ _ _ hon2, frameKey_of_onPath4_routed hon2f]; exact hP kq _ rfl hfh_kq_static
                  · rw [rerouteFrame_of_not _ _ _ hon2]
                    by_cases hon1 : OnPath4 f kold
                    · right; rw [rerouteFrame_of _ _ _ hon1, frameKey_of_onPath4_routed hon1]
                      exact hP kold _ rfl (firstHopWithStatic_of_hop4WithStatic_routed hp' hinv'.redirUsable (Or.inr hno_stale') hsgO
                        ((hhop_old_eq sgOld hrt).trans (hbeq.symm.trans hbo)))
                    · left; rw [rerouteFrame_of_not _ _ _ hon1]
              have how : owed' = q.owed.map stepF := by
                rcases Option.eq_none_or_eq_some backOpt with hbo | ⟨back, hbo⟩
                · simp only [owed', hoved1_eq, stepF, hbo, Option.elim_none]
                · simp only [owed', hoved1_eq, stepF, hbo, Option.elim_some, List.map_map]; rfl
              rw [how]; induction q.owed with
              | nil => exact .nil
              | cons f rest ih => exact .cons (hstep12 f) ih
            exact ⟨hmain _ (fun _ _ _ h => h), fun hr4 => by subst hr4; exact hmain _ (fun _ _ hv4 h => firstHop_of_firstHopWithStatic_v4_nil hv4 h)⟩
          have hred_ok : Redirected q.paths (source4 w) kq (natBytes 4 gw.val) st' :=
            RedirectedFields.spec {
              route_set := routedRedirectPaths_route_hit q.paths kq gw
              routes_from := fun e he => by
                simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at he
                rcases he with rfl | ⟨hm, _⟩
                · exact Or.inr rfl
                · exact Or.inl hm
              failed_eq := rfl, paths_eq := rfl, positive_kept := Or.inl rfl }
          have hno_err : ∀ e, ¬ Icmp4HasError d_m.payload e := by
            intro e he; rw [hdm_pay] at he
            have hhl_le_q : v4HeaderLen ((payload4 w).drop 8) ≤ ((payload4 w).drop 8).length := by
              have : ¬ qs.length < qhl.val := fun h => hbadq.2 (decide_eq_true (by simpa [Slice.len_val] using h))
              omega
            cases e with
            | truncated => unfold Icmp4HasError icmpType at he; rw [ht5, hmlen, show icmp4MinLength 5 = 8 by decide] at he; omega
            | badChecksum => exact he.2 hcv
            | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [ht5] at he; simp at he
            | undefinedCode => unfold Icmp4HasError icmp4CodeZeroTypes icmpType at he; rw [ht5] at he; simp at he
            | shortQuote =>
              unfold Icmp4HasError icmpType at he
              simp only [ht5, show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega, ↓reduceIte] at he
              omega
          refine ⟨h', _, st', owed', sg4, {
            run := by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, redirTail, hnh_at, hhop, hne, bind_ok]; rw [hi21, bind_ok, hr2.run, bind_ok]
            route_ok := hrok_sg
            answer := hupdate_ans sg4 st' ⟨fun _ => by rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat]; exact hred_ok,
              fun _ => Or.inr (by rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat]; exact hred_ok)⟩ hno_err
            rerouted_static := hrerouted_both.1
            rerouted_empty_owed := fun hq => by
              have hnil' : owed' = [] := by simp only [owed', hoved1_eq, hq]; cases backOpt <;> rfl
              exact ⟨hnil', by rw [hq, hnil']; exact .nil⟩
            rerouted_empty_r4 := fun hr4 => ⟨lpm4_nil_none hr4 hsg4, hrerouted_both.2 hr4⟩
            inv := hinv', no_stale := fun _ => Or.inr hno_stale'
            outcome := Or.inr ⟨qsrc, qdst, qtos, gw, {
              qsrc_eq := hqsrc_w, qdst_eq := hqdst_v, qtos_eq := hqtos_w, gw_eq := hgw_val
              remote := hndir0, router_legal := hgw_nb
              lookup := ⟨hsg4, hhop.symm, ⟨fun _ => hfh_iff.mpr ⟨hop, hhop, rfl⟩, fun _ => rfl⟩⟩
              sender_firstHop_static := firstHopWithStatic_of_hop4WithStatic_routed hinv.paths hinv.redirUsable hns hsg4 hhop
              host_redir := by simp [redirOf, h'], host_last4 := ⟨rfl, rfl⟩
              host_routes_kept := ⟨rfl, rfl, rfl, rfl⟩, host_pmtu_six_kept := ⟨rfl, rfl, rfl⟩
              paths_eq := rfl, v6_routes_kept := fun k hv6 => routedRedirectPaths_route_v6 rfl hv6
              eviction_and_owed := by
                rcases hstage1_ev with ⟨hrf, hbn⟩ | ⟨hrt, hsgO, hlookO, hbeq⟩
                · refine Or.inl ⟨fun rs rd rt rg hro => ?_, by simp only [owed', hoved1_eq, hbn]; rfl⟩
                  unfold redirOf at hro; split_ifs at hro with hset
                  have heq := Option.some.inj hro
                  obtain ⟨rfl, rfl, rfl, rfl⟩ : s.host.redirect4_src = rs ∧ s.host.redirect4_dst = rd ∧
                      s.host.redirect4_tos = rt ∧ s.host.redirect4_gw = rg :=
                    ⟨congrArg Prod.fst heq, congrArg (fun x => x.2.1) heq, congrArg (fun x => x.2.2.1) heq, congrArg (fun x => x.2.2.2) heq⟩
                  simp only [repCond, hset, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hrf
                  exact ⟨hrf.1.1, hrf.1.2, hrf.2⟩
                · have hset : s.host.redirect4_set = true := (Bool.and_eq_true _ _).mp hrt |>.1
                  have hne_o := hne_old_of_rep hrt
                  refine Or.inr ⟨s.host.redirect4_src, s.host.redirect4_dst, s.host.redirect4_tos, s.host.redirect4_gw, sgOld, backOpt,
                    { prior_redir := by simp [redirOf, hset]
                      distinct_key := hne_o
                      evicted_none := routedRedirectPaths_route_v4_miss rfl (redirectPathKey_ne_of_v4 (fun ⟨h1, h2, h3⟩ => hne_o ⟨h1.symm, h2.symm, h3.symm⟩))
                      longest := hsgO, fallback_lookup := hlookO, fallback_eq := hbeq
                      fallback_some := fun back hbk =>
                        ⟨(firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed hp' hinv'.redirUsable (Or.inr hno_stale') sgOld
                            (fun hr => lpm4_nil_none hr hsgO) _ _ _ _).mpr ⟨back, (hhop_old_eq sgOld hrt).trans (hbeq.symm.trans hbk), rfl⟩,
                         firstHopWithStatic_of_hop4WithStatic_routed hp' hinv'.redirUsable (Or.inr hno_stale') hsgO
                            ((hhop_old_eq sgOld hrt).trans (hbeq.symm.trans hbk))⟩
                      fallback_none := fun hbn htie =>
                        no_firstHopWithStatic_of_hop4WithStatic_none_routed hp' hinv'.redirUsable (Or.inr hno_stale') htie hsgO
                          ((hhop_old_eq sgOld hrt).trans (hbeq.symm.trans hbn)) },
                    by simp only [owed', hoved1_eq, kold]; rfl⟩ }⟩
            limit_last := rfl, now_kept := rfl }⟩

/-- Empty-route (`r4 = []`) projection recovering `V4RedirectNativePost`,
`IpNativeEvolvedInv`, and `Whole.Rerouted` verbatim from `RoutedRedirect4Post`. -/
theorem RoutedRedirect4Post.toNative_of_empty_r4 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB}
    {q : Whole.State} {t : Nat} {w : List UInt8} {link : StackBoundary.LinkCast} {sender : U32}
    {msg : Slice U8} {h' : StackHost R MB} {act : Icmp4Action} {st' : HostPaths}
    {owed' : List StackBoundary.Frame} {sgQuoted : Option U32}
    (post : RoutedRedirect4Post c e4 e6 [] r6 g4 g6 s q t w link sender msg h' act st' owed' sgQuoted) :
    sgQuoted = none ∧ V4RedirectNativePost c e4 e6 [] r6 g4 g6 s q t w link sender msg h' act st' owed' none := by
  obtain ⟨hsg, hrer⟩ := post.rerouted_empty_r4 rfl; subst hsg
  exact ⟨rfl, {
    run := post.run, route_ok := post.route_ok, answer := post.answer, rerouted := hrer,
    inv := post.inv.toNative_of_empty_r4, no_stale := post.no_stale, limit_last := post.limit_last, now_kept := post.now_kept }⟩

end RoutedV4Redirect

#print axioms routedRedirectPaths_route_hit
#print axioms routedRedirectPaths_route_v4_miss
#print axioms routedRedirectPaths_route_v6
#print axioms native_v4_handle_redirect_routed
#print axioms RoutedRedirect4Post.toNative_of_empty_r4

end StackGlue.Poll
