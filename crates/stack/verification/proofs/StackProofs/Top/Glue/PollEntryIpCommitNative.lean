import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEntryIpConfiguredState
import StackProofs.Top.Glue.PollNativeIpAdmissionView
import IpLayer.Top.Form.Commit
import StackProofs.Top.Glue.PollNativeIpAdmissionConfigure
import IpLayer.Lemmas.Reconfig.Inv

/-! A native configuration is one change of the RFC model: the Redirect that stands, the
IPv6 addresses kept, and the messages still owed are those `IpCommit` works out. It holds
with `any_ip` on or off. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerSix
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `v4::on_arrival_net` is `onNetwork4` of the host's addresses. -/
private theorem on_arrival_net_loop_run (len : Usize) (gw : U32) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (hit : Bool), len.val - k.val ≤ n →
      v4.on_arrival_net_loop len gw s k hit ⦃ b =>
        b = (hit || onNetwork4 ((s.val.take len.val).drop k.val) gw) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hit hk
    rw [v4.on_arrival_net_loop]
    have hge : ¬ (k < len) := by scalar_tac
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hge, hnil, onNetwork4]
  | succ n ih =>
    intro k hit hk
    rw [v4.on_arrival_net_loop]
    cases hit with
    | true => simp [WP.spec_ok]
    | false =>
      by_cases hlt : k < len
      · simp only [hlt, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
        have hklt : k.val < s.length := by scalar_tac
        have hkl : k.val < (s.val.take len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
        have hdrop : (s.val.take len.val).drop k.val =
            s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
          rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
        step with Slice.index_usize_spec s k hklt as ⟨e, he⟩
        step with mask4_spec e.«prefix» as ⟨m, hm⟩
        simp only [lift, bind_ok]
        have same : ((e.address &&& m) = (gw &&& m)) ↔
            (e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val) := by
          constructor
          · intro h; rw [← hm]; exact congrArg UScalar.bv h
          · intro h
            exact UScalar.eq_of_val_eq (by
              show (e.address &&& m).bv.toNat = (gw &&& m).bv.toNat
              simpa [UScalar.bv_and, hm] using congrArg BitVec.toNat h)
        let here : Bool := decide ((e.address.bv &&& maskOf e.«prefix».val) =
          (gw.bv &&& maskOf e.«prefix».val))
        have chosen : (if (e.address &&& m) = (gw &&& m) then ok true else ok false) = ok here := by
          by_cases h1 : (e.address &&& m) = (gw &&& m)
          · simp [h1, here, same.mp h1]
          · simp [h1, here, mt same.mpr h1]
        rw [chosen, bind_ok]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 here (by omega))
        intro b hb
        rw [hb, hdrop, onNetwork4, onNetwork4, List.any_cons, ← he, hat1]
        simp [here]
      · have hnil : (s.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hlt, hnil, onNetwork4]

private theorem on_arrival_net_run (host : StackDifftest.StackHost R MB) (fits : host.v4_len.val ≤ 4)
    (gw : U32) : v4.on_arrival_net (ipMem R MB) host gw =
      ok (onNetwork4 (host.v4.val.take host.v4_len.val) gw) := by
  unfold v4.on_arrival_net
  obtain ⟨b, run, meaning⟩ := Library.ok_of_spec (on_arrival_net_loop_run host.v4_len gw host.v4.to_slice
    (by simpa [Array.to_slice, Slice.length] using fits) host.v4_len.val 0#usize false (by simp))
  have read : (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 =
    ok host.v4.to_slice := rfl
  rw [read, bind_ok, run, meaning]
  simp

/-- The change one accepted native configuration makes. -/
def commitOf (before out : stackOn! lm R MB) : IpCommit where
  gateway4 := liveGateway4 out.ip
  gateway6 := liveGateway6 out.ip
  addrs4 := liveAddrs4 out.ip
  addrs6 := liveAddresses6 out.ip
  routes4 := liveRoutes4 out.ip
  routes6 := liveRoutes6 out.ip
  six := ⟨configuredOf out.ip.host.six, (liveAddrs6 out.ip).map cidr6Of,
    routerOf out.ip.host.six.gateway, routerOf out.ip.host.six.router⟩
  room := min 4 out.ip.host.address_limits.2.val
  learned := redirOf before.ip.host
  router4 := before.ip.host.redirect4_router
  now := before.last_now
  stored := before.ip.host.now

/-- What an accepted native configuration adds to IP's log: IP's clock reaches the time of the call, which ages the
learned path MTUs, and then the change. -/
def commitEvents (before out : stackOn! lm R MB) (keep4 : Nat → Bool) (keep6 : PathEntry → Bool) : List IpEvolvedEv :=
  [.normal (.age (clocked before).ip.host.now.val keep4 keep6), .commit (commitOf (clocked before) out)]

/-- The IPv4 router and addresses an IP state has, and its routes in the order tried. -/
def routing4Of (ip : StackDriven.IpState R MB) : IpRouting4 :=
  ⟨liveGateway4 ip, liveAddrs4 ip, triedRoutes4 ip⟩

/-- The routes just set are tried from the first default route on. -/
theorem IpConfiguredPostCommit.tried {before out : stackOn! lm R MB} {addrs6 : Array Cidr6 8#usize} {len6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} {floor : Nat} (post : IpConfiguredPostCommit before addrs6 len6 routing out floor) :
    triedOrder (·.prefix_len) 0 (commitOf before out).routes4 = triedRoutes4 out.ip ∧
      triedOrder (·.prefix_len) 0 (commitOf before out).routes6 = triedRoutes6 out.ip := by
  unfold triedRoutes4 triedRoutes6
  rw [post.defaultsEq.1, post.defaultsEq.2]
  exact ⟨rfl, rfl⟩

/-- The host after the call reads as the change says. -/
private theorem commitOf_view {before out : stackOn! lm R MB} {addrs6 : Array Cidr6 8#usize} {len6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} {floor : Nat} {base : Config}
    (post : IpConfiguredPostCommit before addrs6 len6 routing out floor)
    (config : before.ip.host.config = { base with
      gateway4 := before.ip.host.config.gateway4, gateway6 := before.ip.host.config.gateway6 }) :
    ipAdmissionView out.ip.host = (commitOf before out).view base (redirOf out.ip.host) := by
  have returned := post.configEq
  rw [config] at returned
  show (⟨out.ip.host.config, _, _, _, _, out.ip.host.default4.val, out.ip.host.default6.val, _,
    out.ip.host.redirect4_router, out.ip.host.now⟩ : IpAdmissionView) = _
  rw [returned, ← post.gateway4Eq, ← post.gateway6Eq, post.defaultsEq.1, post.defaultsEq.2, post.redirectRouter,
    post.aux.stable.now]
  rfl

/-- Off the link the first hop is the router that the routes give. -/
private theorem hop_remote {routing : IpRouting4} {base : Config} {view : IpAdmissionView} {now : U64}
    {source destination : U32} {tos : U8}
    (config : view.config = { base with gateway4 := routing.gateway4, gateway6 := view.config.gateway6 })
    (addresses : view.addresses4 = routing.addrs4) (table : view.tried4 = triedOrder (·.prefix_len) 0 routing.routes4)
    (off : (view.takes4 source && takenDirect4 view.addresses4 source destination ||
      direct4 (hostOf view.config view.addresses4 ⟨[], []⟩ [] []) (natBytes 4 source.val)
        (natBytes 4 destination.val)) = false) :
    routing.hop base now view.stored source destination tos =
      staticOrDefault4 view.config view.addresses4 (selectRoute4 view.tried4 destination now) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := view
  dsimp only [IpAdmissionView.tried4] at config addresses table
  subst addresses
  unfold IpAdmissionView.takes4 IpAdmissionView.tried4 at off
  dsimp only [IpAdmissionView.tried4] at off ⊢
  rw [table, config] at off ⊢
  obtain ⟨far, remote⟩ := Bool.or_eq_false_iff.mp off
  exact IpAdmissionView.nextHop4_remote rfl far remote

/-- The Redirect in force after the native call is the one the change works out. -/
theorem commit_redirect_native {before out : stackOn! lm R MB}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize} {addrs6 : Array Cidr6 8#usize} {len6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} {floor : Nat} {base : Config}
    (stages : NativeStackConfigureStages before addrs4 len4 addrs6 len6 routing out)
    (bounds : IpLiveBounds before.ip floor)
    (post : IpConfiguredPostCommit before addrs6 len6 routing out floor)
    (config : before.ip.host.config = { base with
      gateway4 := before.ip.host.config.gateway4, gateway6 := before.ip.host.config.gateway6 })
    (held : before.ip.host.redirect4_set = true →
      RoutedRedirect before.ip.host.config (liveAddrs4 before.ip) (triedRoutes4 before.ip) before.ip.host.redirect4_src
        before.ip.host.redirect4_dst before.ip.host.redirect4_gw before.ip.host.redirect4_router) :
    redirOf out.ip.host = (commitOf before out).redirect base (routing4Of before.ip) := by
  have view := commitOf_view post config
  refine Option.ext fun ⟨source, destination, tos, gateway⟩ => ?_
  rw [IpCommit.redirect, Option.filter_eq_some_iff, redirOf_some, stages.returned_redirect_of_original_iff]
  refine and_congr (redirOf_some _).symm Iff.rfl |>.trans (and_congr_right fun was => ?_)
  obtain ⟨set, rfl, rfl, rfl, rfl⟩ := (redirOf_some _).mp was
  have reads := ipAdmissionView_reads ({ before.ip.host with redirect4_set := false } : StackDifftest.StackHost R MB)
    bounds.v4Len bounds.v6Len
  have first := hop_remote (routing := routing4Of before.ip) (base := base) (view := ipAdmissionView before.ip.host)
    (now := before.last_now) (source := before.ip.host.redirect4_src) (destination := before.ip.host.redirect4_dst)
    (tos := before.ip.host.redirect4_tos) config rfl (triedOrder_again _ _).symm
    (Bool.or_eq_false_iff.mpr ⟨(congrArg _ (held set).far).trans (Bool.and_false _), (held set).remote⟩)
  have second := hop_remote (routing := ⟨liveGateway4 out.ip, liveAddrs4 out.ip, liveRoutes4 out.ip⟩) (base := base)
    (view := ipAdmissionView out.ip.host) (now := before.last_now) (source := before.ip.host.redirect4_src)
    (destination := before.ip.host.redirect4_dst) (tos := before.ip.host.redirect4_tos)
    (by rw [view]; rfl) rfl post.tried.1.symm
  have clock : (ipAdmissionView out.ip.host).stored = before.ip.host.now := post.aux.stable.now
  have sends (source : U32) : ((commitOf before out).view base none).sends4 source =
      (ipAdmissionView out.ip.host).sends4 source := by rw [view]; rfl
  have direct : (commitOf before out).direct base before.ip.host.redirect4_src before.ip.host.redirect4_dst = _ :=
    (congrArg (fun view : IpAdmissionView => view.takes4 before.ip.host.redirect4_src &&
      takenDirect4 view.addresses4 before.ip.host.redirect4_src before.ip.host.redirect4_dst ||
      direct4 (hostOf view.config view.addresses4 ⟨[], []⟩ [] []) (natBytes 4 before.ip.host.redirect4_src.val)
        (natBytes 4 before.ip.host.redirect4_dst.val)) view).symm
  rw [clock] at second
  rw [routes4_by_run (reads.route4_run _ _), stages.written_sends4 bounds.v6Len, stages.written_sends4 bounds.v6Len,
    on_arrival_net_run _ (stages.written_fits4 bounds.v6Len), stages.written_addresses4,
    stages.written_broadcast_hop4 bounds.v6Len, stages.written_routes4_by bounds.v6Len,
    stages.written_direct4 bounds.v6Len]
  simp only [IpCommit.stands, sends, direct, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, ok.injEq]
  constructor
  · rintro ⟨was, sends, near, narrow, another, after, off⟩
    exact ⟨⟨⟨⟨⟨sends, near⟩, narrow⟩, another⟩, off⟩, first.trans was, (second off).trans after⟩
  · rintro ⟨⟨⟨⟨⟨sends, near⟩, narrow⟩, another⟩, off⟩, was, after⟩
    exact ⟨first.symm.trans was, sends, near, narrow, another, (second off).symm.trans after, off⟩

private theorem zip_marks {α : Type} (f g : α → Bool) :
    ∀ l : List α, l.zip ((l.map f).zip (l.map g)) = l.map fun a => (a, f a, g a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_marks f g l]

/-- The state's reading of an IPv6 address is the native table's. -/
theorem sixFlags_reported {q : Whole.Six} {six : Configured6} (same : q.configured = configuredOf six)
    (address : U128) : sixFlags q (natBytes 16 address.val) = reportedSix six address := by
  have fits (a : U128) : a.val < 256 ^ 16 := by have := u128_lt a; norm_num at *; omega
  have key (places : List (Cidr6 × Bool × Bool)) :
      ((places.map fun e => (⟨cidr6Of e.1, e.2.1, e.2.2⟩ : Whole.SixEntry)).find?
        fun entry => decide (entry.cidr.1 = natBytes 16 address.val)) =
      (places.find? fun place => decide (place.1.address = address)).map
        fun e => (⟨cidr6Of e.1, e.2.1, e.2.2⟩ : Whole.SixEntry) := by
    rw [List.find?_map]
    congr 1
    refine List.find?_congr fun e _ => ?_
    refine decide_eq_decide.mpr ⟨fun h => UScalar.eq_of_val_eq
      (natBytes_inj 16 _ _ (fits _) (fits _) h), fun h => ?_⟩
    show natBytes 16 e.1.address.val = _
    rw [h]
  unfold sixFlags reportedSix
  rw [same, configuredOf, key]
  cases (placesOf six).find? _ <;> rfl

/-- The native change fits the state before it. `paths` and the two clauses on the IPv6
table are those every configured state keeps. -/
theorem commit_fits_native {before out : stackOn! lm R MB}
    {addrs6 : Array Cidr6 8#usize} {len6 : Usize} {routing : fictionet_layer_ip.given.Routing} {floor : Nat}
    {c : Config} {q : Whole.State}
    (post : IpConfiguredPostCommit before addrs6 len6 routing out floor)
    (paths : RoutedPaths c (redirOf before.ip.host) before.ip.host.redirect4_router q.paths)
    (configured : q.six.configured = configuredOf before.ip.host.six)
    (router : q.six.router = routerOf before.ip.host.six.router)
    (clock : q.aged = before.ip.host.now.val) :
    (commitOf before out).Fits c.gateway4 q where
  held := rfl
  networks := configuredOf_cidrs out.ip.host.six
  held_assigned := by
    show (liveAddrs6 out.ip).map cidr6Of = _
    have valid : (assignedFrom out.ip.host.six 0).filter addsSix = assignedFrom out.ip.host.six 0 := by
      refine List.filter_eq_self.mpr fun e inside => ?_
      have ok := post.sixValid e (IpLayerReconfig.mem_assignedFrom inside)
      exact decide_eq_true ok
    rw [post.addrs6Eq, installedSix, valid, List.map_take]
    congr 1
    exact (IpLayerReconfig.assigned_configuredOf out.ip.host.six _ rfl).symm
  flags := by
    intro entry inside
    have places : placesOf out.ip.host.six =
        (out.ip.host.six.addresses.val.take out.ip.host.six.len.val).map fun e =>
          (e, (reportedSix before.ip.host.six e.address).1, (reportedSix before.ip.host.six e.address).2) := by
      unfold placesOf
      rw [post.sixAssigned, post.sixDeprecated, ← post.sixAddrsEq]
      exact zip_marks _ _ _
    have inside' : entry ∈ configuredOf out.ip.host.six := inside
    unfold configuredOf at inside'
    rw [places, List.map_map] at inside'
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp inside'
    show ((reportedSix before.ip.host.six e.address).1, (reportedSix before.ip.host.six e.address).2) =
      sixFlags q.six (natBytes 16 e.address.val)
    rw [sixFlags_reported configured]
  router := by
    rw [router]
    exact congrArg routerOf post.aux.sixRouterEq
  default := by
    show Whole.Six.defaultRouter _ = routerOf (liveGateway6 out.ip)
    rw [post.gateway6Eq]
    unfold Whole.Six.defaultRouter gatewayOf
    by_cases none : out.ip.host.six.gateway = 0#u128 <;> simp [commitOf, none, routerOf]
  clock := clock.symm
  inForce := fun rs rd rt rg known => paths.inForce rs rd rt rg known
  named := by
    intro entry inside v4
    rcases paths.entries4 entry inside v4 with ⟨rs, rd, rt, rg, known, key, gateway, instead⟩ | ⟨_, gateway, _⟩
    · left
      have known' : (commitOf before out).learned = some (rs, rd, rt, rg) := known
      rw [known']
      simp only [redirectRoutes, Option.map_some, Option.toList_some, List.mem_singleton]
      cases entry
      simp only at key gateway instead
      rw [key, gateway, instead]
      rfl
    · exact .inr gateway

/-- The whole native configuration: the Redirect, the fit, and the messages owed after it
are the change's, read on the state `q` whose messages the ring held before. -/
theorem commit_native {before out : stackOn! lm R MB}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize} {addrs6 : Array Cidr6 8#usize} {len6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} {floor : Nat} {base c : Config} {q : Whole.State}
    (stages : NativeStackConfigureStages before addrs4 len4 addrs6 len6 routing out)
    (bounds : IpLiveBounds before.ip floor)
    (config : before.ip.host.config = { base with
      gateway4 := before.ip.host.config.gateway4, gateway6 := before.ip.host.config.gateway6 })
    (held : before.ip.host.redirect4_set = true →
      RoutedRedirect before.ip.host.config (liveAddrs4 before.ip) (triedRoutes4 before.ip) before.ip.host.redirect4_src
        before.ip.host.redirect4_dst before.ip.host.redirect4_gw before.ip.host.redirect4_router)
    (owed : Owes (ipMem R MB) before.ip.host.icmp q.owed)
    (paths : RoutedPaths c (redirOf before.ip.host) before.ip.host.redirect4_router q.paths)
    (configured : q.six.configured = configuredOf before.ip.host.six)
    (router : q.six.router = routerOf before.ip.host.six.router)
    (clock : q.aged = before.ip.host.now.val) :
    let change := commitOf before out
    IpConfiguredPostCommit before addrs6 len6 routing out floor ∧
    change.Fits c.gateway4 q ∧
    redirOf out.ip.host = change.redirect base (routing4Of before.ip) ∧
    ipAdmissionView out.ip.host = change.view base (change.redirect base (routing4Of before.ip)) ∧
    Owes (ipMem R MB) out.ip.host.icmp (change.state base (routing4Of before.ip) q).owed := by
  intro change
  have post := (stack_configure_post_commit_native stages bounds owed).1
  have redirect := commit_redirect_native stages bounds post config held
  have view : ipAdmissionView out.ip.host = change.view base (change.redirect base (routing4Of before.ip)) := by
    rw [← redirect]
    exact commitOf_view post config
  obtain ⟨_, _, _, _, _, _, _, _, left⟩ := stack_configure_admission bounds.memLaws bounds.v6Len
    (q.owed.map fun frame => ((), frame)) (by simpa [Function.comp_def] using owed)
    bounds.icmpCountHalf stages
  refine ⟨post, commit_fits_native post paths configured router clock, redirect, view, ?_⟩
  rw [IpAdmissionView.survivors_frames, view, List.map_map] at left
  show Owes (ipMem R MB) out.ip.host.icmp (q.owed.filterMap
    ((change.view base (change.redirect base (routing4Of before.ip))).recheckBoth
      (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now)))
  simpa [Function.comp_def] using left

#print axioms commit_redirect_native
#print axioms sixFlags_reported
#print axioms commit_fits_native
#print axioms commit_native

end StackGlue.Poll
