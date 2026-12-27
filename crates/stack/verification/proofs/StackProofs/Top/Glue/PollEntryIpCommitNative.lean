import StackProofs.Top.Glue.PollEntryIpConfiguredState
import StackProofs.Top.Glue.PollNativeIpAdmissionView
import IpLayer.Top.Form.Commit
import StackProofs.Top.Glue.PollNativeConfigureRedirect
import StackProofs.Top.Glue.PollNativeIpAdmissionConfigure
import IpLayer.Lemmas.Reconfig.Inv
import StackProofs.Top.Glue.PollNativeConfigureGateway
import IpLayer.Lemmas.Host.IsDirect4

/-! A native configuration is one change of the RFC model: the Redirect that stands, the
IPv6 addresses kept, and the messages still owed are those `IpCommit` works out. It holds
with `any_ip` on or off. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerSix
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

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
def commitOf (before out : Stack R MB) : IpCommit where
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
  now := before.last_now
  stored := before.ip.host.now

/-- The IPv4 router and addresses an IP state has, and its routes in the order tried. -/
def routing4Of (ip : StackDriven.IpState R MB) : IpRouting4 :=
  ⟨liveGateway4 ip, liveAddrs4 ip, triedRoutes4 ip⟩

private def fourOf (host : StackDifftest.StackHost R MB) :=
  ({ host.config with gateway6 := 0#u128 }, host.v4, host.v4_len, host.routes4, host.routes4_len,
    host.default4, host.now)

/-- The Redirect in force after the native call is the one the change works out. -/
theorem commit_redirect_native {before out : Stack R MB}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize} {addrs6 : Array Cidr6 8#usize} {len6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} {floor : Nat} {base : Config}
    (stages : NativeStackConfigureStages before addrs4 len4 addrs6 len6 routing out)
    (bounds : IpLiveBounds before.ip floor)
    (post : IpConfiguredPostCommit before addrs6 len6 routing out floor)
    (config : before.ip.host.config = { base with
      gateway4 := before.ip.host.config.gateway4, gateway6 := before.ip.host.config.gateway6 }) :
    redirOf out.ip.host = (commitOf before out).redirect base (routing4Of before.ip) := by
  -- before the change
  have took := native_configure_take_redirect4_readback
    (before := before) (after := { before with ip := { before.ip with host := stages.hostTaken } })
    stages.takeRedirect
  have learned : stages.redirect = (redirOf before.ip.host).map fun r =>
      ⟨r.1, r.2.1, r.2.2.1, r.2.2.2,
        (routing4Of before.ip).hop base before.last_now before.ip.host.now r.1 r.2.1 r.2.2.1⟩ := by
    rcases took with ⟨off, none, _⟩ | ⟨on, same, router, routed, some'⟩
    · rw [none]; simp [redirOf, off]
    · have same' : stages.hostTaken = { before.ip.host with redirect4_set := false } := same
      have reads := ipAdmissionView_reads ({ before.ip.host with redirect4_set := false } :
        StackDifftest.StackHost R MB) bounds.v4Len bounds.v6Len
      have hop := reads.next_hop4_run before.ip.host.redirect4_src before.ip.host.redirect4_dst
        before.ip.host.redirect4_tos before.last_now
      have routed' : Host.next_hop4_for_at (ipMem R MB) stages.hostTaken before.ip.host.redirect4_src
        before.ip.host.redirect4_dst before.ip.host.redirect4_tos before.last_now = ok router := routed
      rw [same'] at routed'
      have value := Result.ok_injective (routed'.symm.trans hop)
      have first : router = (routing4Of before.ip).hop base before.last_now before.ip.host.now
          before.ip.host.redirect4_src before.ip.host.redirect4_dst before.ip.host.redirect4_tos := by
        rw [value]
        show IpAdmissionView.nextHop4 ⟨before.ip.host.config, _, _, _, _, _, _, _, _⟩ _ _ _ _ = _
        rw [config]
        simp only [IpRouting4.hop, routing4Of, triedRoutes4, IpAdmissionView.nextHop4, IpAdmissionView.takes4,
          IpAdmissionView.tried4, triedOrder_again]
        rfl
      rw [some', first]
      simp [redirOf, on]
  -- after the change
  have four : fourOf stages.written = fourOf out.ip.host := by
    have kept := keep_redirect4_host_readback stages.keepWritten
    have k1 : fourOf stages.gw.kept = fourOf stages.written := by
      rcases kept with same | ⟨_, _, _, _, _, _, _, same⟩ <;>
        (have e := congrArg fourOf same; exact e)
    have k2 : fourOf stages.gatewaySet.host = fourOf stages.gw.kept := by
      have e := congrArg fourOf (native_revalidate_owed_host_frame
        (before := { before with ip := { before.ip with host := stages.gw.kept } })
        (after := { before with ip := { before.ip with host := stages.gatewaySet.host } }) stages.recheckKept)
      exact e
    have k3 : fourOf stages.configuredV6.host = fourOf stages.gatewaySet.host := by
      have e := congrArg (fun ip : StackDriven.IpState R MB => fourOf ip.host)
        (IpLayerDropTo.native_configure6_field_frame (ipMem R MB) before.last_now stages.valid6
          routing.gateway6 stages.configure6)
      exact e
    rw [stages.returned_layers.2.1, k3, k2, k1]
  simp only [fourOf, Prod.mk.injEq] at four
  obtain ⟨configSame, v4Same, lenSame, tableSame, countSame, firstSame, nowSame⟩ := four
  rw [post.defaultsEq.1] at firstSame
  have outConfig : out.ip.host.config = { base with
      gateway4 := liveGateway4 out.ip, gateway6 := liveGateway6 out.ip } := by
    have returned := post.configEq
    rw [config] at returned
    rw [returned, post.gateway4Eq, post.gateway6Eq]
  have nowOut : out.ip.host.now = before.ip.host.now := post.aux.stable.now
  have addrsSame : stages.written.v4.val.take stages.written.v4_len.val =
      liveAddrs4 out.ip := by rw [v4Same, lenSame]; rfl
  have routesSame : stages.written.routes4.val.take stages.written.routes4_len.val =
      liveRoutes4 out.ip := by rw [tableSame, countSame]; rfl
  have fits4 : stages.written.v4_len.val ≤ 4 := by rw [lenSame]; exact post.bounds.v4Len
  have off : redirOf stages.written = none := by
    obtain ⟨_, _, same⟩ := native_configured_readback stages.configureIp
    have e := congrArg (fun ip : StackDriven.IpState R MB => redirOf ip.host) same
    rw [stages.written_eq]
    exact e
  have middleConfig : stages.written.config = { base with
      gateway4 := liveGateway4 out.ip, gateway6 := stages.written.config.gateway6 } := by
    have e := congrArg (fun c : Config => { c with gateway6 := stages.written.config.gateway6 }) configSame
    rw [outConfig] at e
    exact e
  -- reads of the configured host, whatever its IPv6 side is
  let view : IpAdmissionView :=
    { ipAdmissionView stages.written with addresses6 := ⟨[], []⟩, routes6 := [] }
  have v6Fits : stages.written.v6_len.val ≤ 4 := by
    have host4 := stages.recheck4_host
    have kept := keep_redirect4_host_readback stages.keepWritten
    have e : stages.gw.kept.v6_len = stages.written.v6_len := by
      rcases kept with same | ⟨_, _, _, _, _, _, _, same⟩ <;>
        (have e := congrArg Host.v6_len same; exact e)
    rw [← e, host4.2.1]; exact bounds.v6Len
  have reads := ipAdmissionView_reads stages.written fits4 v6Fits
  have sends (source : U32) : Host.sends_from4 (ipMem R MB) stages.written source =
      ok (((commitOf before out).view base none).sends4 source) := by
    rw [reads.sends4_run source]
    congr 1
    show (_ || ((stages.written.config.any_ip && _ && _) && _)) = _
    simp only [IpAdmissionView.sends4, IpAdmissionView.takes4, IpAdmissionView.holds4,
      ipAdmissionView, commitOf, IpCommit.view, addrsSame, routesSame, firstSame]
    rw [middleConfig, nowSame, nowOut]
    rfl
  have hop (source destination : U32) (tos : U8) :
      Host.next_hop4_for_at (ipMem R MB) stages.written source destination tos before.last_now =
        ok ((⟨liveGateway4 out.ip, liveAddrs4 out.ip, liveRoutes4 out.ip⟩ : IpRouting4).hop base
          before.last_now before.ip.host.now source destination tos) := by
    rw [reads.next_hop4_run source destination tos before.last_now]
    congr 1
    show IpAdmissionView.nextHop4 ⟨stages.written.config,
      stages.written.v4.val.take stages.written.v4_len.val, ⟨[], []⟩,
      stages.written.routes4.val.take stages.written.routes4_len.val, [],
      stages.written.default4.val, stages.written.default6.val, redirOf stages.written, stages.written.now⟩ _ _ _ _ = _
    rw [off, addrsSame, routesSame, firstSame, middleConfig, nowSame, nowOut]
    rfl
  have near (gateway : U32) : v4.on_arrival_net (ipMem R MB) stages.written gateway =
      ok (onNetwork4 (liveAddrs4 out.ip) gateway) := by
    rw [on_arrival_net_run _ fits4, addrsSame]
  have wide (gateway : U32) : v4.broadcast_hop4 (ipMem R MB) stages.written gateway =
      ok (bcastHop4 (liveAddrs4 out.ip) gateway) := by
    obtain ⟨answer, run, meaning⟩ := Library.ok_of_spec (broadcast_hop4_spec (ipMem R MB)
      stages.written stages.written.v4.to_slice rfl
      (by simpa [Array.to_slice, Slice.length] using fits4) gateway)
    rw [run, meaning, Array.val_to_slice, addrsSame]
  have direct (source destination : U32) :
      Host.is_direct4 (ipMem R MB) stages.written source destination =
        ok ((commitOf before out).direct base source destination) := by
    obtain ⟨_, ran, meaning⟩ := Library.ok_of_spec (is_direct4_taken_spec (ipMem R MB)
      stages.written ⟨[], []⟩ [] [] stages.written.v4.to_slice rfl
      (by simpa [Array.to_slice, Slice.length] using fits4) source destination
      (reads.takes4_run source))
    rw [ran, meaning, Bool.or_comm]
    congr 1
    unfold IpCommit.direct
    congr 1
    · congr 1
      · simp only [IpAdmissionView.takes4,
          ipAdmissionView, commitOf, IpCommit.view, addrsSame, routesSame, firstSame]
        rw [middleConfig, nowSame, nowOut]
        rfl
      · rw [Array.val_to_slice, addrsSame]
        rfl
    · rw [Array.val_to_slice, addrsSame, middleConfig]
      rfl
  -- the two are the same option
  refine Option.ext fun r => ?_
  obtain ⟨source, destination, tos, gateway⟩ := r
  have native := stages.returned_redirect_iff source destination tos gateway
  have isKey : redirOf out.ip.host = some (source, destination, tos, gateway) ↔
      out.ip.host.redirect4_set = true ∧ out.ip.host.redirect4_src = source ∧
      out.ip.host.redirect4_dst = destination ∧ out.ip.host.redirect4_tos = tos ∧
      out.ip.host.redirect4_gw = gateway := by
    unfold redirOf
    cases out.ip.host.redirect4_set <;> simp
  rw [isKey, native, IpCommit.redirect, Option.filter_eq_some_iff]
  simp only [learned, sends, near, wide, hop, direct, ok.injEq, IpCommit.stands, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨hop, known, held, onNet, narrow, another, same, notDirect⟩
    obtain ⟨r, was, key⟩ := Option.map_eq_some_iff.mp known
    simp only [Redirect4.mk.injEq] at key
    obtain ⟨rfl, rfl, rfl, rfl, first⟩ := key
    exact ⟨was, ⟨⟨⟨⟨⟨held, onNet⟩, narrow⟩, another⟩, notDirect⟩,
      (congrArg Option.isSome first).trans rfl⟩,
      first.trans same.symm⟩
  · rintro ⟨was, ⟨⟨⟨⟨⟨held, onNet⟩, narrow⟩, another⟩, notDirect⟩, isSome⟩, same⟩
    obtain ⟨hop, first⟩ := Option.isSome_iff_exists.mp isSome
    have was' : redirOf before.ip.host = some (source, destination, tos, gateway) := was
    exact ⟨hop, by
        rw [was']
        exact congrArg (fun h => some (⟨source, destination, tos, gateway, h⟩ : Redirect4)) first,
      held, onNet, narrow, another,
      same.symm.trans first, notDirect⟩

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
theorem commit_fits_native {before out : Stack R MB}
    {addrs6 : Array Cidr6 8#usize} {len6 : Usize} {routing : fictionet_layer_ip.given.Routing} {floor : Nat}
    {c : Config} {q : Whole.State}
    (post : IpConfiguredPostCommit before addrs6 len6 routing out floor)
    (paths : RoutedPaths c (redirOf before.ip.host) q.paths)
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
    rcases paths.entries4 entry inside v4 with ⟨rs, rd, rt, rg, known, key, gateway⟩ | ⟨_, gateway⟩
    · left
      have known' : (commitOf before out).learned = some (rs, rd, rt, rg) := known
      rw [known']
      simp only [redirectRoutes, Option.map_some, Option.toList_some, List.mem_singleton]
      cases entry
      simp only at key gateway
      rw [key, gateway]
    · exact .inr gateway

/-- The routes just set are tried from the first default route on. -/
theorem IpConfiguredPostCommit.tried {before out : Stack R MB} {addrs6 : Array Cidr6 8#usize} {len6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} {floor : Nat} (post : IpConfiguredPostCommit before addrs6 len6 routing out floor) :
    triedOrder (·.prefix_len) 0 (commitOf before out).routes4 = triedRoutes4 out.ip ∧
      triedOrder (·.prefix_len) 0 (commitOf before out).routes6 = triedRoutes6 out.ip := by
  unfold triedRoutes4 triedRoutes6
  rw [post.defaultsEq.1, post.defaultsEq.2]
  exact ⟨rfl, rfl⟩

/-- The whole native configuration: the Redirect, the fit, and the messages owed after it
are the change's, read on the state `q` whose messages the ring held before. -/
theorem commit_native {before out : Stack R MB}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize} {addrs6 : Array Cidr6 8#usize} {len6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} {floor : Nat} {base c : Config} {q : Whole.State}
    (run : Stack.configure before addrs4 len4 addrs6 len6 routing = ok (true, out))
    (bounds : IpLiveBounds before.ip floor)
    (config : before.ip.host.config = { base with
      gateway4 := before.ip.host.config.gateway4, gateway6 := before.ip.host.config.gateway6 })
    (owed : Owes (ipMem R MB) before.ip.host.icmp q.owed)
    (paths : RoutedPaths c (redirOf before.ip.host) q.paths)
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
  obtain ⟨stages⟩ := Stack_configure_native_stages run
  have post := (stack_configure_post_commit_native stages bounds owed).1
  have redirect := commit_redirect_native stages bounds post config
  have outConfig : out.ip.host.config = { base with
      gateway4 := liveGateway4 out.ip, gateway6 := liveGateway6 out.ip } := by
    have returned := post.configEq
    rw [config] at returned
    rw [returned, post.gateway4Eq, post.gateway6Eq]
  have nowOut : out.ip.host.now = before.ip.host.now := post.aux.stable.now
  have view : ipAdmissionView out.ip.host =
      change.view base (change.redirect base (routing4Of before.ip)) := by
    rw [← redirect]
    show (⟨out.ip.host.config, _, _, _, _, out.ip.host.default4.val, out.ip.host.default6.val, _, out.ip.host.now⟩ :
      IpAdmissionView) = _
    rw [outConfig, nowOut, post.defaultsEq.1, post.defaultsEq.2]
    rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, left⟩ := stack_configure_admission bounds.memLaws bounds.v6Len
    (q.owed.map fun frame => ((), frame)) (by simpa [Function.comp_def] using owed)
    bounds.icmpCountHalf run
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
