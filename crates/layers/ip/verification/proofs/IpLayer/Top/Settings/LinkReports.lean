import IpLayer.Effect.AddressReport
import IpLayer.Top.Configure6.Answers
import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Settings.Waits
import IpLayer.Top.Admission.Checks
import IpLayer.Top.Rfc.NoticeReconfig

/-! # What the link reports of IPv6: the parameters a router advertises, and its addresses -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerDropTo IpLayerSix IpLayerSend IpLayerReconfig
open FictionetSpec.Ip (natBytes)
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st : IpEvolvedState}

/-- The event the link's report `report` makes, and the host after it: the report alone while the IPv6 table stays, else the
one that names the addresses and the router IP has now, by which it checks the messages owed again at `clock`. -/
inductive ReportEvent (report : Whole.Ev) (clock : Nat) (h : Hosted) : IpNativeRoutedEv → Hosted → Prop
  | same : ReportEvent report clock h (.evolved (.normal report)) h
  | changed (addresses6 : Addresses6) (gateway6 : U128) (now6 : U64) (six : Whole.Six) (at_ : now6.val = clock) :
    ReportEvent report clock h (.evolved (.configuredReconfig6 report addresses6 gateway6 now6 six))
      { h with config := { h.config with gateway6 }, addresses6 }

/-- The IPv6 addresses `host` has, read in its memory. -/
private noncomputable def held6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : List Cidr6 :=
  Classical.epsilon fun held => ∃ places : Slice Cidr6,
    mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok places ∧ held = places.val.take host.v6_len.val

private theorem held6_read {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {places : Slice Cidr6}
    (read : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok places) :
    held6 mem host = places.val.take host.v6_len.val := by
  obtain ⟨_, again, same⟩ := Classical.epsilon_spec (p := fun held => ∃ places : Slice Cidr6,
    mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok places ∧
      held = places.val.take host.v6_len.val) ⟨_, _, read, rfl⟩
  cases Library.ok_inj (again.symm.trans read)
  exact same

/-- `Ip::apply6` on another IPv6 table of the same addresses: IP holds those the link reported unique, as far as it has places,
and has the router of the table. -/
private theorem RoutedInv.applies6 {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State} {six : Configured6} {v : Whole.Six} {now : U64}
    {places : Nat} {check : Bool → StackBoundary.Frame → Option StackBoundary.Frame}
    {checks : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Bool → StackBoundary.Frame → Option StackBoundary.Frame}
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (addresses : six.addresses = s.host.six.addresses)
    (len : six.len = s.host.six.len)
    (post : Apply6Answers mem { s with host := { s.host with six } } now places checks q.owed s')
    (same : checks { s'.host with icmp := s.host.icmp, six } = check)
    (keeps : ∀ begun a f, check begun a = some f → f.bytes = a.bytes ∧ f.tos = a.tos)
    (least : installedSix six (min places s.host.address_limits.2.val) ≠ [] → 1280 ≤ c.mtu.val)
    (configured : v.configured = configuredOf six) (gateway : v.gateway = routerOf six.gateway)
    (router : v.router = routerOf six.router) :
    RoutedInv mem { c with gateway6 := gatewayOf six } e4
      ⟨installedSix six (min places s.host.address_limits.2.val), configuredCidrs six, duplicateCidrs six⟩ r4 r6 g4 g6 s'
      { q with
        six := { v with held := v.assigned.take (min places s.host.address_limits.2.val) }
        paths := strip6 q.paths, owed := recheckAll check q.owed } := by
  obtain ⟨-, frame, ⟨held, read, size, takes⟩, room, count, most, sizes, -, owes⟩ := post
  dsimp only at frame takes room count most sizes owes ⊢
  rw [same] at owes
  have valid : ∀ e ∈ six.addresses.val.take six.len.val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 := by
    rw [addresses, len]; exact inv.sixValid
  have all : (assignedFrom six 0).filter addsSix = assignedFrom six 0 :=
    List.filter_eq_self.mpr fun e inside => decide_eq_true (valid e (mem_assignedFrom inside))
  have fits := room.trans (Nat.min_le_left ..)
  generalize s'.host.v6 = v6 at frame read
  generalize s'.host.v6_len = v6_len at frame takes fits
  generalize s'.host.icmp = ring at frame count most sizes owes
  generalize min places s.host.address_limits.2.val = cap at *
  subst frame
  exact { inv with
    cfgEq := by show { s.host.config with gateway6 := gatewayOf six } = _; rw [inv.cfgEq]
    cfgOk := { inv.cfgOk with
      mtu_ge := by
        show (if installedSix six cap = [] then 68 else 1280) ≤ c.mtu.val
        split
        · exact le_trans (by split <;> decide) inv.cfgOk.mtu_ge
        · exact least ‹_›
      addrs6_ok := fun e inside =>
        valid e (mem_assignedFrom (List.mem_of_mem_filter (List.mem_of_mem_take inside))) }
    pmax := { inv.pmax with }
    addr6 := ⟨held, read, by rw [size]; exact fits, takes⟩
    redirGateway := fun set => { inv.redirGateway set with }
    routeCache := ⟨inv.routeCache.last4_empty, fun _ _ _ none_ => by cases none_⟩
    owed := owes
    icmpCountHalf := by show ring.count.val + ring.count.val ≤ _; rw [count]; exact inv.icmpCountHalf
    icmpSizeData := by show ring.size.val = _; rw [sizes]; exact inv.icmpSizeData
    owedWire := fun f inside => by
      obtain ⟨_, a, was, -, kept⟩ := recheckAll_mem inside
      rw [(keeps _ a f kept).1, (keeps _ a f kept).2]; exact inv.owedWire a was
    paths := .strip6 (c := c) (c' := { c with gateway6 := gatewayOf six }) rfl rfl inv.paths
    ringFrozen := by show q.ring = ring.most.val; rw [most]; exact inv.ringFrozen
    placesFrozen := by show ring.count.val = _; rw [count]; exact inv.placesFrozen
    waits := (taken_kept (recheckAll_bytes (check := check) fun _ a f kept => (keeps _ a f kept).1)).trans inv.waits
    sixLen := by rw [len]; exact inv.sixLen
    sixValid := valid
    six := {
      configured, networks := rfl, duplicates := rfl, gateway, router, default := gatewayOf_eq six
      held := by
        show v.assigned.take cap = _
        rw [assigned_configuredOf six v configured, installedSix, all, List.map_take] } }

/-- A report that changes the IPv6 table to `six` runs `Ip::apply6`. -/
private theorem CallsAt.applies6 (here : CallsAt mem c₀ limits h k s st) (now : U64) {six : Configured6} {report : Whole.Ev}
    (addresses : six.addresses = s.host.six.addresses) (len : six.len = s.host.six.len)
    (least : installedSix six limits.addresses6.val ≠ [] → 1280 ≤ h.config.mtu.val)
    (configured : (sixAfterReport st.q.six report).configured = configuredOf six)
    (gateway : (sixAfterReport st.q.six report).gateway = routerOf six.gateway)
    (router : (sixAfterReport st.q.six report).router = routerOf six.router)
    (differs : sixAfterReport st.q.six report ≠ st.q.six) :
    ∃ s' addresses6 now6 v, let gateway6 := gatewayOf six
      Ip.apply6 mem { s with host := { s.host with six } } (Machines.callNow now) = ok s' ∧ now6.val = st.clock now ∧
      SixAfterReport st.places6 st.q.six report v ∧ v.held = addresses6.held.map cidr6Of ∧
      (v.configured.map (·.cidr) = addresses6.configured.map cidr6Of ∧
        ∀ a : U128, (v.configured.any fun e => decide (e.cidr.1 = natBytes 16 a.val) && e.duplicate) =
          addresses6.duplicates.any fun d => decide (d = a)) ∧
      v.defaultRouter = routerOf gateway6 ∧
      CallsAt mem c₀ limits { h with config := { h.config with gateway6 }, addresses6 } { k with offered := none } s'
        { st with q := { st.q with
          six := v, paths := strip6 st.q.paths
          owed := recheckAll ((st.reconfigView c₀ addresses6 gateway6).recheck .V6 now6) st.q.owed } } := by
  have inv := here.at_.inv
  obtain ⟨places, arena, wide⟩ := here.room6
  have cap : min places.length s.host.address_limits.2.val = limits.addresses6.val := by
    rw [here.addresses]; exact Nat.min_eq_right wide
  let now6 := core.cmp.impls.OrdU64.max (Machines.callNow now) s.host.now
  let view (held : List Cidr6) := st.reconfigView c₀ ⟨held, configuredCidrs six, duplicateCidrs six⟩ (gatewayOf six)
  have stored : (⟨BitVec.ofNat 64 st.q.aged⟩ : U64) = s.host.now :=
    UScalar.eq_of_val_eq (by
      rw [here.aged]; show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt s.host.now.bv.isLt)
  obtain ⟨rows, readRows, _, isRows⟩ := inv.routes6Take
  obtain ⟨s', post⟩ := apply6_answers mem inv.memLaws { s with host := { s.host with six } } (Machines.callNow now)
    (by show six.len.val ≤ 8; rw [len]; exact inv.sixLen) arena (fun host => (view (held6 mem host)).recheck .V6 now6)
    (fun host held shape read fits => by
      have same : six = host.six := by rw [shape]
      have checked := IpAdmissionReads6.checks (mem := mem) (host := host)
        (view := { view (held6 mem host) with
          config := { (view (held6 mem host)).config with loopback := st.q.loopback } })
        ⟨by
            rw [shape]; show _ = { s.host.config with gateway6 := gatewayOf six }
            rw [inv.cfgEq, here.settings]; rfl,
          stored.trans (by rw [shape]), ⟨held, read, fits,
            congr (congrArg₂ Addresses6.mk (held6_read read) (congrArg configuredCidrs same)) (congrArg duplicateCidrs same)⟩,
          ⟨rows, by rw [shape]; exact readRows, by rw [shape]; exact here.at_.routes6.trans isRows.symm⟩⟩ now6
      exact checked)
    st.q.owed inv.owed inv.icmpCountHalf
  obtain ⟨held, read, size, takes⟩ := post.addresses
  rw [cap] at takes
  have inv' := inv.applies6 (check := (view (installedSix six limits.addresses6.val)).recheck .V6 now6) addresses len post
    (by rw [held6_read (host := { s'.host with icmp := s.host.icmp, six }) read]; dsimp only; rw [takes])
    (fun _ _ _ kept => Prod.mk.inj (recheck_six_owedWire kept)) (by rw [cap]; exact least) configured gateway router
  rw [cap] at inv'
  have frame := post.frame
  have settings : ({ h with config := { h.config with gateway6 := gatewayOf six } } : Hosted).SettingsOf c₀ st := by
    show { h.config with gateway6 := gatewayOf six } = _
    rw [here.settings]
  refine ⟨s', ⟨installedSix six limits.addresses6.val, configuredCidrs six, duplicateCidrs six⟩, now6, _, post.run, ?_,
    ⟨differs, by rw [here.places6]⟩, inv'.six.held, ?_, defaultRouter_of gateway router (gatewayOf_eq six), ?_⟩
  · rw [core.cmp.impls.OrdU64.max_val, IpEvolvedState.clock, here.aged]
  · exact ⟨(congrArg (List.map _) configured).trans (configuredOf_cidrs six),
      fun a => (congrArg (List.any · _) configured).trans (configuredOf_duplicates six a)⟩
  · have redirect : redirOf s'.host = redirOf s.host := by rw [frame]; rfl
    exact { here with
      at_ := { here.at_ with
        inv := inv'
        host := inv'.hostConfig (h := { h with
          config := { h.config with gateway6 := gatewayOf six }
          addresses6 := ⟨installedSix six limits.addresses6.val, configuredCidrs six, duplicateCidrs six⟩ })
          settings here.at_.addresses4 here.groups4 here.groups6
        entries4 := fun some_ e inside four => by
          rw [redirect]; exact here.at_.entries4 some_ e (List.mem_filter.mp inside).1 four
        entries6 := fun _ e inside => by simpa using (List.mem_filter.mp inside).2 }
      settings
      aged := here.aged.trans (by rw [frame])
      reports := here.reports.kept (by rw [frame]; rfl)
      addresses := by rw [frame]; exact here.addresses
      routes := by rw [frame]; exact here.routes
      room4 := by rw [frame]; exact here.room4
      room6 := ⟨held, read, by rw [size]; exact wide⟩
      rows4 := by rw [frame]; exact here.rows4
      rows6 := by rw [frame]; exact here.rows6
      held := rfl
      ids := by rw [frame]; exact here.ids
      redirect := redirect.trans here.redirect
      errors4 := by rw [frame]; exact here.errors4
      offered := nofun
      wait := by rw [frame]; exact here.wait }

/-- `Host::link_parameters` bounds the IPv6 link MTU by what the router advertised, and changes nothing else. -/
private theorem CallsAt.link_parameters (here : CallsAt mem c₀ limits h k s st)
    (told : fictionet_interface_packets.LinkParameters) :
    ∃ host, Host.link_parameters mem s.host told = ok host ∧ host.six = s.host.six ∧
      CallsAt mem c₀ limits h { k with offered := none } { s with host }
        { st with q := { st.q with
          linkMtu6 := linkMtuAfter h.config.mtu.val st.q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf told) } } := by
  have inv := here.at_.inv
  have minimum : 68 ≤ s.host.config.mtu.val := by rw [inv.cfgEq]; exact le_trans (by split <;> decide) inv.cfgOk.mtu_ge
  obtain ⟨host, run, fields⟩ := host_link_parameters_spec mem s.host told minimum
    (by rw [inv.cfgEq]; exact inv.cfgOk.mtu_le)
  split at fields
  · rename_i valid
    obtain ⟨mtu, payload, shape⟩ := fields
    let q := { st.q with linkMtu6 := linkMtuAfter h.config.mtu.val st.q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf told) }
    have current : (q.cfg6 h.host).mtu6 = host.link_mtu6.val := by
      simp only [q, Whole.State.cfg6, HostConfig.withLinkMtu6, linkMtuAfter, RfcFormIpReading.ipLinkParametersOf, hostOf_mtu6,
        valid, ↓reduceIte, Option.getD_some, mtu, inv.cfgEq, Nat.min_comm]
    rw [inv.cfgEq] at mtu minimum
    generalize host.link_mtu6 = link at *
    generalize host.payload_max.2 = most at *
    subst shape
    have inv' : RoutedInv mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6
        { s with host := { s.host with payload_max := (s.host.payload_max.1, most), link_mtu6 := link } } q := { inv with
      pmax := { inv.pmax with
        payload6 := by show most.val = _; rw [current, payload, mtu]; have := inv.cfgOk.mtu_le; omega
        mtu6_eq := by
          show (q.cfg6 h.host).mtu6 = if link = 0#u32 then _ else link.val
          rw [ite_eq_right (fun none_ => by rw [none_] at mtu; simp at mtu; omega)]; exact current
        mtu6_floor := by show _ ≤ (q.cfg6 h.host).mtu6; rw [current, mtu]; omega
        mtu6_le := by show (q.cfg6 h.host).mtu6 ≤ _; rw [current, mtu]; omega }
      routeCache := { inv.routeCache with } }
    exact ⟨_, run, rfl, { here with
      at_ := { here.at_ with
        inv := inv'
        host := inv'.hostConfig (h := h) here.settings here.at_.addresses4 here.groups4 here.groups6 }
      reports := here.reports.kept rfl, offered := nofun }⟩
  · rename_i short
    subst fields
    have same : linkMtuAfter h.config.mtu.val st.q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf told) = st.q.linkMtu6 := by
      simp [linkMtuAfter, RfcFormIpReading.ipLinkParametersOf, short]
    rw [same]
    exact ⟨_, run, rfl, { here with offered := nofun }⟩

/-- With an IPv6 address the link takes the least IPv6 packet. -/
private theorem CallsAt.least6 (here : CallsAt mem c₀ limits h k s st)
    (some_ : installedSix s.host.six limits.addresses6.val ≠ []) : 1280 ≤ h.config.mtu.val := by
  have least := here.at_.inv.cfgOk.mtu_ge
  split at least
  · rename_i none_
    have held := here.held
    rw [here.at_.inv.six.held, none_, assigned_configuredOf _ _ here.at_.inv.six.configured] at held
    exact absurd (by
      rcases List.take_eq_nil_iff.mp held.symm with none_ | none_
      · rw [installedSix, none_, List.take_zero]
      · rw [installedSix, List.map_eq_nil_iff.mp none_]; simp) some_
  · exact least

/-- The layer below made progress with the report. -/
private theorem CallsAt.goes_on (here : CallsAt mem c₀ limits h { k with offered := none } s st) :
    ∃ s' wait, (ipCompletionNativeLayer mem).LayerInst.lower_progress s = ok s' ∧
      CallsAt mem c₀ limits h { k with offered := none, wait } s' st ∧ (wait = k.wait ∨ wait = none) := by
  obtain ⟨s', run, after⟩ := here.lower_progress
  refine ⟨s', _, run, after, ?_⟩
  dsimp only
  split
  · exact .inr rfl
  · exact .inl rfl

/-- **The link tells what a router advertised**: its IPv6 MTU, and the router the host takes for its default one when none was
configured. -/
theorem CallsAt.arrive_parameters (here : CallsAt mem c₀ limits h k s st) (now : U64)
    (told : fictionet_interface_packets.LinkParameters) :
    ∃ s' event h' st' wait, (ipCompletionNativeLayer mem).arrive s now (.Parameters told) = ok (.Done, s') ∧
      ReportEvent (.linkMtu (RfcFormIpReading.ipLinkParametersOf told)) (st.clock now) h event h' ∧
      IpNativeRoutedStep c₀ st event st' ∧ st'.q.aged = st.q.aged ∧
      CallsAt mem c₀ limits h' { k with offered := none, wait } s' st' ∧ (wait = k.wait ∨ wait = none) := by
  obtain ⟨host, run, six, next⟩ := here.link_parameters told
  have arrives {s1 s2} (router : Ip.router6 mem { s with host } (Machines.callNow now) told.router = ok s1)
      (lower : (ipCompletionNativeLayer mem).LayerInst.lower_progress s1 = ok s2) :
      (ipCompletionNativeLayer mem).arrive s now (.Parameters told) = ok (.Done, s2) := by
    dsimp only [ipCompletionNativeLayer] at lower ⊢
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    dsimp only
    rw [run, bind_ok, router, bind_ok, lower, bind_ok]
  rw [show h.config.mtu.val = (st.hostConfig c₀).mtu6 by rw [here.at_.host, hostOf_mtu6]] at next
  by_cases same : host.six.router = told.router
  · obtain ⟨s', wait, lower, after, waits⟩ := next.goes_on
    have step : IpNativeRoutedStep c₀ st (.evolved (.normal (.linkMtu (RfcFormIpReading.ipLinkParametersOf told)))) _ :=
      ⟨⟨⟨id, _, .of_host (.inl ⟨by rw [next.at_.inv.six.router, same]; rfl, rfl⟩), rfl⟩, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
    exact ⟨s', _, _, _, wait, arrives (by unfold Ip.router6; simp [same]) lower, .same, step, rfl, after, waits⟩
  · obtain ⟨s1, addresses6, now6, v, installs, at_, table, held, networks, router, after⟩ := next.applies6 now
      (six := { host.six with router := told.router }) (report := .linkMtu (RfcFormIpReading.ipLinkParametersOf told)) rfl rfl
      next.least6 next.at_.inv.six.configured next.at_.inv.six.gateway rfl
      (router_differs next.at_.inv.six.router same)
    obtain ⟨s', wait, lower, after, waits⟩ := after.goes_on
    refine ⟨s', _, _, _, wait, arrives ?_ lower, .changed addresses6 _ now6 v at_,
      ⟨⟨table, held, networks, router, .inl ⟨_, rfl, rfl⟩⟩, IpEvolvedEv.noEnd4 rfl⟩, rfl, after, waits⟩
    unfold Ip.router6
    have changed : (host.six.router != told.router) = true := by simpa using same
    simp only [changed, ↓reduceIte]; exact installs

/-- **The link reports on an IPv6 address**: that it is unique, or another host's, or no longer preferred. IP holds the
addresses reported unique. It is said of a link IPv6 runs on (`wide`, RFC 8200 section 5): the link layer hands up such a
report at no smaller MTU. -/
theorem CallsAt.arrive_address (here : CallsAt mem c₀ limits h k s st) (now : U64)
    (told : fictionet_interface_packets.AddressReport) (wide : 1280 ≤ c₀.mtu.val) :
    ∃ s' event h' st' wait, (ipCompletionNativeLayer mem).arrive s now (.Address told) = ok (.Done, s') ∧
      ReportEvent (.linkAddress (RfcFormIpReading.ipAddressReportOf told)) (st.clock now) h event h' ∧
      IpNativeRoutedStep c₀ st event st' ∧ st'.q.aged = st.q.aged ∧
      CallsAt mem c₀ limits h' { k with offered := none, wait } s' st' ∧ (wait = k.wait ∨ wait = none) := by
  have inv := here.at_.inv
  have arrives {s1 s2} (report : Ip.address6 mem s (Machines.callNow now) told = ok s1)
      (lower : (ipCompletionNativeLayer mem).LayerInst.lower_progress s1 = ok s2) :
      (ipCompletionNativeLayer mem).arrive s now (.Address told) = ok (.Done, s2) := by
    dsimp only [ipCompletionNativeLayer] at lower ⊢
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    dsimp only
    rw [report, bind_ok, lower, bind_ok]
  obtain ⟨six, changed, done⟩ := address6_report mem s (Machines.callNow now) told inv.sixLen
  have reads := done.reads st.q.six inv.six.configured
  have run := done.run
  cases changed with
  | false =>
    rw [done.quiet rfl] at run reads
    have next : CallsAt mem c₀ limits h { k with offered := none }
        { s with host := { s.host with six := { s.host.six with refused := six.refused } } } st := { here with
      at_ := { here.at_ with inv := { inv with
        pmax := { inv.pmax with }, six := { inv.six with }, routeCache := { inv.routeCache with } } }
      reports := here.reports.kept rfl, offered := nofun }
    obtain ⟨s', wait, lower, after, waits⟩ := next.goes_on
    exact ⟨s', _, _, _, wait, arrives run lower, .same, ⟨⟨⟨id, _, .of_host (.inl ⟨reads.trans inv.six.configured.symm, rfl⟩), rfl⟩,
      rfl⟩, IpEvolvedEv.noEnd4 rfl⟩, rfl, after, waits⟩
  | true =>
    obtain ⟨s1, addresses6, now6, v, installs, at_, table, held, networks, router, after⟩ := here.applies6 now (six := six)
      (report := .linkAddress (RfcFormIpReading.ipAddressReportOf told)) done.addresses done.len
      (fun _ => by rw [here.settings]; exact wide) reads
      (by rw [done.gateway]; cases told <;> exact inv.six.gateway) (by rw [done.router]; cases told <;> exact inv.six.router)
      (fun same => done.moved rfl (reads.symm.trans ((congrArg Whole.Six.configured same).trans inv.six.configured)))
    obtain ⟨s', wait, lower, after, waits⟩ := after.goes_on
    exact ⟨s', _, _, _, wait, arrives (run.trans installs) lower, .changed addresses6 _ now6 v at_,
      ⟨⟨table, held, networks, router, .inr ⟨_, rfl, rfl⟩⟩, IpEvolvedEv.noEnd4 rfl⟩, rfl, after, waits⟩

end IpLayerTop
