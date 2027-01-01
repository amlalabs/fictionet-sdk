import IpLayer.Top.PlacesTaken
import IpLayer.Top.Runs.Owed
import IpLayer.Top.Settings.Timeout
import IpLayer.Top.Admission.Recheck

/-! # `Ip::set_any_ip`, by the rules -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

/-- Some of the messages owed may go, and the rest take another next hop, in a ring of the same places. -/
theorem RoutedInv.with_fewer_owed {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {owed : List StackBoundary.Frame} (count : ring.count = s.host.icmp.count) (most : ring.most = s.host.icmp.most)
    (size : ring.size = s.host.icmp.size) (owes : Owes mem ring owed)
    (fewer : (owed.map IpLayerTop.owedWire).Sublist (q.owed.map IpLayerTop.owedWire)) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with icmp := ring }, deferred_at := core.num.U64.MAX, retry := none }
      { q with owed } := by
  have bytes : (owed.map (·.bytes)).Sublist (q.owed.map (·.bytes)) := by
    simpa [IpLayerTop.owedWire, Function.comp_def] using fewer.map Prod.fst
  exact { inv with
    pmax := { inv.pmax with }
    owed := owes
    icmpCountHalf := by rw [count]; exact inv.icmpCountHalf
    icmpSizeData := by rw [size]; exact inv.icmpSizeData
    owedWire := fun f inside => by
      obtain ⟨old, was, same⟩ := List.mem_map.mp (fewer.subset (List.mem_map_of_mem inside))
      obtain ⟨octets, tos⟩ := Prod.mk.inj same
      rw [← octets, ← tos]
      exact inv.owedWire old was
    routeCache := { inv.routeCache with }
    ringFrozen := by rw [most]; exact inv.ringFrozen
    placesFrozen := by rw [count]; exact inv.placesFrozen
    waits := (taken_kept bytes).trans inv.waits }

/-- What `set_any_ip` reads of the host at `now`. -/
private def anyIpReading (h : Hosted) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) : IpAnyIpReading where
  gateway6 := h.config.gateway6
  addrs6 := h.addresses6
  redirect := redirOf s.host
  router4 := s.host.redirect4_router
  now := now
  stored := s.host.now

private theorem CallsAt.reading_fits (here : CallsAt mem c₀ limits h k s st) (now : U64) :
    (anyIpReading h s now).Fits st where
  held := here.at_.inv.six.held
  networks := by
    rw [here.at_.inv.six.configured, configuredOf_cidrs]
    exact congrArg (List.map _) here.at_.inv.six.networks.symm
  duplicates := here.at_.marked_duplicate
  router := defaultRouter_of here.at_.inv.six.gateway here.at_.inv.six.router here.at_.inv.six.default
  clock := here.aged.symm
  inForce := here.at_.inv.paths.inForce
  named entry inside four := by
    rcases here.at_.inv.paths.entries4 entry inside four with ⟨rs, rd, rt, rg, known, key, gateway, instead⟩ | ⟨_, gateway, _⟩
    · left
      show entry ∈ redirectRoutes s.host.redirect4_router (redirOf s.host)
      rw [known]
      obtain ⟨_, _, _⟩ := entry
      simp_all [redirectRoutes]
    · right
      rw [gateway, here.settings]

/-- The check of the messages owed does not read whether the link is a loopback. -/
private theorem recheckBoth_loopback (view : IpAdmissionView) (loopback : Bool) :
    IpAdmissionView.recheckBoth { view with config := { view.config with loopback } } = view.recheckBoth := rfl

/-- With `any_ip` set to `on`, the check of the messages owed reads what the rules read. -/
private theorem CallsAt.reads_any_ip (here : CallsAt mem c₀ limits h k s st) (now : U64) (on : Bool) :
    let view := (anyIpReading h s now).view c₀ st on
    IpAdmissionReads mem { s.host with config := { h.config with any_ip := on } }
      { view with config := { view.config with loopback := st.q.loopback } } := by
  intro view
  obtain ⟨_, read4, fits4, is4⟩ := here.at_.inv.addr4
  obtain ⟨_, read6, fits6, is6⟩ := here.at_.inv.addr6
  obtain ⟨_, rows4, _, isRows4⟩ := here.at_.inv.routes4Take
  obtain ⟨_, rows6, _, isRows6⟩ := here.at_.inv.routes6Take
  exact {
    config := by
      show _ = { h.config with any_ip := on }
      rw [here.settings]; rfl
    stored := rfl
    redirect4 := rfl
    router4 := rfl
    addresses4 := ⟨_, read4, fits4, here.at_.addresses4.trans is4.symm⟩
    addresses6 := ⟨_, read6, fits6, by rw [is6]; exact congrArg₂ (Addresses6.mk _) here.at_.inv.six.networks here.at_.inv.six.duplicates⟩
    routes4 := ⟨_, rows4, here.at_.routes4.trans isRows4.symm⟩
    routes6 := ⟨_, rows6, here.at_.routes6.trans isRows6.symm⟩ }

/-- **`Ip::set_any_ip`** at `now` is the event `.anyIp` at that time: the setting changes, and of the messages still owed those
stay that the host may still send. What the event reads of the host is what the rules hold (`IpAnyIpReading.Fits`), and its
Redirect is the one in force. -/
theorem CallsAt.set_any_ip (here : CallsAt mem c₀ limits h k s st) (now : U64) (on : Bool) :
    ∃ s' reading st', Ip.set_any_ip mem s now on = ok s' ∧ reading.now = now ∧ reading.redirect = k.redirect ∧
      IpSettingStep c₀ st (.anyIp on reading) st' ∧
      CallsAt mem c₀ limits { h with config := { h.config with any_ip := on } }
        { k with offered := none, wait := none } s' st' := by
  have old := here.at_.inv
  have reads := here.reads_any_ip now on
  obtain ⟨host4, run4, frame4, count4, most4, size4, _, owes4, reads4⟩ :=
    reads.recheck_run old.memLaws now .V4 old.owed old.icmpCountHalf
  obtain ⟨host6, run6, frame6, count6, most6, size6, _, owes6, _⟩ :=
    reads4.recheck_run old.memLaws now .V6 owes4 (by rw [count4]; exact old.icmpCountHalf)
  have now4 : host4.now = s.host.now := by rw [frame4]
  rw [now4] at owes6
  replace owes6 := reads.recheck_twice old.owed _ ▸ owes6
  rw [recheckBoth_loopback] at owes6
  let h' : Hosted := { h with config := { h.config with any_ip := on } }
  let st' := (anyIpReading h s now).state c₀ st on
  have set : RoutedInv mem h'.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6
      { s with host := { s.host with config := h'.config } } st.q := by
    have changed := old.with_settings on old.cfgOk.reassembly_timeout_pos old.timeoutHalf
    rwa [← old.timeout4] at changed
  have inv := set.with_fewer_owed (count6.trans count4) (most6.trans most4) (size6.trans size4) owes6
    (recheckAll_owedWire (fun _ _ _ => recheckBoth_owedWire) _)
  have settings : h'.SettingsOf c₀ st' := by
    show { h.config with any_ip := on } = _
    rw [here.settings]; rfl
  have same : host6 = { s.host with config := h'.config, icmp := host6.icmp } := by
    conv_lhs => rw [frame6, frame4]
  refine ⟨{ s with host := host6, deferred_at := core.num.U64.MAX, retry := none }, anyIpReading h s now, st', ?_, rfl,
    here.redirect, ⟨here.reading_fits now, rfl⟩, ?_⟩
  · unfold Ip.set_any_ip
    rw [old.cfgEq, run4, bind_ok, run6, bind_ok]
    exact IpEffect.ip_unblocked_effect mem _
  · rw [same]
    exact { here with
      at_ := { here.at_ with
        inv, anyIp := rfl
        host := inv.hostConfig (h := h') (st := st') settings here.at_.addresses4 here.groups4 here.groups6 }
      settings, offered := nofun, wait := rfl, reports := here.reports.kept (by simp [groupsRead, h', old.cfgEq]) }

end IpLayerTop
