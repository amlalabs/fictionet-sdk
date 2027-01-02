import IpLayer.Lemmas.Build.AtMtu
import IpLayer.Step.Build
import IpLayer.Top.HostAddresses
import IpLayer.Top.InitialState
import IpLayer.Top.Layout
import IpLayer.Top.OfNew
import IpLayer.Top.Settings.CallsAt
import IpLayer.Top.Settings.FirstCalls

/-! # `Ip::new` starts the calls of a program -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerId4 IpLayerBuild
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {config : Config} {limits : memory.Limits} {arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The state of the rules for a new host with these settings and places: nothing owed, reassembled or learned. A place for
messages is kept for each reassembly, and a reassembly holds whole units of 8 octets (RFC 791), 65,536 octets at most. The memory
of its messages refused `refused`. -/
def wholeStart (config : Config) (limits : memory.Limits) (refused : List Machines.Storage.Refusal) : Whole.State :=
  { initialWholeState limits.slots.val (limits.messages.val - limits.slots.val) limits.path_mtu_entries.1.val
      limits.path_mtu_entries.2.val (some (min limits.data_max.val 65536 / 8 * 8))
      (RfcFormIpReading.ipSixOf config.gateway6 []) with
    gateway4 := RfcFormIpReading.ipGateway4 config.gateway4, loopback := config.loopback,
    timeout4 := config.reassembly_timeout_ms.val, refused }

/-- A new layer has these places. -/
theorem wholeStart_of_new (new : Ip.new mem config limits arenas = ok (some s)) :
    wholeStart config limits (Ip.Calls.refused mem arenas.message_bytes) =
      { initialWholeState s.reasm.count.val s.host.icmp.most.val s.host.path_mtu_entries.1.val
          s.host.path_mtu_entries.2.val (some s.reasm.data_max.val) (RfcFormIpReading.ipSixOf config.gateway6 []) with
        gateway4 := RfcFormIpReading.ipGateway4 config.gateway4, loopback := config.loopback,
        timeout4 := config.reassembly_timeout_ms.val, refused := Ip.Calls.refused mem s.host.icmp.bytes } := by
  have ring := places_of_new new
  cases IpEffect.ip_new_to_run mem config limits arenas (some s) new with
  | created _ laid _ icmpNew hostNew reasmNew hostEq reasmEq _ _ _ _ =>
  have sizes := layout_of laid
  have table : s.reasm.count = limits.slots ∧ s.reasm.data_max.val = min limits.data_max.val 65536 / 8 * 8 := by
    unfold reasm.Reassembly.new at reasmNew
    obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
    obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
    obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
    rw [reasmEq, ← Library.ok_inj reasmNew]
    exact ⟨sizes.slots, sizes.data_max⟩
  have paths : s.host.path_mtu_entries = limits.path_mtu_entries := by rw [hostEq]; exact sizes.path_mtu_entries
  have octets : s.host.icmp.bytes = arenas.message_bytes := by
    obtain ⟨_, ring⟩ := IpEffect.icmp_new_to_run mem _ _ _ _ icmpNew
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect mem _ _ _ _ _ _ _ _).mp hostNew
    rw [hostEq, host.outEq]; exact ring.bytesEq
  rw [wholeStart, table.1, table.2, paths, octets, show s.host.icmp.most.val = limits.messages.val - limits.slots.val by omega]

/-- A new host as the rules see it: `wholeStart`, with no address, route or group and no report due. -/
def IpEvolvedState.start (config : Config) (limits : memory.Limits) (refused : List Machines.Storage.Refusal) :
    IpEvolvedState where
  anyIp := config.any_ip
  groups4 := []
  groups6 := []
  due := []
  timeout4 := config.reassembly_timeout_ms
  gateway4 := config.gateway4
  addrs4 := []
  routes4 := []
  default4 := 0
  routes6 := []
  default6 := 0
  places6 := limits.addresses6.val
  q := wholeStart config limits refused

/-- The Identifications and the clock of a new host: none given, and the time 0. -/
def newIds : Whole.Ids4 := ⟨fun _ => (0, 0), 0, 0⟩

/-- The host as it is made. -/
def Hosted.start (config : Config) : Hosted := ⟨config, [], ⟨[], [], []⟩, [], [], [], []⟩

/-- A table of any memory that is filled with one value reads as that value, in as many places as before. -/
private theorem filled {X T : Type} {r : core.convert.AsRef X (Slice T)} {m : core.convert.AsMut X (Slice T)}
    (law : Machines.Storage.SliceLawful r m) {clone : core.clone.Clone T} {v : T} (copies : clone.clone v = ok v) {x : X}
    {before taken after : Slice T} {back : Slice T → X} (ref : r.as_ref x = ok before) (takes : m.as_mut x = ok (taken, back))
    (fill : core.slice.Slice.fill clone taken v = ok after) :
    r.as_ref (back after) = ok after ∧ after.length = before.length ∧ ∀ row ∈ after.val, row = v := by
  obtain ⟨_, _, there⟩ := law.fields_at x
  cases Library.ok_inj (there.ref_eq.symm.trans ref)
  cases Library.ok_inj (there.mut_eq.symm.trans takes)
  obtain ⟨_, run, length, value⟩ := Library.ok_of_spec (core.slice.Slice.fill.spec clone before v (by rw [copies, WP.spec_ok]))
  cases Library.ok_inj (run.symm.trans fill)
  exact ⟨there.back_ref _ length, length, fun row inside => List.eq_of_mem_replicate (value ▸ inside)⟩

/-- A host needs to reassemble as much on a link of less than 576 octets as on one of 576 (RFC 1122 3.3.2), so what
`Ip::build` gives there holds here. -/
private theorem inv_of_new (laws : MemLaws mem) (new : Ip.new mem config limits arenas = ok (some s)) :
    RoutedInv mem config [] ⟨[], [], []⟩ [] [] [] [] s
      (wholeStart config limits (Ip.Calls.refused mem arenas.message_bytes)) := by
  rw [wholeStart_of_new new]
  cases IpEffect.ip_new_to_run mem config limits arenas (some s) new with
  | created valid _ _ _ hostNew _ hostEq _ _ _ _ settings =>
  obtain ⟨_, made⟩ := (IpEffect.host_new_effect ..).mp hostNew
  obtain ⟨half, layout, room, suits⟩ := IpLayerLimitsValid.limits_valid_true.mp valid
  obtain ⟨_, set⟩ := IpLayerConfigValid.config_valid_true.mp settings
  have least : 68 ≤ config.mtu.val := by have := set.linkMtuLo; unfold LINK_MTU_MIN at this; scalar_tac
  have most : config.mtu.val ≤ 65535 := by have := suits.mtuHi; rw [IpEffect.LENGTH_MAX_eq] at this; exact this
  obtain ⟨mtu, mtuIs⟩ : ∃ mtu : Usize, mtu.val = max config.mtu.val 576 :=
    ⟨if config.mtu.val < 576 then 576#usize else config.mtu, by split <;> simp <;> omega⟩
  have valid' : memory.limits_valid limits mtu = ok true :=
    IpEffect.limits_valid_of_fields (by rw [IpEffect.LENGTH_MAX_eq]; show mtu.val ≤ 65535; omega) suits.halfUsizeCall
      suits.messagesPast suits.messagesBound suits.layoutCall suits.dataPlusHdrCall suits.slotsPos
      (by show (IpEffect.buildEmtuR mtu).val ≤ room.val; rw [IpEffect.buildEmtuR_val]; have := suits.dataFits; omega)
      (by have := suits.data6Fits; unfold IpLayerReassembles.data6Of at this ⊢; split_ifs at this ⊢ <;> omega)
  have settings' : config_valid { config with mtu } = ok true :=
    IpLayerConfigValid.config_valid_true.mpr ⟨_, { set with
      linkMtuLo := by have := set.linkMtuLo; unfold LINK_MTU_MIN at this ⊢; scalar_tac }⟩
  obtain ⟨payload, payloads, _⟩ := Library.ok_of_spec (payload_limits_spec mtu (by omega))
  have new' := ip_new_at_mtu new settings' valid' payloads
  let none4 : Slice Cidr4 := Slice.from [] (by simp)
  let none6 : Slice Cidr6 := Slice.from [] (by simp)
  let groups4 : Slice U32 := Slice.from [] (by simp)
  let groups6 : Slice U128 := Slice.from [] (by simp)
  obtain ⟨_, _, checks⟩ := IpEffect.buildChecks_of_new (addrs6 := none6) new'
    (by show _ ≤ mtu.val; rw [IpEffect.buildMinMtu_val]; simp [none6]; omega)
  obtain ⟨answer, asked, means⟩ := addrs_valid_answers mem none4 none6
  have fine : answer = true := by
    rw [← Bool.not_eq_false, means]; simp [none4, none6]
  obtain ⟨g4, g6, built⟩ := ip_build_spec mem laws _ limits arenas none4 none6 groups4 groups6 _
    (IpEffect.ip_build_empty_of_new_and_configured mem _ limits arenas none4 none6 groups4 groups6 rfl rfl rfl rfl
      checks (fine ▸ asked) new' (configured_of_new new'))
  have no4 : g4 = [] := List.eq_nil_iff_forall_not_mem.mpr fun g inside => by
    have := built.groups4_any g
    simp [groups4] at this
    exact this g inside rfl
  have no6 : g6 = [] := List.eq_nil_iff_forall_not_mem.mpr fun g inside => by
    have := built.groups6_any g
    simp [groups6] at this
    exact this g inside rfl
  subst no4 no6
  have inv := RoutedInv.of_ipInv built.inv
  have link6 : s.host.link_mtu6 = 0#u32 := by rw [hostEq, made.outEq]; rfl
  have same : s.host.config = config := by rw [hostEq, made.outEq]; rfl
  exact { inv with
    cfgEq := same
    cfgOk := { inv.cfgOk with mtu_ge := by simpa using least, mtu_le := most, groups6_ok := nofun }
    pmax := by
      obtain ⟨_, run, four, six⟩ := Library.ok_of_spec (payload_limits_spec config.mtu most)
      cases Library.ok_inj (run.symm.trans made.payloadCall)
      refine ⟨by rw [hostEq, made.outEq]; exact four, ?_, ?_, Nat.min_le_left _ _, le_rfl⟩
      · rw [hostEq, made.outEq]
        change _ = min (config.mtu.val - 40) 65535
        rw [Nat.min_eq_left (by omega)]; exact six
      · unfold IpLayerPmtu.hostMtu6; rw [link6, same]; rfl
    redirGateway := fun set => { inv.redirGateway set with }
    routeCache := { inv.routeCache with }
    paths := { inv.paths with learned := IpLayerPmtu.shape_nil _ }
    owedWire := nofun
    dataRoom := by
      obtain ⟨fits, fits6⟩ := inv.dataRoom
      refine ⟨?_, fun runs => fits6 (by show 1280 ≤ mtu.val; omega)⟩
      unfold FictionetSpec.Ip.Host.limit4 hostOf RfcFormIpReading.ipHostOf at fits ⊢
      dsimp only [ipv4MinReassembly, atMtu] at fits ⊢
      omega
    pmtu := by
      obtain ⟨rows, view, count, paths, _⟩ := inv.pmtu
      refine ⟨rows, view, count, paths, fun row inside some_ => absurd ?_ some_⟩
      rw [view.empty (by show s.host.has_pmtu6 = false; rw [hostEq, made.outEq]; rfl) row (count ▸ inside)]; rfl
    pmtu4 := by
      obtain ⟨rows, view, estimates, _, times⟩ := inv.pmtu4
      refine ⟨rows, view, estimates, fun row inside some_ => absurd ?_ some_, times⟩
      obtain ⟨reads, _, blank⟩ := filled laws.lawP4 rfl made.pmtu4Read made.pmtu4Mut made.pmtu4Fill
      have read : mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref s.host.pmtu4 = ok rows := view.read
      rw [hostEq, made.outEq] at read
      cases Library.ok_inj (reads.symm.trans read)
      rw [blank row inside]; simp [NO_PMTU4] }

/-- **`Ip::new`** makes a layer between two calls of a program: it agrees with the rules of a host with these settings that
has no address, route or group, owes nothing, reassembles nothing and knows no path, and it has the places asked for. -/
theorem CallsAt.of_new (laws : MemLaws mem) (new : Ip.new mem config limits arenas = ok (some s)) :
    CallsAt mem config limits (.start config) ⟨newIds, none, [], none, none⟩ s
      (.start config limits (Ip.Calls.refused mem arenas.message_bytes)) := by
  have inv := inv_of_new laws new
  have idle := Idle.of_new new
  cases IpEffect.ip_new_to_run mem config limits arenas (some s) new with
  | created _ laid fit _ hostNew _ hostEq _ deferredEq retryEq _ settings =>
  obtain ⟨_, made⟩ := (IpEffect.host_new_effect ..).mp hostNew
  obtain ⟨_, set⟩ := IpLayerConfigValid.config_valid_true.mp settings
  have sizes := layout_of laid
  cases IpEffect.arenas_fit_to_run mem arenas _ true fit with
  | fits ref4 room4 ref6 room6 refR4 roomR4 refR6 roomR6 =>
  obtain ⟨reads4, size4, _⟩ := filled laws.law4 rfl ref4 made.v4Mut made.v4Fill
  obtain ⟨reads6, size6, _⟩ := filled laws.law6 rfl ref6 made.v6Mut made.v6Fill
  obtain ⟨readsR4, sizeR4, _⟩ := filled laws.lawR4 rfl refR4 made.rt4Mut made.rt4Fill
  obtain ⟨readsR6, sizeR6, _⟩ := filled laws.lawR6 rfl refR6 made.rt6Mut made.rt6Fill
  have none4 : s.host.routes4_len = 0#usize := by rw [hostEq, made.outEq]; rfl
  have none6 : s.host.routes6_len = 0#usize := by rw [hostEq, made.outEq]; rfl
  have now : s.host.now = 0#u64 := by rw [hostEq, made.outEq]; rfl
  have unused : counters s.host.ident4 = fun _ => (0, 0) := by rw [hostEq, made.outEq]; exact funext (counters_new _)
  have ids : hostIds s.host = newIds := by rw [hostIds, unused, now, hostEq, made.outEq]; rfl
  exact {
    at_ := {
      inv, stored := nofun, unfinished := nofun, anyIp := rfl, addresses4 := rfl, routes4 := rfl, routes6 := rfl, idKey := rfl
      host := inv.hostConfig (c₀ := config) (st := .start config limits _) (h := .start config) rfl rfl rfl rfl
      entries4 := nofun, entries6 := nofun }
    settings := rfl, aged := by rw [now]; rfl, groups4 := rfl, groups6 := rfl
    reports := .none (by rw [hostEq, made.outEq]; rfl) (by rw [hostEq, made.outEq]; rfl) (congrArg UScalar.val idle.owes.1)
    addresses := by rw [hostEq, sizes.addresses4, sizes.addresses6]
    routes := by rw [hostEq, sizes.routes4, sizes.routes6]
    room4 := ⟨_, by rw [hostEq, made.outEq]; exact reads4, by rw [size4, ← sizes.addresses4]; exact Nat.le_of_not_lt room4⟩
    room6 := ⟨_, by rw [hostEq, made.outEq]; exact reads6, by rw [size6, ← sizes.addresses6]; exact Nat.le_of_not_lt room6⟩
    rows4 := ⟨_, by rw [hostEq, made.outEq]; exact readsR4, by rw [sizeR4, ← sizes.routes4]; exact Nat.le_of_not_lt roomR4,
      by rw [none4]; rfl⟩
    rows6 := ⟨_, by rw [hostEq, made.outEq]; exact readsR6, by rw [sizeR6, ← sizes.routes6]; exact Nat.le_of_not_lt roomR6,
      by rw [none6]; rfl⟩
    places6 := rfl, held := List.take_nil.symm, ids := ids
    redirect := by rw [hostEq, made.outEq]; rfl
    errors4 := .new new (configured_of_new new) _
    offered := nofun
    wait := by rw [waitOf, ite_eq_left ⟨retryEq, deferredEq⟩] }

/-- **`Ip::configured` and `Ip::configure6`** with no address and no router leave such a layer as it is, but that
`Host::configured6` counts a change of its IPv6 addresses. -/
theorem CallsAt.of_new6 (laws : MemLaws mem) (new : Ip.new mem config limits arenas = ok (some s))
    (no_router : config.gateway6 = 0#u128) {none_ : Slice Cidr6} (empty : none_.val = []) (now : U64) :
    Ip.configured mem s = ok s ∧
      ∃ after six, Ip.configure6 mem s now none_ 0#u128 = ok after ∧ Host.configured6 mem after.host = ok six ∧
        six.changes = 1#u64 ∧
        CallsAt mem config limits (.start config) ⟨newIds, none, [], none, none⟩ after
          (.start config limits (Ip.Calls.refused mem arenas.message_bytes)) := by
  have here := CallsAt.of_new laws new
  have inv := here.at_.inv
  exact ⟨configured_of_new new, _, _, configure6_of_new new no_router empty now, rfl, rfl, { here with
    at_ := { here.at_ with
      inv := { inv with
        pmax := { inv.pmax with }
        routeCache := { inv.routeCache with }
        six := { inv.six with } } }
    reports := { here.reports with tables := { here.reports.tables with } }
    offered := nofun }⟩

end IpLayerTop
