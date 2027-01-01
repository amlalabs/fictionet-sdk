import StackProofs.Top.Glue.PollNetStartInterface
import StackProofs.Top.Accept.RunSettings
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Lemmas.HeldMtu
import IpLayer.Top.PathMtuExpiry
import LinkLayer.Top.Settings
import TcpLayer.Top.Calls.NewCount
import UdpLayer.Top.New

/-! # The settings of a network as its constructors made it

`made_as_run` is the start clause of the whole-stack statement for the stack that runs: for every network the public
constructors make there are settings `s` with `MadeAsRun codeOffsets start s`, and so with `MadeAsAsked`.

Every field is proved with nothing assumed:

* `device`, `expiry`: what `link_of` picks, the MTU, IP's settings and the ten minutes, from the start theorem.
* `link`: `LinkLayerTop.link_new_settings` on the `Link::new` run of the interface. The address is the one
  `Link::new` was given and the reachable time the one it drew.
* `tcpPlaces`: `TcpTop.new_rows_count`.
* the UDP fields: `UdpLayerTop.UdpNewMade`, which the start theorem gives for the model's configuration.
* `udpQueues`: `Udp::new` takes only storage whose every place holds a socket (`start_queues`).
* `udpFacts`: UDP's facts of the model's configuration, at the port draw of this code.

`startSettings` reads the settings off the model `public_net_constructed_reached` gives and off the
native state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State}

/-- The settings of a fresh network: those of its model, the UDP sizes it was given, and the receive
limit and the clock of the native state. `tcpPlaces` and `udpPlaces` are the rows of the two tables, and
`queues` the sizes of UDP's. -/
noncomputable def startSettings (start : PublicNetStart p state) (m : PublicModel p) (tcpPlaces udpPlaces : Nat)
    (queues : Nat → fictionet_layer_udp.memory.QueueSizes) : Settings where
  mtu := m.base.mtu
  medium := m.base.medium
  link := m.base.linkCfg
  ip := m.base.ipCfg
  messages := (_root_.Link.Calls.placesOf p.ip.messagesRef start.ipArenas.messages).length - 4
  tcp := m.base.tcpCfg
  tcpAtOpen := p.storage.tcpMemory.atOpen.choose
  tcpPlaces
  tcpKey := m.base.tcpKey
  cookieKey := m.base.cookieKey
  udp := start.udpCfg
  udpPlaces
  udpAtOpen := p.storage.udpMemory.atOpen.choose
  udpQueues := queues
  udpStart := m.base.udpCfg
  udpFacts := m.base.udpFacts
  receiveLimit := state.ifaceState.stack.link.receive_limit
  neighbours := start.linkArenas.neighbours.val.length
  neighbours6 := start.linkArenas.neighbours6.val.length
  linkAnswers := start.linkArenas.owed.val.length
  started := state.ifaceState.now.micros.val

/-- Seven fields of `MadeAsAsked` for the settings of a fresh network: the IP MTU is the device's, TCP's
settings and keys and UDP's sizes are the ones given, and so are the receive limit and the clock. -/
theorem startSettings_asked (start : PublicNetStart p state) {m : PublicModel p} (initial : p.InitialModel start m)
    (tcpPlaces udpPlaces : Nat)
    (queues : Nat → fictionet_layer_udp.memory.QueueSizes) :
    (startSettings start m tcpPlaces udpPlaces queues).ip.mtu.val = (startSettings start m tcpPlaces udpPlaces queues).mtu.val ∧
      (startSettings start m tcpPlaces udpPlaces queues).tcp =
        TcpProtoSpec.HostCalls.tcpHostConfig p.tcp.fictionet_layer_tcpmemoryMemoryInst start.tcpCfg start.tcpArenas.rows ∧
      (startSettings start m tcpPlaces udpPlaces queues).tcpKey = start.tcpKey ∧
      (startSettings start m tcpPlaces udpPlaces queues).cookieKey = start.cookieKey ∧
      (startSettings start m tcpPlaces udpPlaces queues).udp = start.udpCfg ∧
      (startSettings start m tcpPlaces udpPlaces queues).receiveLimit = start.receiveLimit ∧
      (startSettings start m tcpPlaces udpPlaces queues).started = start.now.micros.val :=
  ⟨m.base.ipMtu, initial.tcpCfg, initial.tcpKey, initial.cookieKey, rfl, initial.receiveLimit, by
    change (state.ifaceState.now.micros.val : Int) = _
    rw [initial.now]⟩

/-- What `link_of` picks, with the medium and the station written as the text writes them. -/
private theorem link_picks (caps : device.DeviceCapabilities) (address : Option (Std.Array U8 6#usize))
    (medium : fictionet_layer_link.Medium) (mac : Std.Array U8 6#usize) :
    (∃ mtu, iface.link_of caps address = ok (some (medium, mac, mtu))) →
    medium = (match caps.medium, address with | .Ethernet, some _ => .Ethernet | _, _ => .Ip) ∧
      mac = (match caps.medium, address with | .Ethernet, some a => a | _, _ => Array.repeat 6#usize 0#u8) := by
  rintro ⟨mtu, run⟩
  obtain ⟨a, b⟩ := link_of_picks run
  generalize caps.medium = cm at a b ⊢
  cases cm <;> cases address <;> exact ⟨a, b⟩

/-- The medium `link_of` picks, as the text writes it. -/
private theorem link_picks_medium (caps : device.DeviceCapabilities) (address : Option (Std.Array U8 6#usize))
    (medium : fictionet_layer_link.Medium) :
    (∃ mac mtu, iface.link_of caps address = ok (some (medium, mac, mtu))) →
    medium = (match caps.medium, address with | .Ethernet, some _ => .Ethernet | _, _ => .Ip) := by
  rintro ⟨mac, mtu, run⟩
  have a := (link_of_picks run).1
  generalize caps.medium = cm at a ⊢
  cases cm <;> cases address <;> exact a

/-- The device, the MTU, IP's settings and the ten minutes of a fresh network (`device` and `expiry`). -/
theorem startSettings_device (start : PublicNetStart p state) {m : PublicModel p}
    (initial : p.InitialModel start m) (tcpPlaces udpPlaces : Nat)
    (queues : Nat → fictionet_layer_udp.memory.QueueSizes) :
    (∃ caps, p.driver.capabilities start.device = ok caps ∧
      (startSettings start m tcpPlaces udpPlaces queues).medium =
        (match caps.medium, start.address with | .Ethernet, some _ => .Ethernet | _, _ => .Ip) ∧
      (startSettings start m tcpPlaces udpPlaces queues).mtu.val = min (caps.max_transmission_unit.val -
        match (startSettings start m tcpPlaces udpPlaces queues).medium with | .Ethernet => 14 | .Ip => 0)
        (min start.packetBytes.val 65535) ∧
      (startSettings start m tcpPlaces udpPlaces queues).ip = {
        gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 64#u8
        mtu := (startSettings start m tcpPlaces udpPlaces queues).ip.mtu
        path_mtu_expiry_ms := (startSettings start m tcpPlaces udpPlaces queues).ip.path_mtu_expiry_ms
        reassembly_timeout_ms := 60000#u64, any_ip := false, loopback := caps.loopback, ipv4_id_key := start.ipv4Ids.seed }) ∧
      (startSettings start m tcpPlaces udpPlaces queues).ip.path_mtu_expiry_ms = (600000#u64, 600000#u64) := by
  obtain ⟨caps, mac, _, capable, linked, _⟩ := initial.linkCfg
  have medium := link_picks_medium caps start.address m.base.medium ⟨_, _, linked⟩
  obtain ⟨caps', capable', used⟩ := initial.usedMtu
  cases Library.ok_inj (capable.symm.trans capable')
  obtain ⟨caps', mtu, capable', _, ip⟩ := initial.ipCfg
  cases Library.ok_inj (capable.symm.trans capable')
  have expiry : fictionet_layer_ip.PATH_MTU_EXPIRY_MS = 600000#u64 :=
    UScalar.eq_of_val_eq IpLayerTop.path_mtu_expiry_ms_val
  refine ⟨⟨caps, capable, medium, ?_, ?_⟩, ?_⟩
  · change m.base.mtu.val = min (_ - match m.base.medium with | .Ethernet => 14 | .Ip => 0) _
    rw [used, medium]
    unfold usedMtu StackDifftest.heldMtu StackGlue.Poll.deviceMtu
    have addressed := link_of_addressed linked
    generalize caps.medium = cm, start.address = given at addressed ⊢
    cases cm <;> cases given <;> first | rfl | cases addressed rfl
  · have held : (startSettings start m tcpPlaces udpPlaces queues).ip = initStackIpConfig mtu caps.loopback start.ipv4Ids.seed := ip
    rw [held]
    rfl
  · change m.base.ipCfg.path_mtu_expiry_ms = _
    rw [ip]
    change (fictionet_layer_ip.PATH_MTU_EXPIRY_MS, fictionet_layer_ip.PATH_MTU_EXPIRY_MS) = _
    rw [expiry]

/-- The address `link_of` picks is the one `givenAddress` names, and on Ethernet it is the program's. -/
private theorem given_of_picked (caps : device.DeviceCapabilities) (address : Option (Std.Array U8 6#usize))
    (medium : fictionet_layer_link.Medium) (mac : Std.Array U8 6#usize) :
    medium = (match caps.medium, address with | .Ethernet, some _ => .Ethernet | _, _ => .Ip) →
    mac = (match caps.medium, address with | .Ethernet, some a => a | _, _ => Array.repeat 6#usize 0#u8) →
    (match medium, address with | .Ethernet, some a => a | _, _ => Array.repeat 6#usize 0#u8) = mac ∧
      (medium = .Ethernet → address = some mac) := by
  rintro rfl rfl
  generalize caps.medium = cm
  cases cm <;> cases address <;> simp

/-- Link's settings of a fresh network (`link`, and the equation of `MadeAsRun`): the hardware address is
the one `Link::new` was given and the reachable time the one it drew, between 15 and 45 seconds. -/
theorem link_as_made (start : PublicNetStart p state) {m : PublicModel p} (initial : p.InitialModel start m) :
    m.base.linkCfg = linkSettings m.base.medium (givenAddress start m.base.medium) m.base.mtu.val
        (drawnReachableTime start m.base.medium m.base.mtu) start.linkArenas.owed_up.val.length ∧
      15000 ≤ drawnReachableTime start m.base.medium m.base.mtu ∧
      drawnReachableTime start m.base.medium m.base.mtu ≤ 45000 ∧
      (m.base.medium = .Ethernet → start.address = some (givenAddress start m.base.medium)) := by
  have facts := iface_new_initial_facts p.driver start.address start.linkSources start.ports start.ipv4Ids
    start.device state.dev start.now start.fresh start.ifaceNew
  obtain ⟨caps, medium, mac, _, link, _, _, _, capable, ⟨_, linked⟩, new, _⟩ := facts.readback
  obtain ⟨caps', mac', _, capable', linked', cfg⟩ := initial.linkCfg
  cases Library.ok_inj (capable.symm.trans capable')
  have same := Option.some.inj (Library.ok_inj (linked.symm.trans linked'))
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, -⟩ := same
  obtain ⟨pickedMedium, pickedMac⟩ := link_picks caps start.address _ _ ⟨_, linked⟩
  obtain ⟨given, ether⟩ := given_of_picked caps start.address _ _ pickedMedium pickedMac
  replace given : givenAddress start m.base.medium = mac := given
  have cx : state.ifaceState.cx = start.fresh.cx := by
    have read := congrArg iface.InterfaceOf.cx start.iface
    exact read
  have mtu : m.base.mtu = start.fresh.cx.device_ip_mtu := initial.mtu.trans (congrArg (·.device_ip_mtu) cx)
  rw [← mtu] at new
  have settings := LinkLayerTop.link_new_settings new
  dsimp only at settings
  have bare : fictionet_layer_link.Medium.rec (motive := fun _ => Bool) false true m.base.medium =
      isIpMediumBool m.base.medium := by
    cases m.base.medium <;> rfl
  rw [bare] at settings
  obtain ⟨_, _, numbers, reachable, low, high, _, vars⟩ := settings
  replace cfg := cfg.trans numbers
  rw [numbers] at vars
  have held : (_root_.Link.Calls.linkLayerConfig mac start.linkSources.nd (isIpMediumBool m.base.medium)
      fictionet_layer_link.nd.sample_from 60000#u64 3000#u64 16#usize 30000#u64 2 start.linkArenas.owed_up.val.length m.base.mtu).vars₀ =
      ⟨m.base.mtu.val, 0, 30000, reachable, 1000⟩ := vars
  have drawn : drawnReachableTime start m.base.medium m.base.mtu = reachable := by
    have read : drawnReachableTime start m.base.medium m.base.mtu =
        (_root_.Link.Calls.linkLayerConfig (givenAddress start m.base.medium) start.linkSources.nd
          (isIpMediumBool m.base.medium) fictionet_layer_link.nd.sample_from 60000#u64 3000#u64 16#usize 30000#u64 2
          start.linkArenas.owed_up.val.length m.base.mtu).vars₀.reachableTime := by
      unfold drawnReachableTime
      cases m.base.medium <;> rfl
    rw [given, held] at read
    exact read
  rw [drawn, given]
  refine ⟨?_, low, high, ether⟩
  have eta : _root_.Link.Calls.linkLayerConfig mac start.linkSources.nd (isIpMediumBool m.base.medium)
      fictionet_layer_link.nd.sample_from 60000#u64 3000#u64 16#usize 30000#u64 2 start.linkArenas.owed_up.val.length m.base.mtu =
      { _root_.Link.Calls.linkLayerConfig mac start.linkSources.nd (isIpMediumBool m.base.medium)
          fictionet_layer_link.nd.sample_from 60000#u64 3000#u64 16#usize 30000#u64 2 start.linkArenas.owed_up.val.length m.base.mtu with
        vars₀ := ⟨m.base.mtu.val, 0, 30000, reachable, 1000⟩ } := by
    rw [← held]
  refine cfg.trans (Eq.trans eta ?_)
  cases m.base.medium <;> rfl

/-- Every row that UDP starts with has a queue of some size: `Udp::new` takes only storage whose every place holds a
socket. -/
private theorem start_queues (start : PublicNetStart p state) {n : Usize}
    (counted : p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      start.udpArenas.rows = ok n) :
    ∃ queues : Nat → fictionet_layer_udp.memory.QueueSizes, ∀ row : Usize, row.val < n.val → ∃ socket,
      p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row start.udpArenas.rows row =
        ok (some socket) ∧
      fictionet_layer_udp.Queue.sizes p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
        p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
        p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
        p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst socket.rx =
        ok (queues row.val) := by
  choose metas _ readMetas _ using p.storage.udpLayer.metas
  choose octets _ readOctets _ using p.storage.udpLayer.payload
  choose rows _ readRow _ using p.storage.udpLayer.rows.1 start.udpArenas.rows
  refine ⟨fun k => (rows ⟨BitVec.ofNat _ k⟩).elim .NONE fun socket =>
    ⟨(metas socket.rx.meta).len, (octets socket.rx.payload).len⟩, fun row inside => ?_⟩
  obtain ⟨socket, read⟩ := UdpLayerSim.udp_new_rows_populated start.udpNew counted row inside
  have here : (⟨BitVec.ofNat _ row.val⟩ : Usize) = row := UScalar.eq_of_val_eq (Nat.mod_eq_of_lt row.hBounds)
  refine ⟨socket, read, ?_⟩
  dsimp only
  rw [here, Library.ok_inj ((readRow row).symm.trans read)]
  exact sizes_of_reads (readMetas _) (readOctets _)

/-- UDP's facts of a fresh network are the ones `rfc/udp` asks of its settings, with the port draw of
this code (`codeOffsets`). Nothing is assumed; the settings are those of the start model. -/
theorem start_udpFacts {start : PublicNetStart p state} {m : PublicModel p} (initial : p.InitialModel start m) :
    UdpFactsOf codeOffsets m.base.udpCfg
      (UdpLayerTop.socketsMade p.udp.fictionet_layer_udpmemoryMemoryInst start.udpArenas.rows) m.base.udpFacts :=
  let layer := m.base.udpLayer
  { sockets := by rw [initial.udpMade.factsEq]; rfl
    settings := layer.settings, options := layer.max_send_options
    addresses := layer.host_addresses, noTunnels := layer.send_tunnel_ports
    noFragments := layer.local_fragmentation, sends := layer.send_facts, host := layer.host
    range := layer.ephemeral
    draw := by
      rw [layer.ephemeral_draw]
      rfl }

/-- The settings of a fresh network are as asked and as run. -/
theorem startSettings_made (start : PublicNetStart p state) {m : PublicModel p} (initial : p.InitialModel start m) :
    ∃ tcpPlaces udpPlaces queues, MadeAsRun codeOffsets start (startSettings start m tcpPlaces udpPlaces queues) := by
  obtain ⟨tcpRows, tcpCounted, tcpEnough⟩ := TcpTop.new_rows_count start.tcpNew
  have made := initial.udpMade
  obtain ⟨udpRows, udpCounted, udpEnough⟩ := made.places
  obtain ⟨queues, udpQueues⟩ := start_queues start udpCounted
  obtain ⟨ipMtu, tcp, tcpKey, cookieKey, udp, limit, started⟩ :=
    startSettings_asked start initial tcpRows.val udpRows.val queues
  obtain ⟨device, expiry⟩ := startSettings_device start initial tcpRows.val udpRows.val queues
  obtain ⟨link, low, high, ether⟩ := link_as_made start initial
  exact ⟨tcpRows.val, udpRows.val, queues,
    { asked :=
        { device, ipMtu, expiry
          messages := (Nat.sub_add_cancel ((show 4 ≤ 8 by omega).trans start.waiting)).symm
          link := ⟨_, _, link, low, high, ether⟩
          neighbours := rfl
          neighbours6 := rfl
          linkAnswers := rfl
          tcp, tcpKey, cookieKey, udp
          tcpAtOpen := p.storage.tcpMemory.atOpen.choose_spec
          tcpPlaces := ⟨tcpRows, tcpCounted, rfl, tcpEnough⟩
          udpPlaces := ⟨udpRows, udpCounted, rfl, udpEnough⟩
          udpAddresses := ⟨made.addrs, made.anyIp, made.s6, made.s4⟩
          udpBootstrap := made.boot
          udpAtOpen := p.storage.udpMemory.atOpen.choose_spec
          udpQueues
          udpKey := made.ephemeralKey
          udpFacts := start_udpFacts initial
          receiveLimit := limit
          started }
      link }⟩

/-- **The start clause for the stack that runs.** A network the public constructors made has settings
that are as asked, at the offsets of this code, with the address and the reachable time of the run. -/
theorem made_as_run (start : PublicNetStart p state) : ∃ s, MadeAsRun codeOffsets start s :=
  let ⟨_, initial, _⟩ := public_net_constructed_reached start
  let ⟨_, _, _, run⟩ := startSettings_made start initial
  ⟨_, run⟩

theorem made_as_asked (start : PublicNetStart p state) : ∃ s, MadeAsAsked codeOffsets start s :=
  let ⟨s, run⟩ := made_as_run start
  ⟨s, run.asked⟩

#print axioms startSettings_asked
#print axioms startSettings_device
#print axioms link_as_made
#print axioms made_as_run
#print axioms made_as_asked

end StackAccept
