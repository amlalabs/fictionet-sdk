import NetProofs.Acceptance.NewNetwork
import NetProofs.Acceptance.StartReads

/-! # A device, settings and limits, to try a builder on

Everything here is concluded from `NewNetworkMeets make` itself, for whatever `make`: on what the
statement says must work, `make` made a network: the heap here (`generous`) never refuses. Two
settings with the same run then give one state that is a start on both (`Twice`), and
`StartReads.lean` says what no state is on two. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll SameVec

set_option autoImplicit false

namespace NetAccept

/-! ## The device and the settings -/

/-- A device that carries nothing. What it holds tells whether its frame was given back. -/
def quiet (caps : device.DeviceCapabilities) : device.Device Bool where
  receive := fun d _ => ok (none, d)
  release := fun _ => ok true
  transmit := fun d _ _ => ok (none, fun _ => d)
  send := fun d => ok d
  capabilities := fun _ => ok caps

abbrev bareCaps (mtu : Usize) : device.DeviceCapabilities := { medium := .Ip, max_transmission_unit := mtu, loopback := false }
abbrev etherCaps (mtu : Usize) : device.DeviceCapabilities :=
  { medium := .Ethernet, max_transmission_unit := mtu, loopback := false }

def key (x : U8) : Std.Array U8 32#usize := Array.repeat 32#usize x

/-- Every secret of zeros. -/
def zeroSecrets : NetSecrets :=
  { tcp_sequence_numbers := key 0#u8, tcp_ports := key 0#u8, udp_ports := key 0#u8, ipv4_identifications := key 0#u8,
    neighbor_times := key 0#u8, duplicate_address_nonces := key 0#u8 }

/-- The network that is tried. Its tables do not grow. -/
noncomputable abbrev sample (acquire : Bool) (caps : device.DeviceCapabilities) : PublicProfile :=
  heapOf acquire (quiet caps) (noHeap_grows Unit)

/-- Places for one connection and for one UDP socket, three neighbours of each family, packets of 1500 octets and four
ICMP messages. -/
def fewPlaces : NetCapacity Unit where
  tcp := 1#usize
  udp := 1#usize
  resets := 4#usize
  neighbors := .Set 3#usize
  packet_bytes := 1500#usize
  icmp_messages := 4#usize
  allocator := ()

/-- The limits of such a network. -/
def few : NetLimits := limitsOf fewPlaces

/-- A builder on bare IP, with these secrets and places, and one for lent memory. -/
def plain (acquire : Bool) : Builder (NetCapacity Unit) acquire := ⟨.Ip, zeroSecrets, none, 1500#usize, fewPlaces⟩
def lentPlain : Builder NetLimits false := ⟨.Ip, zeroSecrets, none, 1500#usize, few⟩
abbrev addressed (hardware : fictionet_net.address.HardwareAddress) : Builder (NetCapacity Unit) false :=
  { plain false with hardware := hardware }
abbrev limited (places : NetCapacity Unit) : Builder (NetCapacity Unit) false := { plain false with memory := places }

theorem keys_differ : key 0#u8 ≠ key 1#u8 := by
  intro same
  exact absurd (congrArg (·.val) same) (by decide)

/-- A bare IP device of 1500 octets is served. -/
theorem serves_bare : Serves (bareCaps 1500#usize) .Ip := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro _ _ ⟨⟩
  · rintro ⟨⟩

/-- And not one whose links carry 60 octets. -/
theorem serves_no_short : ¬ Serves (bareCaps 60#usize) .Ip :=
  fun serves => absurd serves.1 (by decide)

/-- A station's address, and one of a group. -/
def station : fictionet_net.address.HardwareAddress := .Ethernet (Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8])
def group : fictionet_net.address.HardwareAddress := .Ethernet (Array.make 6#usize [1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8])

theorem serves_ether : Serves (etherCaps 1000#usize) station := by
  refine ⟨by decide, ?_, fun _ => ⟨_, rfl⟩⟩
  rintro a - ⟨⟩
  exact ⟨⟨2#u8, by decide, by decide⟩, 2#u8, by decide, by decide⟩

theorem serves_no_group : ¬ Serves (etherCaps 1000#usize) group := by
  rintro ⟨_, own, -⟩
  obtain ⟨⟨first, is, even⟩, _⟩ := own _ rfl rfl
  cases is
  revert even; decide

/-- An Ethernet device is not served without a station's address. -/
theorem serves_no_ether_bare : ¬ Serves (etherCaps 1000#usize) .Ip := by
  rintro ⟨_, _, addressed⟩
  obtain ⟨_, is⟩ := addressed rfl
  cases is

/-- Limits that a network can have. -/
structure Good (limits : NetLimits) : Prop where
  taken : Taken limits
  fits : Fits limits
  numbered : RowsNumbered limits

theorem few_good : Good few := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Taken neighboursFor few limitsOf fewPlaces StackAccept.UdpBuffersFit defaultTcp defaultUdp
      fictionet_layer_link.nd.ROUTERS6
    simp only [UScalar.ofNatCore_val_eq, Slice.from_val, List.forall_mem_singleton]
    scalar_tac
  · unfold Fits noticesFor neighboursFor messageBytesFor endBytesFor reassemblyFor dataFor eachOf few limitsOf fewPlaces
    simp [UScalar.ofNatCore_val_eq]
    scalar_tac
  · unfold RowsNumbered eachOf few limitsOf fewPlaces
    simp [UScalar.ofNatCore_val_eq]
    scalar_tac

/-- `fewPlaces`, with none for a UDP socket. -/
def noUdp : NetCapacity Unit := { fewPlaces with udp := 0#usize }

theorem no_udp_good : Good (limitsOf noUdp) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Taken neighboursFor noUdp limitsOf fewPlaces StackAccept.UdpBuffersFit defaultTcp defaultUdp
      fictionet_layer_link.nd.ROUTERS6
    simp only [UScalar.ofNatCore_val_eq, Slice.from_val, List.forall_mem_singleton]
    scalar_tac
  · unfold Fits noticesFor neighboursFor messageBytesFor endBytesFor reassemblyFor dataFor eachOf noUdp limitsOf fewPlaces
    simp [UScalar.ofNatCore_val_eq]
    scalar_tac
  · unfold RowsNumbered eachOf noUdp limitsOf fewPlaces
    simp [UScalar.ofNatCore_val_eq]
    scalar_tac

/-! ## The heap -/

/-- A log without a refusal. -/
abbrev Grants := { events : List Event // .refused ∉ events }

/-- A heap that grants every request. Its state is its log, and has no place for a refusal: so none is in the log
of any builder's run on it. -/
def generous : fictionet_net.iface.heap.Heap Grants Unit where
  LATER := ok true
  places := fun {T} _ h n value => ok (some (same value n), ⟨h.1 ++ [.granted T n], by simp [h.2]⟩)
  room := fun {T} h n => ok (some ⟨alloc.vec.Vec.new T, n⟩, ⟨h.1 ++ [.granted T n], by simp [h.2]⟩)
  grow := fun h table _ => ok (false, h, table)
  give_back := fun h held => ok ⟨h.1 ++ [.back held], by simp [h.2]⟩

theorem generous_keeps : Keeps generous (·.1) where
  places _ _ _ n value := .inl ⟨_, _, rfl, same_val value n, rfl⟩
  room _ _ := .inl ⟨_, rfl, rfl⟩
  give_back _ _ := ⟨_, rfl, rfl⟩

/-- The program's own calls, for heaps whose states live where the states of `generous` do. -/
abbrev calls : Makers.{1} := native

/-- Nothing was asked yet. -/
def nothing : Grants := ⟨[], by simp⟩

theorem none_refused {h : Grants} {events : List Event} (logged : h.1 = nothing.1 ++ events) : .refused ∉ events :=
  fun is => h.2 (by rw [logged]; exact List.mem_append_right _ is)

/-! ## What must be answered -/

section
variable {A : Type} {acquire : Bool} {caps : device.DeviceCapabilities} {b : Builder A acquire}
  {limits : NetLimits} {events : List Event} {T : Type} {answer : core.result.Result T NetError}

/-- A device that does not serve is told, whatever else is wrong. -/
theorem no_device (right : Answers caps b limits events answer) (no : ¬ Serves caps b.hardware) : answer = .Err .Device := by
  unfold Answers at right
  split at right <;> first | rfl | exact absurd right.1 no | exact right.elim

/-- With nothing wrong, and no refusal, there is a network. -/
theorem nothing_wrong (right : Answers caps b limits events answer) (serves : Serves caps b.hardware)
    (good : Good limits) (granted : .refused ∉ events) : ∃ net, answer = .Ok net := by
  unfold Answers at right
  split at right
  · exact ⟨_, rfl⟩
  · exact absurd serves right.1
  · exact absurd good.taken right.2.1
  · exact absurd good.fits right.2.1
  · exact absurd right.2.2.2.1 granted
  · exact absurd good.numbered right.2.2.2.1
  · exact right.elim
end

/-! ## What must work, worked -/

variable {make : Makers.{1}} (meets : NewNetworkMeets make)
include meets

/-- What the statement says of a run on the generous heap. -/
theorem on_generous {acquire : Bool} (caps : device.DeviceCapabilities) (b : Builder (NetCapacity Unit) acquire)
    (now : fictionet_core.Time) : Builds (quiet caps) (noHeap_grows Unit) (fun h : Grants => h.1) b (limitsOf b.memory) caps nothing ((), (), ()) false now
      (make.build (quiet caps) generous (noHeap Unit) b nothing ((), (), ()) false now) :=
  meets.build (quiet caps) generous _ generous_keeps _ (noHeap_grows Unit) b nothing ((), (), ()) false caps rfl now

/-- On a device that is served there is a network. -/
theorem network {acquire : Bool} {caps : device.DeviceCapabilities} {b : Builder (NetCapacity Unit) acquire}
    (serves : Serves caps b.hardware) (good : Good (limitsOf b.memory)) (now : fictionet_core.Time) :
    ∃ (net : Network (sample acquire caps)) (h : Grants),
      make.build (quiet caps) generous (noHeap Unit) b nothing ((), (), ()) false now = ok (.Ok net, h, false) := by
  obtain ⟨answer, h, events, run, logged, right, -⟩ := on_generous meets caps b now
  obtain ⟨net, rfl⟩ := nothing_wrong right serves good (none_refused logged)
  exact ⟨net, h, run⟩

/-- The network of a run stands on new memory and is a start on the settings asked for. -/
theorem started {acquire : Bool} {caps : device.DeviceCapabilities} {b : Builder (NetCapacity Unit) acquire}
    {now : fictionet_core.Time} {net : Network (sample acquire caps)} {h : Grants}
    (run : make.build (quiet caps) generous (noHeap Unit) b nothing ((), (), ()) false now = ok (.Ok net, h, false)) :
    ∃ (link : HeapLink) (ip : HeapIp Unit fictionet_net.iface.heap.NoHeap) (memory : MemoryOf (sample acquire caps)), NewLinkMemory (limitsOf b.memory) link ∧
      NewIpMemory (noHeap Unit) (limitsOf b.memory) () ip ∧ NewMemory (noHeap Unit) (limitsOf b.memory) ((), ()) memory ∧
      ∃ start : PublicNetStart (sample acquire caps) (stateOf (p := sample acquire caps) net false),
        OnSettings b (limitsOf b.memory) link ip memory false now start := by
  obtain ⟨answer, _, _, ran, -, -, starts⟩ := on_generous meets caps b now
  obtain ⟨link, ip, memory, newLink, newIp, new, -, start, on⟩ := starts net (Prod.mk.inj (Library.ok_inj (ran.symm.trans run))).1
  exact ⟨link, ip, memory, newLink, newIp, new, start, on⟩

/-- One state that is a start on both settings, at both times. -/
def Twice (caps : device.DeviceCapabilities) (one two : Builder (NetCapacity Unit) false) (then_ after : fictionet_core.Time) : Prop :=
  ∃ (state : (sample false caps).State) (link link' : HeapLink) (ip ip' : HeapIp Unit fictionet_net.iface.heap.NoHeap)
    (first second : MemoryOf (sample false caps))
    (a b : PublicNetStart (sample false caps) state),
    OnSettings one (limitsOf one.memory) link ip first false then_ a ∧
      OnSettings two (limitsOf two.memory) link' ip' second false after b

omit meets in
/-- Two settings with one run give one state. -/
theorem twice (meets : NewNetworkMeets make) {caps : device.DeviceCapabilities} {one two : Builder (NetCapacity Unit) false}
    {then_ after : fictionet_core.Time} (serves : Serves caps one.hardware) (good : Good (limitsOf one.memory))
    (alike : make.build (quiet caps) generous (noHeap Unit) one nothing ((), (), ()) false then_ =
      make.build (quiet caps) generous (noHeap Unit) two nothing ((), (), ()) false after) : Twice caps one two then_ after := by
  obtain ⟨net, _, run⟩ := network meets serves good then_
  obtain ⟨link, ip, first, -, -, -, a, asked⟩ := started meets run
  obtain ⟨link', ip', second, -, -, -, b, asked'⟩ := started meets (alike.symm.trans run)
  exact ⟨_, link, link', ip, ip', first, second, a, b, asked, asked'⟩

end NetAccept
