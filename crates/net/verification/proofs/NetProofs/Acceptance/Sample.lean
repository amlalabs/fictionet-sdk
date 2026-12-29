import NetProofs.Acceptance.NewNetwork
import NetProofs.Acceptance.StartReads
import StackProofs.Lemmas.IpLayerAnswers
import StackProofs.Lemmas.StandardMessages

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

abbrev R0 : Usize := 7172#usize
abbrev M0 : Usize := standardMessages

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
abbrev sample (acquire : Bool) (caps : device.DeviceCapabilities) : PublicProfile :=
  heapOf acquire R0 M0 (quiet caps) (noHeap_grows Unit)

/-- One connection, one UDP socket and three neighbours of each family. -/
def few : NetLimits where
  tcp := { connections := 1#usize, receive_bytes := 1024#usize, send_bytes := 512#usize, runs := 4#usize,
           early_runs := 4#usize, resets := 4#usize }
  udp := { sockets := 1#usize, entries := 2#usize, payload_bytes := 1500#usize }
  neighbors := .Set 3#usize

abbrev sizes : sockets.layout.SocketConfig := sizesOf few

/-- A builder on bare IP, with these secrets and limits. -/
def plain (acquire : Bool) : Builder Unit acquire R0 M0 := ⟨.Ip, zeroSecrets, few, none, 1500#usize, ()⟩
abbrev addressed (hardware : fictionet_net.address.HardwareAddress) : Builder Unit false R0 M0 :=
  { plain false with hardware := hardware }
abbrev limited (limits : NetLimits) : Builder Unit false R0 M0 := { plain false with limits := limits }

theorem keys_differ : key 0#u8 ≠ key 1#u8 := by
  intro same
  exact absurd (congrArg (·.val) same) (by decide)

theorem arena_most : arena_mtu R0 M0 = ok 1500#usize := by
  obtain ⟨most, run, val⟩ := StackDifftest.arena_mtu_val R0 M0
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (val.trans (by decide)))

/-- The standard arenas serve a bare IP device of 1500 octets. -/
theorem serves_bare : Serves R0 M0 (bareCaps 1500#usize) .Ip := by
  refine ⟨1500, 1500#usize, ⟨_, arena_most, rfl⟩, arena_most, by decide, by decide, by decide, ?_, ?_⟩
  · rintro _ _ ⟨⟩
  · rintro ⟨⟩

/-- And not one whose links carry 60 octets. -/
theorem serves_no_short : ¬ Serves R0 M0 (bareCaps 60#usize) .Ip := by
  rintro ⟨mtu, _, ⟨most, mostRun, uses⟩, -, large, -⟩
  cases Library.ok_inj (mostRun.symm.trans arena_most)
  simp at uses
  omega

/-- A station's address, and one of a group. -/
def station : fictionet_net.address.HardwareAddress := .Ethernet (Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8])
def group : fictionet_net.address.HardwareAddress := .Ethernet (Array.make 6#usize [1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8])

theorem serves_ether : Serves R0 M0 (etherCaps 1000#usize) station := by
  refine ⟨986, 1500#usize, ⟨_, arena_most, rfl⟩, arena_most, by decide, by decide, by decide, ?_,
    fun _ => ⟨_, rfl⟩⟩
  rintro a - ⟨⟩
  exact ⟨⟨2#u8, by decide, by decide⟩, 2#u8, by decide, by decide⟩

theorem serves_no_group : ¬ Serves R0 M0 (etherCaps 1000#usize) group := by
  rintro ⟨_, _, _, _, _, _, _, own, -⟩
  obtain ⟨⟨first, is, even⟩, _⟩ := own _ rfl rfl
  cases is
  revert even; decide

/-- An Ethernet device is not served without a station's address. -/
theorem serves_no_ether_bare : ¬ Serves R0 M0 (etherCaps 1000#usize) .Ip := by
  rintro ⟨_, _, _, _, _, _, _, _, addressed⟩
  obtain ⟨_, is⟩ := addressed rfl
  cases is

/-- Limits that a network can have. -/
structure Good (limits : NetLimits) : Prop where
  taken : Taken limits
  fits : Fits limits
  numbered : RowsNumbered (sizesOf limits)

theorem few_good : Good few := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Taken neighboursFor few fictionet_layer_link.nd.ROUTERS6; simp only [UScalar.ofNatCore_val_eq]; scalar_tac
  · unfold Fits noticesFor neighboursFor few; simp only [UScalar.ofNatCore_val_eq]; scalar_tac
  · unfold RowsNumbered sizesOf few; simp only [UScalar.ofNatCore_val_eq]; scalar_tac

/-! ## The heap -/

/-- A log without a refusal. -/
abbrev Grants := { events : List Event // .refused ∉ events }

/-- A heap that grants every request. Its state is its log, and has no place for a refusal: so none is in the log
of any builder's run on it. -/
def generous : fictionet_net.iface.heap.Heap Grants Unit where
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
variable {A : Type} {acquire : Bool} {R MB : Usize} {caps : device.DeviceCapabilities} {b : Builder A acquire R MB}
  {events : List Event} {T : Type} {answer : core.result.Result T NetError}

/-- A device that does not serve is told, whatever else is wrong. -/
theorem no_device (right : Answers caps b events answer) (no : ¬ Serves R MB caps b.hardware) : answer = .Err .Device := by
  unfold Answers at right
  split at right <;> first | rfl | exact absurd right.1 no | exact right.elim

/-- With nothing wrong, and no refusal, there is a network. -/
theorem nothing_wrong (right : Answers caps b events answer) (serves : Serves R MB caps b.hardware)
    (good : Good b.limits) (granted : .refused ∉ events) : ∃ net, answer = .Ok net := by
  unfold Answers at right
  split at right
  · exact ⟨_, rfl⟩
  · exact absurd serves right.1
  · exact absurd good.taken right.2.1
  · exact absurd good.fits right.2.2.1
  · exact absurd right.2.2.2.1 granted
  · exact absurd good.numbered right.2.2.2.1
  · exact right.elim
end

/-! ## What must work, worked -/

variable {make : Makers.{1}} (meets : NewNetworkMeets make)
include meets

/-- What the statement says of a run on the generous heap. -/
theorem on_generous {acquire : Bool} (caps : device.DeviceCapabilities) (b : Builder Unit acquire R0 M0)
    (now : time.Instant) : Builds (quiet caps) (noHeap_grows Unit) (fun h : Grants => h.1) b caps nothing () false now
      (make.build (quiet caps) generous (noHeap Unit) b nothing () false now) :=
  meets.build R0 M0 (quiet caps) generous _ generous_keeps _ (noHeap_grows Unit) b nothing () false caps rfl now

/-- On a device that is served there is a network. -/
theorem network {acquire : Bool} {caps : device.DeviceCapabilities} {b : Builder Unit acquire R0 M0}
    (serves : Serves R0 M0 caps b.hardware) (good : Good b.limits) (now : time.Instant) :
    ∃ (net : Network (sample acquire caps)) (h : Grants),
      make.build (quiet caps) generous (noHeap Unit) b nothing () false now = ok (.Ok net, h, false) := by
  obtain ⟨answer, h, events, run, logged, right, -⟩ := on_generous meets caps b now
  obtain ⟨net, rfl⟩ := nothing_wrong right serves good (none_refused logged)
  exact ⟨net, h, run⟩

/-- The network of a run stands on new memory and is a start on the settings asked for. -/
theorem started {acquire : Bool} {caps : device.DeviceCapabilities} {b : Builder Unit acquire R0 M0}
    {now : time.Instant} {net : Network (sample acquire caps)} {h : Grants}
    (run : make.build (quiet caps) generous (noHeap Unit) b nothing () false now = ok (.Ok net, h, false)) :
    ∃ (link : HeapLink) (memory : MemoryOf (sample acquire caps)), NewLinkMemory b.limits link ∧
      NewMemory (sizesOf b.limits) () memory ∧
      ∃ start : PublicNetStart (sample acquire caps) (stateOf (p := sample acquire caps) net false),
        OnSettings b link memory false now start := by
  obtain ⟨answer, _, _, ran, -, -, starts⟩ := on_generous meets caps b now
  obtain ⟨link, memory, newLink, new, -, start, on⟩ := starts net (Prod.mk.inj (Library.ok_inj (ran.symm.trans run))).1
  exact ⟨link, memory, newLink, new, start, on⟩

/-- One state that is a start on both settings, at both times. -/
def Twice (caps : device.DeviceCapabilities) (one two : Builder Unit false R0 M0) (then_ after : time.Instant) : Prop :=
  ∃ (state : (sample false caps).State) (link link' : HeapLink) (first second : MemoryOf (sample false caps))
    (a b : PublicNetStart (sample false caps) state),
    OnSettings one link first false then_ a ∧ OnSettings two link' second false after b

omit meets in
/-- Two settings with one run give one state. -/
theorem twice (meets : NewNetworkMeets make) {caps : device.DeviceCapabilities} {one two : Builder Unit false R0 M0}
    {then_ after : time.Instant} (serves : Serves R0 M0 caps one.hardware) (good : Good one.limits)
    (alike : make.build (quiet caps) generous (noHeap Unit) one nothing () false then_ =
      make.build (quiet caps) generous (noHeap Unit) two nothing () false after) : Twice caps one two then_ after := by
  obtain ⟨net, _, run⟩ := network meets serves good then_
  obtain ⟨link, first, -, -, a, asked⟩ := started meets run
  obtain ⟨link', second, -, -, b, asked'⟩ := started meets (alike.symm.trans run)
  exact ⟨_, link, link', first, second, a, b, asked, asked'⟩

end NetAccept
