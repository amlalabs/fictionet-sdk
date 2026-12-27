import NetProofs.Acceptance.NewNetwork
import NetProofs.Acceptance.StartReads
import StackProofs.Lemmas.IpLayerAnswers
import IpLayer.Top.DataIn

/-! # A device, settings and limits, to try a builder on

Everything here is concluded from `NewNetworkMeets make` itself, for whatever `make`: on what the
statement says must work, and where the allocator gives the memory, `make` made a network. Two
settings with the same run then give one state that is a start on both (`Twice`), and
`StartReads.lean` says what no state is on two. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

/-! ## The device and the settings -/

abbrev R0 : Usize := 7172#usize
abbrev M0 : Usize := 6000#usize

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

/-- One connection and one UDP socket. -/
def few : NetLimits where
  tcp := { connections := 1#usize, receive_bytes := 1024#usize, send_bytes := 512#usize, runs := 4#usize,
           early_runs := 4#usize, resets := 4#usize }
  udp := { sockets := 1#usize, entries := 2#usize, payload_bytes := 1500#usize }

abbrev sizes : sockets.layout.SocketConfig := sizesOf few

/-- A builder on bare IP, with these secrets and limits. -/
def plain (acquire : Bool) : Builder acquire R0 M0 := ⟨.Ip, zeroSecrets, few, none, 1500#usize⟩
abbrev addressed (hardware : fictionet_net.wire.HardwareAddress) : Builder false R0 M0 :=
  { plain false with hardware := hardware }
abbrev limited (limits : NetLimits) : Builder false R0 M0 := { plain false with limits := limits }

theorem keys_differ : key 0#u8 ≠ key 1#u8 := by
  intro same
  exact absurd (congrArg (·.val) same) (by decide)

theorem arena_most : arena_mtu R0 M0 = ok 1500#usize := by
  obtain ⟨most, run, val⟩ := StackDifftest.arena_mtu_val R0 M0
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (val.trans (by decide)))

theorem arena_data : fictionet_layer_ip.memory.data_in R0 fictionet_layer_ip.reasm.SLOTS = ok 1480#usize := by
  obtain ⟨data, run, val⟩ := IpEffect.data_in_val R0
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (val.trans (by decide)))

/-- The standard arenas serve a bare IP device of 1500 octets. -/
theorem serves_bare : Serves R0 M0 (bareCaps 1500#usize) .Ip := by
  refine ⟨1500, 1480#usize, ⟨_, arena_most, rfl⟩, arena_data, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rintro _ _ ⟨⟩
  · rintro ⟨⟩

/-- And not one whose links carry 60 octets. -/
theorem serves_no_short : ¬ Serves R0 M0 (bareCaps 60#usize) .Ip := by
  rintro ⟨mtu, data, ⟨most, mostRun, uses⟩, -, large, -⟩
  cases Library.ok_inj (mostRun.symm.trans arena_most)
  simp at uses
  omega

/-- A station's address, and one of a group. -/
def station : fictionet_net.wire.HardwareAddress := .Ethernet (Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8])
def group : fictionet_net.wire.HardwareAddress := .Ethernet (Array.make 6#usize [1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8])

theorem serves_ether : Serves R0 M0 (etherCaps 1000#usize) station := by
  refine ⟨986, 1480#usize, ⟨_, arena_most, rfl⟩, arena_data, by decide, by decide, by decide, by decide, ?_,
    fun _ => ⟨_, rfl⟩⟩
  rintro a - ⟨⟩
  exact ⟨⟨2#u8, by decide, by decide⟩, 2#u8, by decide, by decide⟩

theorem serves_no_group : ¬ Serves R0 M0 (etherCaps 1000#usize) group := by
  rintro ⟨_, _, _, _, _, _, _, _, own, -⟩
  obtain ⟨⟨first, is, even⟩, _⟩ := own _ rfl rfl
  cases is
  revert even; decide

/-- An Ethernet device is not served without a station's address. -/
theorem serves_no_ether_bare : ¬ Serves R0 M0 (etherCaps 1000#usize) .Ip := by
  rintro ⟨_, _, _, _, _, _, _, _, _, addressed⟩
  obtain ⟨_, is⟩ := addressed rfl
  cases is

/-- Limits that a network can have. -/
structure Good (limits : NetLimits) : Prop where
  taken : Taken (sizesOf limits)
  fits : Fits (sizesOf limits)
  numbered : RowsNumbered (sizesOf limits)

theorem few_good : Good few := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Taken sizesOf few; simp only [UScalar.ofNatCore_val_eq]; scalar_tac
  · unfold Fits sizesOf few; simp only [UScalar.ofNatCore_val_eq]; scalar_tac
  · unfold RowsNumbered sizesOf few; simp only [UScalar.ofNatCore_val_eq]; scalar_tac

/-! ## What must be answered -/

section
variable {acquire : Bool} {R MB : Usize} {caps : device.DeviceCapabilities} {b : Builder acquire R MB}
  {T : Type} {answer : core.result.Result T NetError}

/-- A device that does not serve is told, whatever else is wrong. -/
theorem no_device (right : Answers caps b answer) (no : ¬ Serves R MB caps b.hardware) : answer = .Err .Device := by
  unfold Answers at right
  split at right <;> first | rfl | exact absurd right.1 no | exact right.elim

/-- With nothing wrong, and room, there is a network. -/
theorem nothing_wrong (right : Answers caps b answer) (serves : Serves R MB caps b.hardware)
    (good : Good b.limits) (room : Room (sizesOf b.limits)) : ∃ net, answer = .Ok net := by
  unfold Answers at right
  split at right
  · exact ⟨_, rfl⟩
  · exact absurd serves right
  · exact absurd good.taken right.2
  · exact absurd good.fits right.2.2
  · exact absurd ⟨room, good.numbered⟩ right.2.2.2
  · exact right.elim
end

/-! ## What must work, worked -/

variable {make : Makers} (meets : NewNetworkMeets make)
include meets

/-- On a device that is served, and where the allocator gives the memory, there is a network. -/
theorem network {acquire : Bool} {caps : device.DeviceCapabilities} {b : Builder acquire R0 M0}
    (serves : Serves R0 M0 caps b.hardware) (good : Good b.limits) (room : Room (sizesOf b.limits)) (now : time.Instant) :
    ∃ net : Network (heapOf acquire R0 M0 (quiet caps)), make.build (quiet caps) b false now = ok (.Ok net, false) := by
  obtain ⟨answer, run, right, -⟩ := meets.build R0 M0 (quiet caps) b false caps rfl now
  obtain ⟨net, rfl⟩ := nothing_wrong right serves good room
  exact ⟨net, run⟩

/-- The network of a run stands on new memory and is a start on the settings asked for. -/
theorem started {acquire : Bool} {caps : device.DeviceCapabilities} {b : Builder acquire R0 M0} {now : time.Instant}
    {net : Network (heapOf acquire R0 M0 (quiet caps))}
    (run : make.build (quiet caps) b false now = ok (.Ok net, false)) :
    ∃ memory : MemoryOf (heapOf acquire R0 M0 (quiet caps)), NewMemory (sizesOf b.limits) memory ∧
      ∃ start : PublicNetStart (heapOf acquire R0 M0 (quiet caps)) (stateOf net false),
        OnSettings b memory false now start := by
  obtain ⟨answer, ran, -, starts⟩ := meets.build R0 M0 (quiet caps) b false caps rfl now
  exact starts net (Prod.mk.inj (Library.ok_inj (ran.symm.trans run))).1

/-- One state that is a start on both settings, at both times. -/
def Twice (caps : device.DeviceCapabilities) (one two : Builder false R0 M0) (then_ after : time.Instant) : Prop :=
  ∃ (state : (heapOf false R0 M0 (quiet caps)).State) (first second : MemoryOf (heapOf false R0 M0 (quiet caps)))
    (a b : PublicNetStart (heapOf false R0 M0 (quiet caps)) state),
    OnSettings one first false then_ a ∧ OnSettings two second false after b

omit meets in
/-- Two settings with one run give one state. -/
theorem twice (meets : NewNetworkMeets make) {caps : device.DeviceCapabilities} {one two : Builder false R0 M0}
    {then_ after : time.Instant} (serves : Serves R0 M0 caps one.hardware) (good : Good one.limits)
    (room : Room (sizesOf one.limits))
    (alike : make.build (quiet caps) one false then_ = make.build (quiet caps) two false after) :
    Twice caps one two then_ after := by
  obtain ⟨net, run⟩ := network meets serves good room then_
  obtain ⟨first, -, a, asked⟩ := started meets run
  obtain ⟨second, -, b, asked'⟩ := started meets (alike.symm.trans run)
  exact ⟨_, first, second, a, b, asked, asked'⟩

end NetAccept
