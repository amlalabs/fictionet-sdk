import StackProofs.Top.Glue.PollOwnedUdpNativeAdd
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor

open Aeneas Aeneas.Std Result fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Two successful public calls with distinct UDP handles and the actual
entry readback identifying each returned socket. -/
structure StandardOwnedUdpPair
    (ss s₁ s₂ : AppVecSockets) (a b : sockets.UdpHandle) : Prop where
  first : sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss =
    ok (.Ok a, s₁)
  second : sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₁ =
    ok (.Ok b, s₂)
  firstRow : a.row = 0#u32
  secondRow : b.row = 1#u32
  distinct : a ≠ b
  count : s₂.udp.count = 2#usize
  native : s₂.udp.udp = ss.udp.udp
  payload4Max : s₂.udp.payload4_max = ss.udp.payload4_max
  entries : s₂.udp.entries.slice.val =
    [{ sockets.UdpEntry.EMPTY with tag := a.tag, generation := 1#u32, state := .Named },
     { sockets.UdpEntry.EMPTY with tag := b.tag, generation := 1#u32, state := .Named }]
  idle : OwnedSocketIdle s₂

/-- Two actual `add_udp` calls from the standard owned setup return handles
for its two named entries. -/
theorem standard_owned_add_udp_pair {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {mtu : U32} {ss : AppVecSockets}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss) :
    ∃ (a b : sockets.UdpHandle) (s₁ s₂ : AppVecSockets), StandardOwnedUdpPair ss s₁ s₂ a b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, count, _, rows, _, initial, _, _, _, _, idle⟩ := start
  obtain ⟨u₁, u₂, a, b, adds⟩ := owned_udp_two_adds ss.udp rows count initial
  obtain ⟨entries₂, rfl⟩ : ∃ e, u₂ = { ss.udp with entries := e, count := 2#usize } := ⟨_, adds.secondFields⟩
  let s₁ : AppVecSockets := { ss with udp := u₁ }
  have distinct : a ≠ b := fun equal => by
    have row := congrArg sockets.UdpHandle.row equal
    rw [adds.firstRow, adds.secondRow] at row
    exact (by decide : (0#u32 : U32) ≠ 1#u32) row
  exact ⟨a, b, s₁, _, ⟨socketSet_add_udp_of_add adds.first, socketSet_add_udp_of_add (before := s₁) adds.second,
    adds.firstRow, adds.secondRow, distinct, rfl, rfl, rfl, adds.secondEntries,
    ⟨idle.tcpDeferred, idle.tcpReports, idle.udpDeferred, idle.udpError, idle.generation, idle.tcpIdle, idle.tcpFacade⟩⟩⟩

/-- Each of the two adds is the native scan from row zero. The physical
capacity is two throughout, and the occupied table holds before the first add,
between the two, and after the second. -/
theorem standard_owned_udp_pair_occupied {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {mtu : U32} {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss) (pair : StandardOwnedUdpPair ss s₁ s₂ a b) :
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) ss.udp 2#usize ∧
    UdpAddScan (vecUdpSocketsMemory .Off) 2#usize ss.udp 0#usize (.Ok a) s₁.udp ∧
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) s₁.udp 2#usize ∧
    UdpAddScan (vecUdpSocketsMemory .Off) 2#usize s₁.udp 0#usize (.Ok b) s₂.udp ∧
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) s₂.udp 2#usize := by
  obtain ⟨row, rowsNow, _, _, unsent, _⟩ := standard_owned_udp_initial_rows start
  obtain ⟨_, _, _, _, _, _, _, _, _, _, count, _, rows, _, initial, _⟩ := start
  have table := owned_udp_unused_occupied ss.udp rows count initial (by
    intro r member
    rw [rowsNow] at member
    have same : r = row := by simpa using member
    rw [same, unsent])
  exact ⟨table, socketSet_two_udp_adds_occupied (vecUdpStorageLaws .Off).rows (vecUdpEntriesLawful .Off)
    table pair.first pair.second⟩

/-- The standard owned interface and socket constructors, followed by two
successful public UDP additions from the returned socket set. -/
theorem standard_owned_interface_and_udp_pair
    {D : Type} (driver : device.Device D) (dev : D)
    (address : Option (Array U8 6#usize)) (sources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (now : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    {caps : device.DeviceCapabilities} {medium : fictionet_layer_link.Medium} {mac : Array U8 6#usize}
    (capabilities : driver.capabilities dev = ok caps)
    (linkConfig : iface.link_of caps address = ok (medium, mac, 1500#usize))
    (valid : LinkEffect.isInvalidEthAddress medium mac = false) :
    ∃ (s : iface.InterfaceOf 7172#usize 6000#usize) (ss s₁ s₂ : AppVecSockets) (a b : sockets.UdpHandle),
      iface.InterfaceOf.new 7172#usize 6000#usize driver address sources ports ipv4Ids dev now =
        ok (some s, dev) ∧ s.cx.device_ip_mtu = 1500#u32 ∧
      StandardOwnedSocketStart id tcpKey udpKey s.cx.device_ip_mtu ss ∧
      StandardOwnedUdpPair ss s₁ s₂ a b := by
  obtain ⟨s, ss, makesInterface, mtu, start⟩ := standard_owned_interface_and_sockets
    driver dev address sources ports ipv4Ids now id tcpKey udpKey capabilities linkConfig valid
  obtain ⟨a, b, s₁, s₂, pair⟩ := standard_owned_add_udp_pair start
  exact ⟨s, ss, s₁, s₂, a, b, makesInterface, mtu, start, pair⟩

/-- The public indexed lookup recovers each returned handle, and the
lookup used by UDP socket calls resolves each handle to its own row. -/
theorem standard_owned_udp_pair_lookup {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b) :
    sockets.SocketSet.udp_at vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₂ 0#usize = ok (some a) ∧
    sockets.SocketSet.udp_at vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₂ 1#usize = ok (some b) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) s₂.udp a = ok (.Ok 0#usize) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) s₂.udp b = ok (.Ok 1#usize) := by
  obtain ⟨first, second, firstRow, secondRow⟩ :=
    owned_udp_pair_lookup s₂.udp a b pair.firstRow pair.secondRow pair.entries
  exact ⟨first, second, firstRow, secondRow⟩

#print axioms StandardOwnedUdpPair
#print axioms standard_owned_add_udp_pair
#print axioms standard_owned_udp_pair_occupied
#print axioms standard_owned_interface_and_udp_pair
#print axioms standard_owned_udp_pair_lookup

end StackGlue.Poll
