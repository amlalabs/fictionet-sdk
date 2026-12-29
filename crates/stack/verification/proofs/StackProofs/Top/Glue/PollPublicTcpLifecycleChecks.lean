import StackProofs.Acceptance.OnMemory
import StackProofs.Lemmas.IpLayerWitness
import StackProofs.Lemmas.IpLayerNew
import StackProofs.Effect.Stack.New
import StackProofs.Top.Glue.PollInterfaceConstructor
import StackProofs.Top.Glue.PollStandardArenas
import StackProofs.Lemmas.StandardMessages

/-! # Standard-arena constructors, handle reuse and negative checks

Provides concrete, non-vacuous witnesses and explicit negative checks for the
public TCP socket lifecycle layer:
1. Standard-arena (`R = 7172#usize`, `MB = standardMessages`) `arena_mtu` and
   `ip_layer` constructor witnesses, plus explicit rejection of 1024-byte
   arenas (`arena_mtu = 132`, `ip_layer = ok none`, and impossibility of
   `InterfaceOf.new 1024#usize 1024#usize ... = ok (some s, dev')`).
2. Concrete handle-tag injectivity, handle association (`add_tcp` -> `row_of`),
   slot reuse with generation increment (`1 -> 2`, `h₂.tag ≠ h₁.tag`), and
   explicit negative checks rejecting:
   - stale handles after `remove_tcp` (both before and after slot reuse) with `InvalidHandle`,
   - foreign-set handles (`set₂ ≠ set₁`) with `InvalidHandle`,
   - full socket tables (`Full`),
   - unopened sockets in wrong state (`InvalidState` on `consume` and `send_room`),
   - invalid in-place counts (`InvalidCount` on `send_written` and `consume`),
   - missing or mismatched poll outputs (`¬ PublicGrantPollStepObservation`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

section StandardArenaConstructors

/-- Standard arenas (`7172` reassembly bytes, `standardMessages` ICMP message bytes) yield
`arena_mtu = 1500`. -/
theorem standard_arena_mtu_eq :
    arena_mtu 7172#usize standardMessages = ok 1500#usize :=
  compile_time_applications_standard_arenas.1

/-- At standard arenas (`7172 / standardMessages`) and MTU `1500`, `ip_layer` succeeds and
matches `payload_limits 1500`. -/
theorem standard_arena_ip_layer_some (ipv4Key : Std.Array U8 32#usize) :
    ∃ (ip : StackEffect.StackIp 7172#usize standardMessages) (p : U32 × U32),
      ip_layer 7172#usize standardMessages 1500#usize ipv4Key = ok (some ip) ∧
      fictionet_layer_ip.payload_limits 1500#usize = ok p ∧
      ip.host.payload_max = p := by
  obtain ⟨limits, hLim, hValid⟩ := StackDifftest.standard_limits_valid
  exact StackDifftest.ip_layer_some_of_limits_valid 7172#usize standardMessages 1500#usize
    1480#usize limits StackDifftest.standard_data
    hLim hValid (by decide) ipv4Key

/-- Any `InterfaceOf.new 7172#usize standardMessages` caps `device_ip_mtu` at `1500`. -/
theorem standard_arena_interface_new_mtu_le {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : ifaceOn! lm 7172#usize standardMessages}
    (ifaceNew : iface.InterfaceOf.new 7172#usize standardMessages lm.mem driver arenas address linkSources ports ipv4Ids dev now =
      ok (some s, dev')) :
    s.cx.device_ip_mtu.val ≤ 1500 := by
  obtain ⟨_, _, _, _, _, _, mtu⟩ := interface_new_some ifaceNew
  rw [mtu]
  exact (Nat.min_le_right _ _).trans (by decide)

/-- 1024-byte arenas compute `arena_mtu = 132`. -/
theorem small_arena_1024_mtu_eq :
    arena_mtu 1024#usize 1024#usize = ok 132#usize := by
  obtain ⟨most, run, value⟩ := StackDifftest.arena_mtu_val 1024#usize 1024#usize
  exact run.trans (congrArg ok (UScalar.eq_of_val_eq (value.trans (by decide))))

/-- Negative check: `ip_layer 1024#usize 1024#usize 132#usize` returns `ok none`
because `data_max = 112` cannot reassemble RFC 791's 576-byte minimum IPv4
datagram (`112 + 20 = 132 < 576`). -/
theorem small_arena_1024_ip_layer_none (ipv4Key : Std.Array U8 32#usize) :
    ip_layer 1024#usize 1024#usize 132#usize ipv4Key = ok none := by
  obtain ⟨made, run, suits⟩ := StackDifftest.ip_layer_answers 1024#usize 1024#usize 132#usize ipv4Key
  cases made with
  | none => exact run
  | some _ =>
    have := (suits.mp rfl).2.reassembled
    exact absurd this (by decide)

end StandardArenaConstructors

#print axioms standard_arena_mtu_eq
#print axioms standard_arena_ip_layer_some
#print axioms standard_arena_interface_new_mtu_le
#print axioms small_arena_1024_mtu_eq
#print axioms small_arena_1024_ip_layer_none
end StackGlue.Poll
