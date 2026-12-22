import StackProofs.Top.Glue.PollAnyIpClass4
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollNativeIpAdmissionRoute4
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4

/-! # With `any_ip` off, or with no IPv4 route, the host takes in no IPv4 address

Then the native class of a datagram's addresses is the one of the configured host, a source the
host sends from is its own, and a held datagram is read as with `any_ip` off. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open scoped Classical
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4}

/-- No route, or `any_ip` off: nothing is taken in. -/
theorem takes4_none {host : StackHost R MB} (config : host.config = c)
    (routes : host.routes4.val.take host.routes4_len.val = r4)
    (plain4 : c.any_ip = false ∨ r4 = []) (address : U32) :
    (ipAdmissionView host).takes4 address = false := by
  rcases plain4 with off | rfl
  · exact IpAdmissionView.takes4_off (by rw [← config] at off; exact off) address
  · have none_ : (ipAdmissionView host).routes4 = [] := routes
    simp [IpAdmissionView.takes4, none_, selectRoute4_nil]

/-- What these theorems read of the host: its settings and tables. -/
private theorem reads_of {host : StackHost R MB}
    (addr4 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok a ∧
      host.v4_len.val ≤ a.length ∧ a.val.take host.v4_len.val = e4)
    (addr6 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok a ∧
      host.v6_len.val ≤ a.length ∧ a.val.take host.v6_len.val = e6) :
    IpAdmissionReads (ipMem R MB) host (ipAdmissionView host) ∧ (ipAdmissionView host).addresses4 = e4 := by
  obtain ⟨a, read, fits, taken⟩ := addr4
  obtain rfl : a = host.v4.to_slice := (Library.ok_inj read).symm
  obtain ⟨a6, read6, fits6, _⟩ := addr6
  obtain rfl : a6 = host.v6.to_slice := (Library.ok_inj read6).symm
  exact ⟨ipAdmissionView_reads host (by simpa using fits) (by simpa using fits6),
    by simpa [ipAdmissionView] using taken⟩

/-- `addressed4_spec` for a host that takes in no IPv4 address. `c'` is its setting at any MTU. -/
theorem addressed4_none_taken (mem) (same : mem = ipMem R MB) {c' : Config}
    (valid : ConfigOk c' e4 e6 g4 g6) (host : StackHost R MB)
    (like : c' = { c with mtu := c'.mtu }) (config : host.config = c)
    (routes : host.routes4.val.take host.routes4_len.val = r4) (plain4 : c.any_ip = false ∨ r4 = [])
    (addr4 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok a ∧
      host.v4_len.val ≤ a.length ∧ a.val.take host.v4_len.val = e4)
    (addr6 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok a ∧
      host.v6_len.val ≤ a.length ∧ a.val.take host.v6_len.val = e6)
    (groupsLen : host.groups4_len.val ≤ 8) (groups : host.groups4.val.take host.groups4_len.val = g4)
    (source destination : U32) (link : fictionet_interface_packets.LinkCast) :
    v4.Host.addressed4 mem host source destination link ⦃ kind => kind =
      if SrcBad4 e4 c'.loopback source destination then .Not
      else if IsLocal4 e4 destination then final4F g4 destination .Ours link
      else if IsBcast4 e4 destination then .Broadcast
      else if IsGroup4 g4 destination then .Multicast
      else .Not ⦄ := by
  subst same
  obtain ⟨reads, held⟩ := reads_of (e6 := e6) addr4 addr6
  have settings : (ipAdmissionView host).config = c := config
  have loop : c'.loopback = c.loopback := by rw [like]
  have hops : c'.hop_limit = c.hop_limit := by rw [like]
  have run := addressed4_any_ip (mtu := c'.mtu) (timeout := c'.reassembly_timeout_ms) (e6 := e6) (g4 := g4) (g6 := g6) reads (by
    rw [settings, held]
    exact { mtu_ge := valid.mtu_ge, mtu_le := valid.mtu_le, hop_limit_pos := hops ▸ valid.hop_limit_pos
            reassembly_timeout_pos := valid.reassembly_timeout_pos
            addrs4_ok := valid.addrs4_ok, addrs6_ok := valid.addrs6_ok
            groups4_ok := valid.groups4_ok, groups6_ok := valid.groups6_ok })
    groupsLen groups source destination link
  simp only [takes4_none config routes plain4, Bool.false_eq_true, false_and, ↓reduceIte] at run
  rw [held, settings] at run
  rw [run, WP.spec_ok, loop]

/-- A host that takes in no IPv4 address sends only from its own. -/
theorem own_source4_none_taken {host : StackHost R MB} (config : host.config = c)
    (routes : host.routes4.val.take host.routes4_len.val = r4) (plain4 : c.any_ip = false ∨ r4 = [])
    (addr4 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok a ∧
      host.v4_len.val ≤ a.length ∧ a.val.take host.v4_len.val = e4)
    (addr6 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok a ∧
      host.v6_len.val ≤ a.length ∧ a.val.take host.v6_len.val = e6) (source : U32) :
    OwnSource4 (ipMem R MB) host source := by
  obtain ⟨reads, _⟩ := reads_of addr4 addr6
  refine ⟨false, ?_, fun no => Bool.noConfusion no⟩
  rw [reads.takes4_run, takes4_none config routes plain4]

/-- A host that takes in no IPv4 address sends from the ones it holds. -/
theorem sends_from4_none_taken {host : StackHost R MB} (config : host.config = c)
    (routes : host.routes4.val.take host.routes4_len.val = r4) (plain4 : c.any_ip = false ∨ r4 = [])
    (addr4 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok a ∧
      host.v4_len.val ≤ a.length ∧ a.val.take host.v4_len.val = e4)
    (addr6 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok a ∧
      host.v6_len.val ≤ a.length ∧ a.val.take host.v6_len.val = e6) (address : U32) :
    Host.sends_from4 (ipMem R MB) host address =
      ok ((hostOf c e4 e6 g4 g6).local4 (natBytes 4 address.val)) := by
  obtain ⟨reads, _⟩ := reads_of addr4 addr6
  obtain ⟨addresses, read, fits, same⟩ := addr4
  rw [reads.sends4_run, IpAdmissionView.sends4, takes4_none config routes plain4, Bool.false_and, Bool.or_false,
    ← reads.holds4_run]
  exact IpLayerRoutes.holds4_local (ipMem R MB) host read fits same c e6 g4 g6 address

/-- A host that takes in no IPv4 address reads a held datagram as with `any_ip` off. -/
theorem held_none_taken {host : StackHost R MB} {mtu : Usize}
    (valid : ConfigOk { c with mtu } e4 e6 g4 g6) (config : host.config = c)
    (routes : host.routes4.val.take host.routes4_len.val = r4) (plain4 : c.any_ip = false ∨ r4 = [])
    (addr4 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok a ∧
      host.v4_len.val ≤ a.length ∧ a.val.take host.v4_len.val = e4)
    (addr6 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok a ∧
      host.v6_len.val ≤ a.length ∧ a.val.take host.v6_len.val = e6)
    (groupsLen : host.groups4_len.val ≤ 8) (groups : host.groups4.val.take host.groups4_len.val = g4)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8) :
    v4.held (ipMem R MB) host cast unit = v4.held (ipMem R MB) (anyIpOff host) cast unit := by
  have class_ : ∀ source destination, v4.Host.addressed4 (ipMem R MB) host source destination cast =
      v4.Host.addressed4 (ipMem R MB) (anyIpOff host) source destination cast := by
    intro source destination
    obtain ⟨_, run, is⟩ := ok_of_spec (addressed4_none_taken (ipMem R MB) rfl valid host rfl config routes plain4
      addr4 addr6 groupsLen groups source destination cast)
    have off : ConfigOk { ({ c with any_ip := false } : Config) with mtu } e4 e6 g4 g6 :=
      { mtu_ge := valid.mtu_ge, mtu_le := valid.mtu_le, hop_limit_pos := valid.hop_limit_pos
        reassembly_timeout_pos := valid.reassembly_timeout_pos
        addrs4_ok := valid.addrs4_ok, addrs6_ok := valid.addrs6_ok
        groups4_ok := valid.groups4_ok, groups6_ok := valid.groups6_ok }
    obtain ⟨_, run', is'⟩ := ok_of_spec (addressed4_none_taken (c := { c with any_ip := false }) (ipMem R MB) rfl off
      (anyIpOff host) rfl (by rw [← config]; rfl) routes (.inl rfl)
      addr4 addr6 groupsLen groups source destination cast)
    rw [run, run', is, is']
  unfold v4.held
  simp only [class_]
  rfl

/-- What a held datagram hands up does not name the setting `any_ip`. -/
theorem V4HeldDelivered.of_any_ip_off {cast : fictionet_interface_packets.LinkCast} {unit : Slice U8}
    {u : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    (read : V4HeldDelivered { c with any_ip := false } e4 e6 g4 g6 cast unit u) :
    V4HeldDelivered c e4 e6 g4 g6 cast unit u :=
  ⟨read.well_formed, read.clean, read.addressed, read.datagram,
    read.handed_up.imp id fun error => ⟨error.protocol_icmp, error.accepted, error.error⟩⟩

/-- `v4_held_spec` for a host that takes in no IPv4 address. -/
theorem v4_held_none_taken {host : StackHost R MB} (valid : ConfigOk c e4 e6 g4 g6) (config : host.config = c)
    (routes : host.routes4.val.take host.routes4_len.val = r4) (plain4 : c.any_ip = false ∨ r4 = [])
    (addr4 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok a ∧
      host.v4_len.val ≤ a.length ∧ a.val.take host.v4_len.val = e4)
    (addr6 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok a ∧
      host.v6_len.val ≤ a.length ∧ a.val.take host.v6_len.val = e6)
    (groupsLen : host.groups4_len.val ≤ 8) (groups : host.groups4.val.take host.groups4_len.val = g4)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8) (whole : Whole4 (wire unit.val)) :
    ∃ ou, v4.held (ipMem R MB) host cast unit = ok ou ∧
      match ou with
      | some u => V4HeldDelivered c e4 e6 g4 g6 cast unit u
      | none => (¬ Accepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast)) ∨
          (v4Protocol (wire unit.val) = 1 ∧
            RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) .none) := by
  obtain ⟨a, read, fits, taken⟩ := addr4
  have off : ConfigOk { c with any_ip := false } e4 e6 g4 g6 :=
    { mtu_ge := valid.mtu_ge, mtu_le := valid.mtu_le, hop_limit_pos := valid.hop_limit_pos
      reassembly_timeout_pos := valid.reassembly_timeout_pos
      addrs4_ok := valid.addrs4_ok, addrs6_ok := valid.addrs6_ok
      groups4_ok := valid.groups4_ok, groups6_ok := valid.groups6_ok }
  obtain ⟨ou, run, post⟩ := v4_held_spec (ipMem R MB) { c with any_ip := false } e4 e6 g4 g6 (anyIpOff host)
    (by rw [← config]; rfl) off (fun x => IpLayerAnyIpOff.any_ip_ours4_off _ _ x rfl) a read fits taken groupsLen groups cast unit whole
  refine ⟨ou, (held_none_taken (mtu := c.mtu) valid config routes plain4 ⟨a, read, fits, taken⟩ addr6 groupsLen
    groups cast unit).trans run, ?_⟩
  cases ou with
  | none => exact post
  | some u => exact V4HeldDelivered.of_any_ip_off post

#print axioms addressed4_none_taken
#print axioms own_source4_none_taken
#print axioms sends_from4_none_taken
#print axioms held_none_taken
#print axioms v4_held_none_taken

end StackGlue.Poll
