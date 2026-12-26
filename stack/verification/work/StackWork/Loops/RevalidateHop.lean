import IpWork.AddressCalls
import IpWork.NextHopCalls
import IpWork.ReadV4
import IpWork.ReadV6Helpers
import IpWork.RouteCalls
import IpWork.ScanCalls
import IpWork.SendsFrom4
import FictionetLayerIp.Groups.Host_owed_hop4
import FictionetLayerIp.Groups.Host_owed_hop6
import FictionetLayerIp.Groups.Host_revalidated_owed_hop
import FictionetLayerIp.Groups.icmp_Icmp_message_bytes
import FictionetLayerIp.Groups.igmp_PROTOCOL
import FictionetLayerIpCounted.Host_owed_hop4
import FictionetLayerIpCounted.Host_owed_hop6
import FictionetLayerIpCounted.Host_revalidated_owed_hop
import FictionetLayerIpCounted.Host_sends_from6
import FictionetLayerIpCounted.icmp_Icmp_message_bytes

/-! # Work of finding an owed message's next hop again

`Host::revalidated_owed_hop` reads the header of the owed message, checks that
the host may send from its source (an address it holds, or one `any_ip` takes)
and looks the next hop up. Each is a scan of IP's addresses or routes of the
message's family, so the cost is a function of those two counts; for IPv4 it
grows with the message too, whose header checksum and options are read
(`N` octets at most). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_ip.Counted.Host.sends_from6
counted_work fictionet_layer_ip.Counted.Host.owed_hop6

namespace fictionet_layer_ip.Counted

/-- One owed IPv6 message's hop, with `n` IPv6 addresses, `r` IPv6 routes and
the eight configured addresses. -/
noncomputable def revalidateHopCost6 (n r : Nat) : Nat :=
  icmp.Icmp.message_bytes.cost + fictionet_proto_ip.Counted.ipv6.be16.cost +
    routes.is_unicast6.cost + fictionet_core.Counted.addresses.Address.v6.cost + 75 + 5 * n + 4 * r

/-- One owed IPv4 message's hop, with `n` IPv4 addresses, `r` IPv4 routes and
messages of at most `N` octets. -/
noncomputable def revalidateHopCost4 (n r N : Nat) : Nat :=
  icmp.Icmp.message_bytes.cost + 2 * routes.is_unicast4.cost +
    fictionet_core.Counted.addresses.Address.v4.cost + 2238 + 20 * N + 16 * n + 6 * r

section
variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

/-- The octets of an owed message are no more than its recorded length. -/
theorem icmp.Icmp.message_bytes_len_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize) (N : Nat)
    (hCap : ∀ q bytes, mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N)
    (s : Slice U8) (run : fictionet_layer_ip.icmp.Icmp.message_bytes mem q at_ = ok s) :
    s.length ≤ N := by
  unfold fictionet_layer_ip.icmp.Icmp.message_bytes at run
  obtain ⟨rows, rowsRead, run⟩ := Library.bind_ok_inv run
  obtain ⟨m, mRead, run⟩ := Library.bind_ok_inv run
  obtain ⟨first, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨octets, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨last, lastRead, run⟩ := Library.bind_ok_inv run
  have short := hCap q.queue rows rowsRead at_ m mRead
  have lastVal : last.val = first.val + m.len.val := by
    have spec := UScalar.add_equiv first m.len
    rw [lastRead] at spec
    exact spec.2.1
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at run
  split at run
  · have e := Library.ok_inj run
    subst e
    simp only [Slice.length, Slice.from_val, List.slice, List.length_take, List.length_drop]
    omega
  · simp at run

theorem Host.owed_hop4_work
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize) (now : U64) (N : Nat)
    (hCap : ∀ q bytes, mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N) :
    Bounded (Host.owed_hop4 mem self at_ now)
      (revalidateHopCost4 self.v4_len.val self.routes4_len.val N) := by
  have sends := Host.sends_from4.work mem self
  have hops := fun src dst tos => Host.next_hop4_for_at.work mem self src dst tos now
  have hopsLe : ∀ src dst tos, Bounded (Host.next_hop4_for_at mem self src dst tos now)
      (18 + routes.is_unicast4.cost + 10 * self.v4_len.val + 4 * self.routes4_len.val) := fun src dst tos =>
    (hops src dst tos).mono (by
      simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]; omega)
  have sendsLe : ∀ a, Bounded (Host.sends_from4 mem self a)
      (10 + routes.is_unicast4.cost + 6 * self.v4_len.val + 2 * self.routes4_len.val) := fun a =>
    (sends a).mono (by
      simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]; omega)
  clear sends hops
  unfold Host.owed_hop4 revalidateHopCost4
  generalize routes.is_unicast4.cost = u at hopsLe sendsLe ⊢
  rw [show icmp.Icmp.message_bytes.cost + 2 * u +
      fictionet_core.Counted.addresses.Address.v4.cost + 2238 + 20 * N + 16 * self.v4_len.val +
        6 * self.routes4_len.val =
    1 + (icmp.Icmp.message_bytes.cost + ((2201 + 20 * N) + (36 + 2 * u +
      fictionet_core.Counted.addresses.Address.v4.cost + 16 * self.v4_len.val +
        6 * self.routes4_len.val))) by omega]
  apply Bounded.bind_tick
  apply Bounded.bind_dep (icmp.Icmp.message_bytes.bounded mem self.icmp at_)
  intro octets c read
  have short := icmp.Icmp.message_bytes_len_le mem self.icmp at_ N hCap octets
    ((icmp.Icmp.message_bytes.erase mem self.icmp at_ octets).mpr ⟨c, read⟩)
  apply Bounded.bind ((v4.taken.work octets).mono (by omega))
  intro header
  have found : ∀ o : Option U32, Bounded (match o with
      | none => Counted.C.pure none
      | some hop => do
        let a ← fictionet_core.Counted.addresses.Address.v4 hop
        Counted.C.pure (some a)) fictionet_core.Counted.addresses.Address.v4.cost := by
    intro o
    cases o with
    | none => exact Bounded.pure_le _ _
    | some hop =>
      exact (Bounded.bind (fictionet_core.Counted.addresses.Address.v4.bounded hop)
        fun a => Bounded.pure_le _ 0).mono (Nat.le_refl _)
  cases header with
  | none => exact Bounded.pure_le _ _
  | some h =>
    have lookup := Bounded.bind (hopsLe h.source h.destination h.tos) found
    have igmp : Bounded (if h.source = 0#u32 then Counted.C.pure (decide (h.protocol = igmp.PROTOCOL))
        else Counted.C.pure false) 0 := Bounded.ite_same (fun _ => Bounded.pure_le _ 0) fun _ => Bounded.pure_le _ 0
    refine (Bounded.bind igmp fun unspecified => ?_).mono (Nat.le_of_eq (Nat.zero_add _))
    split
    · exact lookup.mono (by omega)
    · refine (Bounded.bind (sendsLe h.source) fun sent => Bounded.ite_same (fun _ => lookup)
        fun _ => Bounded.pure_le _ _).mono ?_
      omega

/-- The hop of one owed message of `family`. -/
noncomputable def revalidateHopCost (family : reasm.Version)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (N : Nat) : Nat :=
  match family with
  | .V4 => 1 + revalidateHopCost4 self.v4_len.val self.routes4_len.val N
  | .V6 => 1 + revalidateHopCost6 self.v6_len.val self.routes6_len.val

theorem Host.revalidated_owed_hop_work
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (family : reasm.Version) (at_ : Usize)
    (old : fictionet_core.addresses.Address) (now : U64) (N : Nat)
    (hCap : ∀ q bytes, mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N) :
    Bounded (Host.revalidated_owed_hop mem self family at_ old now)
      (revalidateHopCost family self N) := by
  have hop4 := Host.owed_hop4_work mem self at_ now N hCap
  have hop6 : Bounded (Host.owed_hop6 mem self at_ now)
      (revalidateHopCost6 self.v6_len.val self.routes6_len.val) := by
    apply (Host.owed_hop6.work mem self at_ now).mono
    unfold revalidateHopCost6
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
    omega
  unfold Host.revalidated_owed_hop revalidateHopCost
  cases family <;> cases old <;> first
    | exact Bounded.bind_tick hop4
    | exact Bounded.bind_tick hop6
    | bound_done

end

end fictionet_layer_ip.Counted
