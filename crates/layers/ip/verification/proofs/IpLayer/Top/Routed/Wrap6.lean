import IpLayer.Lemmas.Send.Wrap6Remembers
import IpLayer.Top.HostView
import IpLayer.Top.HostWrap
import IpLayer.Top.RecordHop4
import IpLayer.Top.RecordHop6
import IpLayer.Top.Routed.SettleOwed

/-! # IP writes the header of an IPv6 send -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32}
  {g6 : List U128} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
  {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {sa da : Std.Array U8 16#usize}

/-- The next hop of a packet from `source`: the one the reading gives, and none when the host does not hold `source`. -/
private theorem IpAdmissionReads.next_hop6_v6_run {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (source destination : U128) : Host.next_hop6_v6 mem host source destination =
      ok (if view.holds6 source then view.nextHop6 host.now destination else none) := by
  unfold Host.next_hop6_v6
  rw [reads.holds6_run, Std.bind_ok]
  split
  · rw [show Host.next_hop6 mem host destination = _ from reads.six.next_hop6_run destination host.now, Std.bind_ok]
    cases view.nextHop6 host.now destination with
    | none => rfl
    | some next => simp only [Option.map_some, lift, Std.bind_ok, AddressOctets.u128_from_to]
  · rfl

/-- The next hop that a wrap remembers is the one of the routes at the clock. -/
private theorem RoutedInv.remembers6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) {source destination : U128}
    {last : U128 × U128 × Option U128} {until_ : U64}
    (remembers : IpEffect.Remembers6 mem ip.host source destination last until_) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { ip with host := { ip.host with last6 := last, last6_until := until_ } } q := by
  suffices valid : _ from routedInv_frame inv [.last6, .last6Until] [] (by ip_frame_same) (by ip_frame_same) (by
    routed_frame_rest
    case routeCache => exact ⟨inv.routeCache.last4_empty, valid⟩)
  intro src dst next same
  cases remembers with
  | kept => exact inv.routeCache.last6_valid src dst next same
  | asked route ends =>
    obtain ⟨rfl, rfl, rfl⟩ : source = src ∧ destination = dst ∧ _ = some next := by simpa using same
    obtain ⟨view, reads⟩ := IpReads.exists inv.memLaws ip
    have admission := inv.admission_reads reads
    obtain ⟨config, addresses, tried⟩ := inv.reads6 reads
    have route := Library.ok_inj ((admission.next_hop6_v6_run _ _).symm.trans route)
    split at route <;> [rename_i held; cases route]
    rw [IpAdmissionView.nextHop6, config, addresses, tried] at route
    rw [IpAdmissionView.holds6, addresses] at held
    obtain ⟨rows, read, -, take⟩ := inv.routes6Take
    refine ⟨held, ip.host.now, Nat.le_refl _, route, fun some_ => ?_⟩
    obtain ⟨_, again, expires⟩ := ends (fun none_ => some_ (by simpa [none_, triedOrder, roundFrom] using take.symm))
    cases Library.ok_inj (again.symm.trans read)
    obtain ⟨_, same, before, soon⟩ := earliest_expiry6_readback rows ip.host.routes6_len ip.host.now
    cases Library.ok_inj (same.symm.trans expires)
    refine ⟨?_, fun row inside => before row (mem_triedOrder.mp (take ▸ inside))⟩
    rcases soon with rfl | ⟨_, _, later, rfl⟩
    · exact inv.nowBelowMax.trans_eq u64_max_val.symm
    · exact later

/-- **IP writes the header of an IPv6 send**, and remembers its next hop. -/
theorem RoutedInv.wraps6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (source : rq.source = .V6 sa)
    (destination : rq.destination = .V6 da) (bare : rq.options.len = 0#u8) {out out' : Slice U8} {written : Bool}
    (write : fictionet_proto_ip.ipv6.write out
      { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol, hop_limit := rq.hop_limit.getD c.hop_limit,
        source := core.num.U128.from_be_bytes sa, destination := core.num.U128.from_be_bytes da } = ok (written, out'))
    (now : U64) :
    ∃ host, Host.wrap mem ip.host now rq out = ok (host, out') ∧ RoutedInv mem c e4 e6 r4 r6 g4 g6 { ip with host } q ∧
      redirOf host = redirOf ip.host ∧ host.ident4 = ip.host.ident4 := by
  obtain rfl := inv.cfgEq
  have below := inv.nowBelowMax
  have value := ipEff_val now ip.host.now
  have clock : (if callNow now > ip.host.now then ok (callNow now) else ok ip.host.now) =
      ok (if callNow now > ip.host.now then callNow now else ip.host.now) := by split <;> rfl
  generalize (if callNow now > ip.host.now then callNow now else ip.host.now) = eff at value clock
  have inv₁ := inv.withNow (now := eff) (by omega) (by omega)
  obtain ⟨host₁, moved, inv₂, redirect, ident⟩ : ∃ host₁,
      (if (ip.host.routes6_len != 0#usize) = true then Host.set_now mem { ip.host with now := eff } (callNow now)
        else ok { ip.host with now := eff }) = ok host₁ ∧
      RoutedInv mem ip.host.config e4 e6 r4 r6 g4 g6 { ip with host := host₁ } q ∧ redirOf host₁ = redirOf ip.host ∧
      host₁.ident4 = ip.host.ident4 := by
    split
    · have moved := set_now_route_cache_eq mem { ip.host with now := eff } (callNow now)
      obtain ⟨inv₂, redirect⟩ := inv₁.set_now moved
      exact ⟨_, moved, inv₂, redirect, rfl⟩
    · exact ⟨_, rfl, inv₁, rfl, rfl⟩
  obtain ⟨last, until_, remembers, wrote⟩ := IpEffect.wrap6_remembers (mem := mem) (host := host₁) (s := sa) (d := da)
    (let ⟨_, reads⟩ := IpReads.exists inv₂.memLaws _; ⟨_, (inv₂.admission_reads reads).next_hop6_v6_run _ _⟩)
    (by obtain ⟨_, rows, _⟩ := inv₂.routes6Take; exact ⟨_, rows⟩) write
  refine ⟨{ host₁ with last6 := last, last6_until := until_ }, (host_wrap_bare_iff bare).mpr ?_, inv₂.remembers6 remembers, redirect, ident⟩
  unfold Host.wrap_bare
  rw [Machines.call_time_eq, Std.bind_ok, clock, Std.bind_ok]
  cases limit : rq.hop_limit <;>
    simp only [Std.bind_ok, Std.uncurry_apply_pair, source, destination, moved] <;>
    rw [limit] at wrote <;> exact wrote

end IpLayerTop
