import IpLayer.Top.RecordHop4
import IpLayer.Top.Routed.FirstHop6

/-! # IP sends an IPv6 path where its record sends it

`RoutedInv.record_hop6`: the next hop that the reading of IP gives a destination is a first hop of the record, at every
clock, and where the reading has none the record has none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State} {view : IpHostView}

/-- What the reading of IP has of the IPv6 routes is what the invariant names. -/
theorem RoutedInv.reads6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view) :
    view.config = c ∧ view.addresses6 = e6 ∧ view.tried6 = r6 := by
  obtain ⟨_, read6, _, held⟩ := inv.addr6
  obtain ⟨_, readR6, _, rfl⟩ := inv.routes6Take
  obtain ⟨_, table6, is6⟩ := reads.addresses6
  obtain ⟨_, tableR6, isR6⟩ := reads.routes6
  cases Library.ok_inj (read6.symm.trans table6)
  cases Library.ok_inj (readR6.symm.trans tableR6)
  exact ⟨reads.config.trans inv.cfgEq, by rw [is6, held, ← inv.six.networks, ← inv.six.duplicates],
    by rw [IpAdmissionView.tried6, isR6, reads.default6]⟩

/-- The host of the record holds the IPv6 addresses that the reading of IP holds. -/
theorem RoutedInv.record_holds6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    (source : U128) : (hostOf c e4 e6 g4 g6).own6 (natBytes 16 source.val) = view.holds6 source := by
  rw [hostOf_own6, IpAdmissionView.holds6, (inv.reads6 reads).2.1]
  congr 1
  funext cidr
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun same => UScalar.eq_of_val_eq (natBytes16_inj _ _ source.hBounds cidr.address.hBounds same).symm, (· ▸ rfl)⟩

/-- The next hop of a destination is a first hop its record gives, from every source. -/
theorem RoutedInv.record_hop6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q)
    (entries : r6 ≠ [] → ∀ e ∈ q.paths.routes, e.key.ipv6 = false) (reads : IpReads mem ip view) (now : U64)
    (source : List UInt8) (destination : U128) (tos : Nat) :
    match view.nextHop6 now destination with
    | some hop => OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths now.val
        ⟨true, source, natBytes 16 destination.val, tos⟩ (natBytes 16 hop.val)
    | none => ¬ ∃ hop, OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths now.val
        ⟨true, source, natBytes 16 destination.val, tos⟩ hop := by
  obtain ⟨rfl, rfl, rfl⟩ := inv.reads6 reads
  exact inv.paths.first_hop6 entries (selectRoute6_longest _ destination now) e4 _ r4 g4 g6 source tos

/-- The next hop of a destination stays. -/
theorem IpHostView.Routed.next_hop6 {after : IpHostView} (routed : view.Routed after) (clock : U64) (destination : U128) :
    after.nextHop6 clock destination = view.nextHop6 clock destination := by
  rw [routed]; rfl

end IpLayerTop
