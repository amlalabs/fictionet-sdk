import LinkLayer.Lemmas.Nd.Wire.OwnPlace
import LinkLayer.Step.Driven.Notices.TimerRuns
import LinkLayer.Top.CacheSteps
import LinkLayer.Top.CalledTables
import LinkLayer.Top.WaitsAfterPrepare

/-! # What `Later` for an IPv6 hop says

Link answers `Later` for an IPv6 hop that is no group (`later_no_group`), that it has no link address for
(`later_unresolved`), and where the host has an address to ask from or tests one (`later_asks`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerReady LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b link headed asked : lm.State} {address : U128} {t : U64}

/-- Link answers `Later` for no group. -/
theorem later_no_group {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize}
    (to_ : request.next_hop = .V6 hop) (later : lm.layer.header a request = ok (.Later, headed)) :
    hop.val[0]'(by simp) ≠ 255#u8 := by
  cases (header_effect lm.mem a request _).mp (header_answer_of_ok lm.mem a headed request _ later) with
  | v4 _ _ hop4 => rw [to_] at hop4; cases hop4
  | v6 enabled _ _ hop6 send =>
    obtain rfl := fictionet_core.addresses.Address.V6.inj (to_.symm.trans hop6)
    cases send with
    | waiting _ unknown =>
      obtain ⟨_, dest, group, -⟩ := destination_v6_spec a hop (by rw [min_link_mtu_eq] at enabled; scalar_tac)
      obtain rfl := Library.ok_inj (dest.symm.trans unknown)
      exact fun is => by obtain ⟨_, some_, -⟩ := group is; cases some_

/-- Link has no link address for an IPv6 hop that it answers `Later` for, where a failed lookup left none. -/
theorem later_looks (distinct : CacheNodup a)
    (cold : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 → row.failed = true → row.entry.reach = .Incomplete)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize}
    (to_ : request.next_hop = .V6 hop) (later : lm.layer.header a request = ok (.Later, headed)) :
    Unresolved6 a (core.num.U128.from_be_bytes hop) := by
  cases (header_effect lm.mem a request _).mp (header_answer_of_ok lm.mem a headed request _ later) with
  | v4 _ _ hop4 => rw [to_] at hop4; cases hop4
  | v6 enabled _ _ hop6 send =>
    obtain rfl := fictionet_core.addresses.Address.V6.inj (to_.symm.trans hop6)
    cases send with
    | waiting _ unknown =>
      obtain ⟨_, dest, -, host⟩ := destination_v6_spec a hop (by rw [min_link_mtu_eq] at enabled; scalar_tac)
      obtain rfl := Library.ok_inj (dest.symm.trans unknown)
      exact ⟨distinct, fun ⟨some_, row, member, named, known⟩ => known (looks_of_unresolved distinct cold member
        (named ▸ some_) (named ▸ (host (later_no_group to_ later)).symm.trans unknown))⟩

/-- **Link has no link address for an IPv6 hop that it answers `Later` for.** -/
theorem later_unresolved (eth : EthernetAt a) {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize}
    (to_ : request.next_hop = .V6 hop) (later : lm.layer.header a request = ok (.Later, headed)) :
    Unresolved6 a (core.num.U128.from_be_bytes hop) :=
  have ⟨_, _, _, _, inv⟩ := eth.compared
  later_looks (a := a) inv.cache_nodup (fun row member some_ failed => (inv.cache_failed row member some_ failed).1) to_ later

/-- **Link answers `Later` for an IPv6 hop only** where the host has an address to ask from, or tests one. -/
theorem later_asks {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize}
    (to_ : request.next_hop = .V6 hop) (later : lm.layer.header a request = ok (.Later, headed)) : ¬ NoneAsks a.nd := by
  intro none_
  cases (header_effect lm.mem a request _).mp (header_answer_of_ok lm.mem a headed request _ later) with
  | v4 _ _ hop4 => rw [to_] at hop4; cases hop4
  | v6 _ _ _ _ send =>
    cases send with
    | waiting _ _ _ assigned tests asks =>
      exact asks ⟨Library.ok_inj (assigned.symm.trans none_.source), Library.ok_inj (tests.symm.trans none_.untested)⟩

end LinkLayerTop
