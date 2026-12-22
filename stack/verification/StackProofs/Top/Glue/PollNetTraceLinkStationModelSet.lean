import StackProofs.Top.Glue.PollEntryLinkClockSpec
import StackProofs.Top.Glue.PollEntryDisabledV6ConfiguredSpec
import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedModel

/-! # A setter extends the reached Link history

The setter writes one field of the Link. The Link rule takes one event with no
frame, no record for IP and no time. The neighbours, the frames owed, the
address tests and the clocks stay, and so does everything in the history. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerDisabledV6Eth
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-- An address the rule takes: no group. Every address the public setter takes is one. -/
theorem station_individual {address : Std.Array U8 6#usize} (allowed : LinkEffect.isInvalidEthAddress .Ethernet address = false) :
    _root_.Link.Eth.isGroup (macOf address) = false := by
  have six : address.val.length = 6 := address.property
  have first : address.val.getD 0 0#u8 = address.val[0]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [LinkLayerEthArrive.isGroup_macOf, first, decide_eq_false_iff_not]
  intro odd
  unfold LinkEffect.isInvalidEthAddress at allowed
  simp only [Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at allowed
  have low := congrArg UScalar.val allowed.1
  rw [UScalar.val_and, show (1#u8).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at low
  change _ % 2 = 0 at low
  omega

/-- The event of a setter. -/
abbrev setAddressEv (address : Std.Array U8 6#usize) (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    LinkConfigEv :=
  .directSetAddress (.ofMac (macOf address) individual)

/-- RFC 826's reception asks only for the length of the station's own address, so the same request has
the same answer from another address of that length. -/
private theorem receive_readdressed {st : _root_.Link.Arp.Station} {chk : _root_.Link.Arp.OptionalChecks}
    {before after : _root_.Link.Arp.Table} {request : _root_.Link.Arp.Packet} {reply : _root_.Link.Arp.Reply}
    {hw : _root_.Link.Bytes} (length : hw.length = st.hw.length)
    (run : _root_.Link.Arp.receive st chk before request = (after, some reply)) :
    _root_.Link.Arp.receive { st with hw } chk before request =
      (after, some { reply with packet := { reply.packet with sha := hw } }) := by
  unfold _root_.Link.Arp.receive at run ⊢
  dsimp only at run ⊢
  rw [length]
  split at run
  · cases run
  rename_i kind
  rw [ite_eq_right kind]
  split at run
  · cases run
  rename_i size
  rw [ite_eq_right size]
  cases speaks : st.addrs.find? (·.1 == request.pro) with
  | none => rw [speaks] at run; cases run
  | some pair =>
    obtain ⟨_, mine⟩ := pair
    rw [speaks] at run
    dsimp only at run ⊢
    split at run
    · cases run
    rename_i size
    rw [ite_eq_right size]
    split at run
    · cases run
    rename_i target
    rw [ite_eq_right target]
    split at run
    · cases run
    rename_i asks
    rw [ite_eq_right asks]
    obtain ⟨rfl, same⟩ := Prod.mk.inj run
    cases same
    rfl

private theorem _root_.LinkLayerState.ArpOwedRel.readdressed {mac hw : _root_.Link.Bytes} {out : ArpOut}
    {owed : _root_.Link.Station.Owed} (rel : ArpOwedRel mac out owed) (length : hw.length = owed.st.hw.length) :
    ArpOwedRel hw out (readdressOwed hw owed) :=
  { rel with
    st_hw := rfl
    reply_packet := by rw [readdressOwed, rel.reply_packet]
    receive_eq := receive_readdressed length rel.receive_eq }

private theorem _root_.LinkLayerState.NdNaRelFields.readdressed {clock : Nat}
    {own : List _root_.Link.Nd.Host.OwnAddress} {cache : _root_.Link.Nd.Ip6 → Option _root_.Link.Nd.Host.Entry}
    {mac : Std.Array U8 6#usize} {out : ndwire.NdOut} {asked : _root_.Link.Calls.Solicited}
    (rel : NdNaRelFields clock own cache mac out asked) (address : Std.Array U8 6#usize) :
    NdNaRelFields clock own cache address out asked :=
  { rel with
    header_source := by simpa only [_root_.Link.Nd.Host.naReply, Bool.or_true, ite_true, Option.isNone_some] using rel.header_source
    option_eq := by simpa only [_root_.Link.Nd.Host.naReply, Bool.or_true, ite_true, Option.isSome_some] using rel.option_eq }

/-- The event crosses no side of the Link. -/
private theorem kept_setAddress {reading} {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {h : LinkCrossed}
    {cs next : LinkConfigState} {address : LinkStationAddress}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (kept : Machines.Calls.Kept (linkConfigRfc c₀) reading l h)
    (step : LinkConfigStep c₀ cs (.directSetAddress address) next) :
    Machines.Calls.Kept (linkConfigRfc c₀) reading (l ++ [.directSetAddress address]) h where
  allowed := ⟨next, .snoc runs step⟩
  below := by simpa [List.flatMap_append, linkConfigRfc, Machines.Rfc.ofSteps] using kept.below
  above := by simpa [List.flatMap_append, linkConfigRfc, Machines.Rfc.ofSteps] using kept.above
  up := by simpa [Machines.Rfc.madeUp, List.flatMap_append, linkConfigRfc, Machines.Rfc.ofSteps] using kept.up
  down := by simpa [Machines.Rfc.madeDown, List.flatMap_append, linkConfigRfc, Machines.Rfc.ofSteps] using kept.down

/-- The invariant at the new address: the station's, and the sender of each ARP reply owed. -/
theorem stateInv_set_station {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : Std.Array U8 6#usize)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    StateInv (withStation c (.ofMac (macOf address) individual)) (withStationAddress s address)
      (readdressed (macOf address).toList q) := by
  have read := macOf_toList address
  exact { inv with
    station_hw := read
    station_mac := rfl
    owed_arp_rel := by
      rw [← read]
      exact List.forall₂_map_right_iff.mpr (inv.owed_arp_rel.imp fun _ _ rel => rel.readdressed (by
        rw [read, rel.st_hw, List.length_map, List.length_map, address.property, s.address.property]))
    owed_nd_rel := by
      obtain ⟨dropped, live, order, late, answers⟩ := inv.owed_nd_rel
      exact ⟨dropped, live, order, late, answers.imp fun _ _ rel => rel.readdressed address⟩ }

/-- Ethernet with IPv6. -/
theorem LinkConfigRel.set_address_step {c₀ : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : LinkConfigRel c₀ s l h) (address : Std.Array U8 6#usize)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    LinkConfigRel c₀ (withStationAddress s address) (l ++ [setAddressEv address individual]) h := by
  obtain ⟨cs, body⟩ := rel
  let next : LinkConfigState :=
    { cs with address := .ofMac (macOf address) individual, state := readdressed (macOf address).toList cs.state }
  have step : LinkConfigStep c₀ cs (setAddressEv address individual) next := rfl
  exact ⟨next, { body with
    runs := .snoc body.runs step
    kept := kept_setAddress body.runs body.kept step
    inv := stateInv_set_station body.inv address individual }⟩

/-- Ethernet with IPv6, the Link's clock behind the stack's. -/
theorem LinkClockRel.set_address_step {c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {targetClock : U64}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : LinkClockRel c₀ s targetClock l h)
    (address : Std.Array U8 6#usize) (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    LinkClockRel c₀ (withStationAddress s address) targetClock (l ++ [setAddressEv address individual]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨next, after⟩ := LinkConfigRel.set_address_step ⟨cs, body.at_target⟩ address individual
  exact ⟨next, body.clock_le, after⟩

/-- Ethernet with IPv6 off. -/
theorem DisabledV6EthConfigRel.set_address_step {c₀ : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : DisabledV6EthConfigRel c₀ s l h)
    (address : Std.Array U8 6#usize) (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    DisabledV6EthConfigRel c₀ (withStationAddress s address) (l ++ [setAddressEv address individual]) h := by
  obtain ⟨cs, body⟩ := rel
  let next : LinkConfigState :=
    { cs with address := .ofMac (macOf address) individual, state := readdressed (macOf address).toList cs.state }
  have step : LinkConfigStep c₀ cs (setAddressEv address individual) next := rfl
  exact ⟨next, {
    runs := .snoc body.runs step
    kept := kept_setAddress body.runs body.kept step
    inv := { body.inv with
      nd_empty := { body.inv.nd_empty with }
      shadow := stateInv_set_station body.inv.shadow address individual } }⟩

#print axioms stateInv_set_station
#print axioms LinkConfigRel.set_address_step
#print axioms LinkClockRel.set_address_step
#print axioms DisabledV6EthConfigRel.set_address_step

end StackGlue.Poll
