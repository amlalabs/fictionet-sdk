import RouterProofs.Top.SolicitationRow
import RouterProofs.Top.GluePlacesWrap
import LinkLayer.Lemmas.Nd.Recv.SilentAt

/-! # The cache after a Router Solicitation

RFC 4861 §6.2.6. Read back the entry that subsequent sends will see.
A lack of room can prevent an insertion only when no entry existed. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open RouterProofs.Effect.Places (placesMem PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv places_is_router)
open LinkLayerState

set_option autoImplicit false

namespace RouterProofs.Solicitation

theorem entry_returns (s : PLink) (addr : U128) :
    ∃ o, nd.Nd.entry placesMem s.nd addr = ok o := by
  have h8 : s.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
  obtain ⟨at_, hat, hatle⟩ : ∃ at_, nd.Nd.place placesMem s.nd addr = ok at_ ∧ at_.val ≤ 8 := by
    unfold nd.Nd.place
    change ∃ at_, (do
      let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
      if addr = 0#u128 then ok (Slice.len cache) else nd.Nd.place_loop addr cache 0#usize) = ok at_ ∧ at_.val ≤ 8
    simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    by_cases h0 : addr = 0#u128
    · exact ⟨Slice.len s.nd.cache.to_slice, by simp [h0], by rw [Slice.len_val, h8]⟩
    · obtain ⟨idx, post⟩ := LinkLayerNdWire.nd_place_loop_spec addr s.nd.cache.to_slice 0#usize (Nat.zero_le _)
      exact ⟨idx, by rw [ite_eq_right h0]; exact post.run, by simpa only [← h8, Slice.length] using post.idx_le⟩
  unfold nd.Nd.entry
  change ∃ o, (do
    let at1 ← nd.Nd.place placesMem s.nd addr
    let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
    if at1 = Slice.len cache then ok none
    else do let en ← Slice.index_usize cache at1; if en.failed then ok none else ok (some en.entry)) = ok o
  simp only [hat, LinkLayerState.array_as_ref_eq, Std.bind_ok]
  by_cases he : at_ = Slice.len s.nd.cache.to_slice
  · exact ⟨none, by simp [he]⟩
  · have hlt : at_.val < 8 := by
      have hne : at_.val ≠ 8 := fun h => he (UScalar.eq_of_val_eq (by rw [Slice.len_val, h8]; exact h))
      omega
    obtain ⟨en, hen, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice at_ (by omega))
    simp only [he, ↓reduceIte, hen, Std.bind_ok]; split <;> exact ⟨_, rfl⟩

/-- An unspecified sender changes nothing. For a specified sender the address
and reachability follow the solicitation rule, with IsRouter cleared even
without a link address. A declined insertion leaves the cache as it was. -/
def Learned (s : PLink) (src : U128) (mac : Option (Std.Array U8 6#usize)) (s' : PLink) : Prop :=
  if src = 0#u128 then s' = s else
  ∃ old next, nd.Nd.entry placesMem s.nd src = ok old ∧ nd.Nd.entry placesMem s'.nd src = ok next ∧
    (next.map readEntry =
      (_root_.Link.Nd.Host.nsLearn (ip6Of src) (mac.map macOf) (old.map readEntry)).map
        (fun e => { e with isRouter := false }) ∨
     old = none ∧ next = none ∧ s'.nd.cache = s.nd.cache)

private theorem same_entry {s s' : PLink} {a : U128} {old : Option nd.Entry}
    (cache : s'.nd.cache = s.nd.cache) (prior : nd.Nd.entry placesMem s.nd a = ok old) :
    nd.Nd.entry placesMem s'.nd a = ok old := by
  unfold nd.Nd.entry nd.Nd.place at prior ⊢
  rw [cache]
  exact prior

private theorem prior_absent {addr : _root_.Link.Nd.Ip6} {mac : Option _root_.Link.Eth.Mac}
    {old : Option nd.Entry}
    (miss : none = _root_.Link.Nd.Host.nsLearn addr mac (old.map readEntry)) : old = none := by
  cases old with
  | none => rfl
  | some en =>
    unfold _root_.Link.Nd.Host.nsLearn at miss
    simp only [Option.map_some] at miss
    split at miss
    · cases miss
    · cases mac with
      | none => cases miss
      | some m => dsimp only at miss; split at miss <;> cases miss

/-- The cache effect of every completed call, without a premise on the tables. -/
theorem learned {s s' : PLink} {src : U128} {now : U64} {mac : Option (Std.Array U8 6#usize)}
    (ran : discovery.Link.router_solicited placesMem s now src mac = ok s') : Learned s src mac s' := by
  unfold discovery.Link.router_solicited at ran
  rw [places_is_router, Std.bind_ok] at ran
  simp only [not_true_eq_false, decide_false, Bool.false_or, decide_eq_true_eq] at ran
  unfold Learned
  split <;> rename_i address
  · rw [ite_eq_left address] at ran
    exact (Library.ok_inj ran).symm
  rw [ite_eq_right address] at ran
  obtain ⟨old, previous, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨next, call, meaning⟩ := LinkLayerNdRecv.ns_learn_ok src mac old
  rw [call, Std.bind_ok] at ran
  cases next with
  | none =>
    obtain rfl : s = s' := Library.ok_inj ran
    have miss : old = none := prior_absent meaning
    subst old
    exact ⟨none, none, previous, previous, .inl (by rw [← meaning]; rfl)⟩
  | some en =>
    rcases observed (entry := { en with router := .No }) address ran with installed | ⟨miss, same⟩
    · exact ⟨_, _, previous, installed, .inl (by rw [← meaning]; rfl)⟩
    · exact ⟨none, none, miss, same_entry same miss, .inr ⟨rfl, rfl, same⟩⟩

/-- The router handler returns, keeps the port invariant and leaves the clock alone. -/
theorem learn (s : PLink) (now : U64) (src : U128) (mac : Option (Std.Array U8 6#usize))
    (inv : PlacesLinkInv s) :
    ∃ s', discovery.Link.router_solicited placesMem s now src mac = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now ∧ Learned s src mac s' := by
  suffices ∃ s', discovery.Link.router_solicited placesMem s now src mac = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now by
    obtain ⟨s', ran, after, clock⟩ := this
    exact ⟨s', ran, after, clock, learned ran⟩
  unfold discovery.Link.router_solicited
  rw [places_is_router, Std.bind_ok]
  split
  · exact ⟨s, rfl, inv, rfl⟩
  obtain ⟨old, previous⟩ := entry_returns s src
  obtain ⟨next, call, _⟩ := LinkLayerNdRecv.ns_learn_ok src mac old
  rw [previous, Std.bind_ok, call, Std.bind_ok]
  cases next with
  | none => exact ⟨s, rfl, inv, rfl⟩
  | some en => exact Top.places_apply6_ok_inv_now s now src (some { en with router := .No }) nd.NO_ACTIONS .No inv

end RouterProofs.Solicitation
