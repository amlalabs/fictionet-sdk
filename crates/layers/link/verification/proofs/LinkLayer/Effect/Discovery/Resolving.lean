import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_resolving_v6
import LinkLayer.Lemmas.Nd.Core.Lengths

/-! # Link's resolution answer

The answer reads the cache entry at the request's own IPv6 next hop.
It names that address only while the entry has an incomplete resolution. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerArp

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

/-- An address answered is the request's next hop, whose resolution in this cache is
incomplete. The read leaves the state alone. -/
theorem resolving_v6_read (s : lm.State) (request : fictionet_interface_packets.Frame U32) :
    ∃ answer,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem s request =
        ok (answer, s) ∧
      ∀ t, answer = some t →
        ∃ (address : Std.Array U8 16#usize) (index : Usize) (row : nd.Neighbour6),
          request.next_hop = .V6 address ∧
          nd.Nd.place lm.mem s.nd (core.num.U128.from_be_bytes address) = ok index ∧
          index.val < s.nd.cache.val.length ∧ s.nd.cache.val[index.val]? = some row ∧
          row.address = core.num.U128.from_be_bytes address ∧
          row.failed = false ∧ row.entry.reach = .Incomplete ∧
          core.num.U128.from_be_bytes address = t ∧ t ≠ 0#u128 := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
  cases hop : request.next_hop with
  | V4 _ => exact ⟨none, rfl, fun _ impossible => by cases impossible⟩
  | V6 address =>
    obtain ⟨index, place⟩ := place_spec s.nd (core.num.U128.from_be_bytes address)
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice nd.Neighbour6)
        s.nd.cache.to_slice index = ok s.nd.cache.val[index.val]? := by
      change ok s.nd.cache.to_slice.val[index.val]? = _
      rw [cache_slice_val]
    simp only [lift, Std.bind_ok, Link.resolving6, place.run, link_places, get]
    cases slot : s.nd.cache.val[index.val]? with
    | none => exact ⟨none, by simp only [Std.bind_ok], fun _ impossible => by cases impossible⟩
    | some row =>
      cases failed : row.failed with
      | true =>
        exact ⟨none, by simp [failed], fun _ impossible => by cases impossible⟩
      | false =>
        cases reach : row.entry.reach with
        | Incomplete =>
          by_cases zero : core.num.U128.from_be_bytes address = 0#u128
          · exact ⟨none, by simp [failed, reach, zero], fun _ impossible => by cases impossible⟩
          · refine ⟨some (core.num.U128.from_be_bytes address), by simp [failed, reach, zero], ?_⟩
            intro t equal
            obtain rfl := Option.some.inj equal
            have inside := (List.getElem?_eq_some_iff.mp slot).1
            have within : index.val < s.nd.cache.val.length := by simpa using inside
            obtain ⟨_, found, read, addressEq⟩ := place.found within
            have same : found = row := Option.some.inj (read.symm.trans slot)
            subst found
            exact ⟨address, index, row, rfl, place.run, within, slot, addressEq, failed, reach, rfl, zero⟩
        | Reachable | Stale | Delay | Probe =>
          exact ⟨none, by simp [failed, reach], fun _ impossible => by cases impossible⟩

/-- What `resolving_v6` answers for a request to an IPv6 next hop. -/
theorem resolving_v6_of_next (s : lm.State) (request : fictionet_interface_packets.Frame U32)
    {octets : Std.Array U8 16#usize} (next : request.next_hop = .V6 octets) {token : Option U128}
    (ran : Link.resolving6 lm.mem s (core.num.U128.from_be_bytes octets) = ok token) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem s request = ok (token, s) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
  simp only [next, lift, Std.bind_ok, ran]

/-- Looking up an address whose row is live and incomplete returns the address. The row is
identified by its cache position. -/
theorem resolving6_at (s : lm.State) (address : U128) (index : Usize) (row : nd.Neighbour6)
    (place : nd.Nd.place lm.mem s.nd address = ok index)
    (selected : s.nd.cache.val[index.val]? = some row)
    (live : row.failed = false) (incomplete : row.entry.reach = .Incomplete)
    (specified : address ≠ 0#u128) :
    Link.resolving6 lm.mem s address = ok (some address) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice nd.Neighbour6)
      s.nd.cache.to_slice index = ok s.nd.cache.val[index.val]? := by
    change ok s.nd.cache.to_slice.val[index.val]? = _
    rw [cache_slice_val]
  simp [Link.resolving6, place, link_places, get, selected, live, incomplete, specified]

/-- `resolving_v6` reads only the Neighbor Discovery state `nd`, leaving the link unchanged. -/
theorem resolving_v6_of_nd_eq {a b : lm.State} (sameNd : b.nd = a.nd)
    (request : fictionet_interface_packets.Frame U32) {answer : Option U128}
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem a request =
      ok (answer, a)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem b request =
      ok (answer, b) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 at ran ⊢
  cases hop : request.next_hop with
  | V4 _ =>
    rw [hop] at ran
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj ran
    rfl
  | V6 address =>
    rw [hop] at ran
    simp only [lift, Std.bind_ok] at ran ⊢
    obtain ⟨token, found, eq⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj eq
    have same6 : Link.resolving6 lm.mem b (core.num.U128.from_be_bytes address) = ok token := by
      unfold Link.resolving6 at found ⊢
      rw [sameNd]
      exact found
    rw [same6, Std.bind_ok]

end LinkEffect
