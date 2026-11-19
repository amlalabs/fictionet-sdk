import SshRefines.Slab

/-! # Channel and open lookup, and writing one channel back

The channels and the pending opens are slabs keyed by local channel number
(`Wf.channelKeys`, `Wf.openingKeys`), so the spec's search of the view for
number `id` (`SshSpec.channel`, `find?` on the opens) is the item in slot
`id` (`channel_view`, `opening_view`). `find_channel` and `find_opening`
read that slot (`find_channel_spec`, `find_opening_spec`). Writing a changed
channel back over its own slot with the same number is the spec's
`putChannel` (`put_channel_view`); when its request rings change too, the
view's `requestsIn` and `requestsOut` change at that number only
(`put_channel_view_requests`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

theorem u32_toNat' (x : Std.U32) : (u32 x).toNat = x.val := rfl

theorem u32_inj {x y : Std.U32} (e : u32 x = u32 y) : x.val = y.val := by
  rw [← u32_toNat' x, ← u32_toNat' y, e]

/-- A slab whose items sit at their own numbers: searching the read list for
number `id` finds the item in slot `id`. -/
theorem find_view {T R : Type} {o : ring.Slab T} {ks : List Nat} {xs : List T}
    (h : SlabHolds o ks xs) (idOf : T → Std.U32)
    (keys : ∀ key x, o.slots.val[key]? = some (some x) → (idOf x).val = key)
    (f : T → R) (rid : R → UInt32) (hr : ∀ x, rid (f x) = u32 (idOf x)) (id : Std.U32) :
    (xs.map f).find? (fun r => rid r == u32 id) = (slotItem o id.val).map f := by
  have own : ∀ j (hj : j < xs.length) (hj' : j < ks.length), (idOf xs[j]).val = ks[j] :=
    fun j hj hj' => keys _ _ (h.2.2.2.2.2.1 j hj hj').2
  cases hs : slotItem o id.val with
  | some x =>
    obtain ⟨k, hk, hk', at_, ex⟩ := slotItem_some h hs
    simp only [Option.map_some]
    rw [List.find?_eq_some_iff_getElem]
    have idx : (idOf x).val = id.val := by rw [← ex, own k hk hk', at_]
    refine ⟨by simp [hr, ← u32_toNat', UInt32.toNat_inj] at idx ⊢; exact idx, k, by simpa using hk,
      by simp [ex], fun j hj => ?_⟩
    simp only [List.getElem_map, hr, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro e
    have same := u32_inj e
    rw [own j (by omega) (by omega), ← at_] at same
    exact absurd ((List.Nodup.getElem_inj_iff h.2.2.2.2.1).mp same) (by omega)
  | none =>
    simp only [Option.map_none]
    rw [List.find?_eq_none]
    intro r mem e
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    simp only [hr, beq_iff_eq] at e
    have same := u32_inj e
    have hj' : j < ks.length := by rw [h.2.1]; exact hj
    rw [own j hj hj'] at same
    rw [← same, slotItem_at h j hj hj'] at hs
    cases hs

/-- RFC 4254 section 5: the channel numbered `id` in the view is the channel
in slot `id`. -/
theorem channel_view {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    (wf : Wf s) (id : Std.U32) :
    SshSpec.channel (view m c s) (u32 id) = (slotItem s.channels id.val).map (channel m) := by
  obtain ⟨ks, h⟩ := wf.channels
  exact find_view h (·.id) wf.channelKeys (channel m) (·.localId) (fun _ => rfl) id

/-- RFC 4254 section 5.1: the open numbered `id` in the view is the open in
slot `id`. -/
theorem opening_view {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    (wf : Wf s) (id : Std.U32) :
    (view m c s).openings.find? (fun o => o.localId == u32 id) =
      (slotItem s.openings id.val).map (opening m) := by
  obtain ⟨ks, h⟩ := wf.openings
  exact find_view h (·.id) wf.openingKeys (opening m) (·.localId) (fun _ => rfl) id

theorem cast_usize_val (id : Std.U32) : (UScalar.cast .Usize id).val = id.val := by
  simp

/-- `find_channel id` is the key `id` when the view has channel `id`, and
nothing otherwise. -/
theorem find_channel_spec {bi : world.Bytes B} {wi : world.World W B N M}
    {ai : world.Accounts A B} {m : Model B N M A} {c : SshSpec.Config}
    {s : engine.Ssh B W A N M} (wf : Wf s) (id : Std.U32) :
    ∃ r, engine.Ssh.find_channel bi wi ai s id = ok r ∧
      match r with
      | none => SshSpec.channel (view m c s) (u32 id) = none
      | some key => key.val = id.val ∧ ∃ ch, s.channels.slots.val[key.val]? = some (some ch) ∧
          SshSpec.channel (view m c s) (u32 id) = some (channel m ch) := by
  have get := get_spec s.channels (UScalar.cast .Usize id)
  rw [cast_usize_val] at get
  have view := channel_view (m := m) (c := c) wf id
  unfold engine.Ssh.find_channel
  simp only [lift, bind_ok, get]
  cases hs : slotItem s.channels id.val with
  | none => exact ⟨none, rfl, by rw [view, hs]; rfl⟩
  | some ch =>
    refine ⟨some (UScalar.cast .Usize id), rfl, cast_usize_val id, ch, ?_, by rw [view, hs]; rfl⟩
    rw [cast_usize_val]
    unfold slotItem at hs
    split at hs <;> simp_all

/-- `find_opening id` is the key `id` when the view has an open numbered `id`,
and nothing otherwise. -/
theorem find_opening_spec {bi : world.Bytes B} {wi : world.World W B N M}
    {ai : world.Accounts A B} {m : Model B N M A} {c : SshSpec.Config}
    {s : engine.Ssh B W A N M} (wf : Wf s) (id : Std.U32) :
    ∃ r, connection.Ssh.find_opening bi wi ai s id = ok r ∧
      match r with
      | none => (view m c s).openings.find? (fun o => o.localId == u32 id) = none
      | some key => key.val = id.val ∧ ∃ o, s.openings.slots.val[key.val]? = some (some o) ∧
          (view m c s).openings.find? (fun o => o.localId == u32 id) = some (opening m o) := by
  have get := get_spec s.openings (UScalar.cast .Usize id)
  rw [cast_usize_val] at get
  have view := opening_view (m := m) (c := c) wf id
  unfold connection.Ssh.find_opening
  simp only [lift, bind_ok, get]
  cases hs : slotItem s.openings id.val with
  | none => exact ⟨none, rfl, by rw [view, hs]; rfl⟩
  | some o =>
    refine ⟨some (UScalar.cast .Usize id), rfl, cast_usize_val id, o, ?_, by rw [view, hs]; rfl⟩
    rw [cast_usize_val]
    unfold slotItem at hs
    split at hs <;> simp_all

/-- The pending requests of the first channel numbered `id` are those of the
channel in slot `id`. -/
theorem requestsIn_slot {m : Model B N M A} {o : ring.Slab (engine.Channel B)} {ks : List Nat}
    {xs : List (engine.Channel B)} (h : SlabHolds o ks xs)
    (keys : ∀ key (x : engine.Channel B), o.slots.val[key]? = some (some x) → x.id.val = key)
    (id : Std.U32) :
    requestsIn m xs (u32 id) =
      ((slotItem o id.val).map fun ch => (ringList ch.requests_in).map (pendingRequest m)).getD [] := by
  have found := find_view h (·.id) keys (fun x => x) (fun x => u32 x.id) (fun _ => rfl) id
  rw [List.map_id'] at found
  unfold requestsIn
  rw [found]
  cases slotItem o id.val <;> rfl

theorem requestsOut_slot {m : Model B N M A} {o : ring.Slab (engine.Channel B)} {ks : List Nat}
    {xs : List (engine.Channel B)} (h : SlabHolds o ks xs)
    (keys : ∀ key (x : engine.Channel B), o.slots.val[key]? = some (some x) → x.id.val = key)
    (id : Std.U32) :
    requestsOut m xs (u32 id) =
      ((slotItem o id.val).map fun ch => (ringList ch.requests_out).map (pendingRequest m)).getD [] := by
  have found := find_view h (·.id) keys (fun x => x) (fun x => u32 x.id) (fun _ => rfl) id
  rw [List.map_id'] at found
  unfold requestsOut
  rw [found]
  cases slotItem o id.val <;> rfl

/-- The channel slab with `ch'` written over the channel `ch` at `key`. -/
structure Written (o o' : ring.Slab (engine.Channel B)) (key : Nat) (ch' : engine.Channel B) : Prop where
  slots : o'.slots.val = o.slots.val.set key (some ch')
  order : o'.order = o.order
  len : o'.len = o.len

theorem slotItem_written {o o' : ring.Slab (engine.Channel B)} {key : Nat} {ch ch' : engine.Channel B}
    (held : o.slots.val[key]? = some (some ch)) (w : Written o o' key ch') (j : Nat) :
    slotItem o' j = if j = key then some ch' else slotItem o j := by
  have inside : key < o.slots.val.length := (List.getElem?_eq_some_iff.mp held).1
  by_cases e : j = key
  · subst e
    simp only [↓reduceIte]
    unfold slotItem
    rw [w.slots, List.getElem?_set_self inside]
  · simp only [e, ↓reduceIte]
    unfold slotItem
    rw [w.slots, List.getElem?_set_ne (Ne.symm e)]

/-- Writing a channel back over its own slot, with the same number, keeps
`Wf`'s facts about the channel slab: it holds the old list with that one item
replaced, at the same keys. -/
theorem written_holds {o o' : ring.Slab (engine.Channel B)} {ks : List Nat}
    {xs : List (engine.Channel B)} (h : SlabHolds o ks xs) {key : Nat} {ch ch' : engine.Channel B}
    (held : o.slots.val[key]? = some (some ch)) (w : Written o o' key ch') :
    ∃ k, ∃ (hk : k < xs.length) (hk' : k < ks.length), ks[k] = key ∧ xs[k] = ch ∧
      SlabHolds o' ks (xs.set k ch') := by
  have item : slotItem o key = some ch := by unfold slotItem; rw [held]
  obtain ⟨k, hk, hk', at_, ex⟩ := slotItem_some h item
  exact ⟨k, hk, hk', at_, ex, SlabHolds.write h k hk hk' ch' (at_ ▸ w.slots) w.order w.len⟩

/-- The channels of the view after the write: the spec's `putChannel`. -/
theorem written_channels {m : Model B N M A} {o o' : ring.Slab (engine.Channel B)} {ks : List Nat}
    {xs : List (engine.Channel B)} (h : SlabHolds o ks xs)
    (keys : ∀ key (x : engine.Channel B), o.slots.val[key]? = some (some x) → x.id.val = key)
    {key : Nat} {ch ch' : engine.Channel B} (held : o.slots.val[key]? = some (some ch))
    (same : ch'.id = ch.id) (w : Written o o' key ch') :
    (slabList o').map (channel m) = (xs.map (channel m)).map
      (fun old => if old.localId = (channel m ch').localId then channel m ch' else old) := by
  obtain ⟨k, hk, hk', at_, ex, h'⟩ := written_holds h held w
  rw [slabList_of_holds h']
  apply List.ext_getElem (by simp)
  intro j hj _
  have hjx : j < xs.length := by simpa using hj
  have hjk : j < ks.length := by rw [h.2.1]; exact hjx
  have chKey : ch.id.val = key := keys _ _ held
  simp only [List.getElem_map, List.getElem_set]
  split
  · rename_i e
    subst e
    have eqId : (channel m xs[k]).localId = (channel m ch').localId := by
      simp only [channel, ex, same]
    simp [eqId]
  · rename_i ne
    have own : xs[j].id.val = ks[j] := keys _ _ (h.2.2.2.2.2.1 j hjx hjk).2
    have differ : (channel m xs[j]).localId ≠ (channel m ch').localId := by
      intro e
      have ids := u32_inj e
      rw [own, same, chKey, ← at_] at ids
      exact ne ((List.Nodup.getElem_inj_iff h.2.2.2.2.1).mp ids).symm
    simp [differ]

theorem written_keys {o o' : ring.Slab (engine.Channel B)} {key : Nat} {ch ch' : engine.Channel B}
    (keys : ∀ key (x : engine.Channel B), o.slots.val[key]? = some (some x) → x.id.val = key)
    (held : o.slots.val[key]? = some (some ch)) (same : ch'.id = ch.id) (w : Written o o' key ch') :
    ∀ key' (x : engine.Channel B), o'.slots.val[key']? = some (some x) → x.id.val = key' := by
  have inside : key < o.slots.val.length := (List.getElem?_eq_some_iff.mp held).1
  intro key' x slot
  rw [w.slots] at slot
  by_cases e : key = key'
  · subst e
    rw [List.getElem?_set_self inside] at slot
    simp only [Option.some.injEq] at slot
    rw [← slot, same]
    exact keys _ _ held
  · rw [List.getElem?_set_ne e] at slot
    exact keys _ _ slot

/-- After the write, the requests of the channel numbered `id` are the new
channel's at its own number and unchanged at every other number. -/
theorem written_requests {m : Model B N M A} {o o' : ring.Slab (engine.Channel B)} {ks : List Nat}
    (h : SlabHolds o ks (slabList o))
    (keys : ∀ key (x : engine.Channel B), o.slots.val[key]? = some (some x) → x.id.val = key)
    {key : Nat} {ch ch' : engine.Channel B} (held : o.slots.val[key]? = some (some ch))
    (same : ch'.id = ch.id) (w : Written o o' key ch') (id : UInt32) :
    requestsIn m (slabList o') id = (if id = u32 ch.id then
        (ringList ch'.requests_in).map (pendingRequest m) else requestsIn m (slabList o) id) ∧
      requestsOut m (slabList o') id = (if id = u32 ch.id then
        (ringList ch'.requests_out).map (pendingRequest m) else requestsOut m (slabList o) id) := by
  obtain ⟨k, hk, hk', at_, ex, h'⟩ := written_holds h held w
  have l' := slabList_of_holds h'
  have keys' := written_keys keys held same w
  have chKey : ch.id.val = key := keys _ _ held
  have byNum : id = u32 { bv := id.toBitVec } := rfl
  generalize hn : ({ bv := id.toBitVec } : Std.U32) = n at byNum
  subst byNum
  have h'' : SlabHolds o' ks (slabList o') := by rw [l']; exact h'
  rw [requestsIn_slot h'' keys', requestsIn_slot h keys, requestsOut_slot h'' keys',
    requestsOut_slot h keys, slotItem_written held w]
  by_cases e : n.val = key
  · have num : u32 n = u32 ch.id := by
      apply UInt32.toNat_inj.mp
      rw [u32_toNat', u32_toNat', e, chKey]
    simp [e, num]
  · have num : ¬ u32 n = u32 ch.id := fun eq => e (by rw [u32_inj eq, chKey])
    simp only [e, num, ↓reduceIte, and_self]

/-- RFC 4254 section 5: writing back a changed channel over its own slot,
with the same number and the same request rings, is the spec's
`putChannel`. -/
theorem put_channel_view {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    (wf : Wf s) {key : Nat} {ch ch' : engine.Channel B}
    (held : s.channels.slots.val[key]? = some (some ch)) (same : ch'.id = ch.id)
    (rin : ch'.requests_in = ch.requests_in) (rout : ch'.requests_out = ch.requests_out)
    {o' : ring.Slab (engine.Channel B)} (w : Written s.channels o' key ch') :
    view m c { s with channels := o' } = SshSpec.putChannel (view m c s) (channel m ch') := by
  obtain ⟨ks, h⟩ := wf.channels
  have chans := written_channels (m := m) h wf.channelKeys held same w
  have chKey : ch.id.val = key := wf.channelKeys _ _ held
  have item : slotItem s.channels key = some ch := by unfold slotItem; rw [held]
  have reqs := written_requests (m := m) h wf.channelKeys held same w
  have reqIn : requestsIn m (slabList o') = requestsIn m (slabList s.channels) := by
    funext id
    rw [(reqs id).1]
    split
    · rename_i e
      subst e
      rw [requestsIn_slot h wf.channelKeys, chKey, item, rin]
      rfl
    · rfl
  have reqOut : requestsOut m (slabList o') = requestsOut m (slabList s.channels) := by
    funext id
    rw [(reqs id).2]
    split
    · rename_i e
      subst e
      rw [requestsOut_slot h wf.channelKeys, chKey, item, rout]
      rfl
    · rfl
  have e : view m c { s with channels := o' } = { view m c s with
      channels := (slabList o').map (channel m), requestsIn := requestsIn m (slabList o'),
      requestsOut := requestsOut m (slabList o') } := rfl
  rw [e, chans, reqIn, reqOut]
  rfl

/-- The same when the write changes the channel's request rings: the view's
`requestsIn` and `requestsOut` change at the channel's number only, to the
new rings. -/
theorem put_channel_view_requests {m : Model B N M A} {c : SshSpec.Config}
    {s : engine.Ssh B W A N M} (wf : Wf s) {key : Nat} {ch ch' : engine.Channel B}
    (held : s.channels.slots.val[key]? = some (some ch)) (same : ch'.id = ch.id)
    {o' : ring.Slab (engine.Channel B)} (w : Written s.channels o' key ch') :
    view m c { s with channels := o' } =
      { SshSpec.putChannel (view m c s) (channel m ch') with
        requestsIn := fun id => if id = u32 ch.id then
          (ringList ch'.requests_in).map (pendingRequest m) else (view m c s).requestsIn id
        requestsOut := fun id => if id = u32 ch.id then
          (ringList ch'.requests_out).map (pendingRequest m) else (view m c s).requestsOut id } := by
  obtain ⟨ks, h⟩ := wf.channels
  have chans := written_channels (m := m) h wf.channelKeys held same w
  have reqs := written_requests (m := m) h wf.channelKeys held same w
  have e : view m c { s with channels := o' } = { view m c s with
      channels := (slabList o').map (channel m), requestsIn := requestsIn m (slabList o'),
      requestsOut := requestsOut m (slabList o') } := rfl
  rw [e, chans, funext fun id => (reqs id).1, funext fun id => (reqs id).2]
  rfl

end SshRefines
