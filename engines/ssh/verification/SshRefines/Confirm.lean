import SshRefines.OpenReply

/-! # The peer's confirmation of one of our opens (RFC 4254 sections 5.1-5.2)

`peer_free_spec`: `peer_free` is `SshSpec.peerFree` of the view (no live
channel and no pending open uses the peer's number). `open_to_channel`: the
open in slot `id` leaves its slot and a fresh channel with the same number
takes the channel slot, which is the spec's filter of the opens and
`newChannel` appended to the channels. `receive_confirmation_spec`:
`receive_confirmation` is `SshSpec.receiveConfirmation` of the view. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- The spec's test for an open already answered with peer number `peer`. -/
def peerOpen (m : Model B N M A) (peer : Std.U32) (o : engine.Opening B) : Bool :=
  (opening m o).peer == some (u32 peer)

theorem peer_free_loop_spec (m : Model B N M A) (s : engine.Ssh B W A N M)
    {ks : List Nat} {xs : List (engine.Opening B)} (h : SlabHolds s.openings ks xs)
    (peer : Std.U32) :
    ∀ (k : Nat) (pos : Usize), xs.length - pos.val = k → pos.val ≤ xs.length →
      connection.Ssh.peer_free_loop s peer pos = ok (!(xs.drop pos.val).any (peerOpen m peer)) := by
  intro k
  induction k with
  | zero =>
    intro pos hk hp
    have stop : ¬ pos < s.openings.len := by have := h.1; scalar_tac
    rw [connection.Ssh.peer_free_loop]
    simp only [ring.Slab.impl.len, bind_ok, stop, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro pos hk hp
    have hpx : pos.val < xs.length := by omega
    have hpk : pos.val < ks.length := by rw [h.2.1]; exact hpx
    have go : pos < s.openings.len := by have := h.1; scalar_tac
    obtain ⟨kr, hkr, hkrv⟩ := key_at_spec h pos
    rw [List.getElem?_eq_getElem hpk] at hkrv
    obtain ⟨key, rfl, hkey⟩ : ∃ key, kr = some key ∧ key.val = ks[pos.val] := by
      cases kr with
      | none => simp at hkrv
      | some key => exact ⟨key, rfl, by simpa using hkrv⟩
    have slot := slotItem_at h pos.val hpx hpk
    rw [← hkey] at slot
    have get := SlabProofs.get_spec s.openings key
    rw [slot] at get
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hp1v
    have split : xs.drop pos.val = xs[pos.val] :: xs.drop (pos.val + 1) :=
      List.drop_eq_getElem_cons hpx
    rw [connection.Ssh.peer_free_loop]
    simp only [ring.Slab.impl.len, bind_ok, go, ↓reduceIte, hkr, get]
    rw [split, List.any_cons]
    have rest := ih p1 (by omega) (by omega)
    rw [hp1v] at rest
    cases hpo : xs[pos.val].peer with
    | none =>
      have np : peerOpen m peer xs[pos.val] = false := by simp [peerOpen, opening, hpo]
      simp only [engine.holds_u32, bind_ok, Bool.false_eq_true, ↓reduceIte, hp1, rest, np,
        Bool.false_or]
    | some x =>
      by_cases e : x = peer
      · have yp : peerOpen m peer xs[pos.val] = true := by simp [peerOpen, opening, hpo, e]
        simp [engine.holds_u32, e, yp]
      · have np : peerOpen m peer xs[pos.val] = false := by
          simp only [peerOpen, opening, hpo, Option.map_some, beq_eq_false_iff_ne, ne_eq,
            Option.some.injEq]
          exact fun same => e (UScalar.eq_of_val_eq (u32_inj same))
        simp only [engine.holds_u32, e, decide_false, bind_ok, Bool.false_eq_true,
          ↓reduceIte, hp1, rest, np, Bool.false_or]

/-- RFC 4254 sections 5.1, 5.3: `peer_free` is `SshSpec.peerFree` of the
view. -/
theorem peer_free_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (peer : Std.U32) :
    connection.Ssh.peer_free bi wi ai s peer = ok (SshSpec.peerFree (view m c s) (u32 peer)) := by
  obtain ⟨r, hr, hrv⟩ := live_by_peer_spec bi wi ai m c s wf peer
  obtain ⟨ks, h⟩ := wf.openings
  have loop := peer_free_loop_spec m s h peer _ 0#usize rfl (by simp)
  have z : (0#usize : Usize).val = 0 := rfl
  rw [z, List.drop_zero, slabList_of_holds h] at loop
  have opens : (view m c s).openings.any (fun o => o.peer == some (u32 peer)) =
      (slabList s.openings).any (peerOpen m peer) := by
    simp only [view, List.any_map]
    rfl
  have chans : (view m c s).channels.any
      (fun ch => ch.peer == u32 peer && !(ch.sentClose && ch.receivedClose)) =
      ((view m c s).channels.find? (fun ch => livePeer (u32 peer) ch)).isSome := by
    rw [any_eq_find]
    rfl
  unfold connection.Ssh.peer_free SshSpec.peerFree
  rw [opens, chans, slabList_of_holds h]
  simp only [hr, bind_ok]
  cases hf : (view m c s).channels.find? (fun ch => livePeer (u32 peer) ch) with
  | none =>
    rw [hf] at hrv
    subst hrv
    simp [loop]
  | some g =>
    rw [hf] at hrv
    obtain ⟨key, ch, rfl, _, _⟩ := hrv
    simp

/-- RFC 4254 sections 5.1, 5.4: the open in slot `id` becomes a channel with
the same number. The open leaves its slot (the spec's filter on the number)
and a fresh channel takes the free channel slot (the spec's `newChannel`,
appended); no channel's requests change. -/
theorem open_to_channel (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    {s : engine.Ssh B W A N M} (wf : Wf s) (ag : Agrees s.settings c) {id : Std.U32}
    {o0 : engine.Opening B} (hs : slotItem s.openings id.val = some o0)
    (peer window maxPacket : Std.U32) :
    ∃ o' st sp chs',
      ring.Slab.remove s.openings (UScalar.cast .Usize id) = ok (some o0, o') ∧
      connection.Ssh.new_channel bi wi ai { s with openings := o' } o0 peer window maxPacket =
        ok (freshChannel s.settings o0 peer window maxPacket st,
          { s with openings := o', spare := sp }) ∧
      ring.Slab.insert s.channels (UScalar.cast .Usize id)
        (freshChannel s.settings o0 peer window maxPacket st) = ok (true, chs') ∧
      Wf { s with openings := o', spare := sp, channels := chs' } ∧
      view m c { s with openings := o', spare := sp, channels := chs' } =
        { view m c s with
          openings := (view m c s).openings.filter (fun x => x.localId != u32 id)
          channels := (view m c s).channels ++
            [SshSpec.newChannel c (opening m o0) (u32 peer) (u32 window) (u32 maxPacket)] } := by
  obtain ⟨o', hrem, opensAfter, w1⟩ := drop_opening (m := m) wf hs
  obtain ⟨oks, hoks⟩ := wf.openings
  obtain ⟨k, hk, hk', at_, ex⟩ := slotItem_some hoks hs
  have oid : o0.id.val = id.val := by rw [← ex, own_of_keys hoks (·.id) wf.openingKeys k hk hk', at_]
  have o0mem : o0 ∈ slabList s.openings := ex ▸ List.getElem_mem hk
  have restIds : ∀ o ∈ slabList o', o.id ≠ o0.id := by
    intro o mo same
    have mem : opening m o ∈ (slabList o').map (opening m) := List.mem_map_of_mem mo
    rw [opensAfter] at mem
    have ne := (List.mem_filter.mp mem).2
    simp only [opening, bne_iff_ne, ne_eq] at ne
    exact ne (UInt32.toNat_inj.mp (by rw [u32_toNat', u32_toNat', same, oid]))
  obtain ⟨st, sp, hnew, ready, spWf, spLen, spRest⟩ := new_channel_spec bi wi ai
    { s with openings := o' } wf.spare wf.spares o0 peer window maxPacket
  let ch := freshChannel s.settings o0 peer window maxPacket st
  obtain ⟨cks, hcks⟩ := wf.channels
  have cown := own_of_keys hcks (·.id) wf.channelKeys
  have free : id.val ∉ cks := by
    intro mem
    obtain ⟨j, hj', hjk⟩ := List.getElem_of_mem mem
    have hj : j < (slabList s.channels).length := by rw [← hcks.2.1]; exact hj'
    have cid := cown j hj hj'
    rw [hjk, ← oid] at cid
    exact wf.disjoint _ (List.getElem_mem hj) o0 o0mem (UScalar.eq_of_val_eq cid)
  have inside : id.val < s.channels.slots.val.length := by
    rw [wf.channelSlots, ← wf.openingSlots]
    exact key_inside hoks id.val (by rw [← at_]; exact List.getElem_mem hk')
  have roomC : (slabList s.channels).length < s.channels.order.val.length := by
    rw [hcks.2.2.2.1, ← hcks.2.1]
    exact nodup_room hcks.2.2.2.2.1 (key_inside hcks) inside free
  obtain ⟨chs', hins, hheldC, cslots, _⟩ := insert_spec hcks (UScalar.cast .Usize id) ch
    roomC (by rw [cast_usize_val]; exact inside)
    (by rw [cast_usize_val]; exact free)
  rw [cast_usize_val] at hheldC
  have clist : slabList chs' = slabList s.channels ++ [ch] := slabList_of_holds hheldC
  have chId : ch.id.val = id.val := oid
  have chOwn : ∀ j (hj : j < (slabList s.channels ++ [ch]).length)
      (hj' : j < (cks ++ [id.val]).length),
      ((slabList s.channels ++ [ch])[j].id).val = (cks ++ [id.val])[j] := by
    intro j hj hj'
    have lens := hcks.2.1
    by_cases old : j < (slabList s.channels).length
    · rw [List.getElem_append_left old, List.getElem_append_left (by omega)]
      exact cown j old (by omega)
    · simp only [List.length_append, List.length_singleton] at hj hj'
      have last : j = (slabList s.channels).length := by omega
      subst last
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero, lens]
      exact chId
  refine ⟨o', st, sp, chs', hrem, hnew, hins, ?_, ?_⟩
  · exact { w1 with
      channels := slabWf_of_holds hheldC
      channelSlots := by rw [cslots]; exact wf.channelSlots
      channelKeys := keys_of_own hheldC (·.id) chOwn
      channelRings := fun x mem => by
        simp only [clist, List.mem_append, List.mem_singleton] at mem
        rcases mem with old | rfl
        · exact wf.channelRings x old
        · obtain ⟨b, qi, qo, _, _, _, lb, lqi⟩ := ready
          exact ⟨b, qi, qo, lb, lqi⟩
      caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl
      spare := spWf
      spareSlots := by rw [spLen]; exact wf.spareSlots
      spares := spRest
      disjoint := fun x mem o mo => by
        simp only [clist, List.mem_append, List.mem_singleton] at mem
        rcases mem with old | rfl
        · exact w1.disjoint x old o mo
        · exact fun same => restIds o mo same.symm }
  · obtain ⟨_, _, _, eb, eqi, eqo, _, _⟩ := ready
    have rinEq : requestsIn m (slabList s.channels ++ [ch]) =
        requestsIn m (slabList s.channels) := by
      funext n
      unfold requestsIn
      rw [List.find?_append]
      cases (slabList s.channels).find? (fun x => u32 x.id == n) with
      | some x => rfl
      | none => by_cases h : u32 o0.id = n <;> simp [h, ch, freshChannel, eqi]
    have routEq : requestsOut m (slabList s.channels ++ [ch]) =
        requestsOut m (slabList s.channels) := by
      funext n
      unfold requestsOut
      rw [List.find?_append]
      cases (slabList s.channels).find? (fun x => u32 x.id == n) with
      | some x => rfl
      | none => by_cases h : u32 o0.id = n <;> simp [h, ch, freshChannel, eqo]
    have fresh : channel m ch =
        SshSpec.newChannel c (opening m o0) (u32 peer) (u32 window) (u32 maxPacket) :=
      fresh_view m c ag o0 peer window maxPacket st eb
    have e1 : view m c { s with openings := o', spare := sp, channels := chs' } =
        { view m c s with
          openings := (slabList o').map (opening m)
          channels := (slabList chs').map (channel m)
          requestsIn := requestsIn m (slabList chs')
          requestsOut := requestsOut m (slabList chs') } := rfl
    rw [e1, opensAfter, clist, rinEq, routEq, List.map_append, List.map_cons, List.map_nil, fresh]
    rfl

/-- RFC 4254 sections 5.1-5.2: `receive_confirmation` is
`SshSpec.receiveConfirmation` of the view. Only a sent, unanswered open may
be confirmed, with a free peer number and no extra data; it becomes a
channel with the peer's full window, and the application is told. -/
theorem receive_confirmation_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c)
    (laws : Laws bi wi ai m c s.world)
    (out : (ringList s.output).length + 1 < s.output.slots.val.length)
    (notices : (ringList s.notices).length < s.notices.slots.val.length)
    (id peer window maxPacket : Std.U32) (data : B) :
    ∃ s', connection.Ssh.receive_confirmation bi wi ai s id peer window maxPacket data = ok s' ∧
      Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.receiveConfirmation c (view m c s) (u32 id) (u32 peer) (u32 window)
        (u32 maxPacket) (m.bytes data) := by
  have found := sent_open_view (m := m) (c := c) wf id
  obtain ⟨dis, hdis, wdis, kdis, vdis⟩ := disconnect_spec bi wi ai m c s wf laws out notices
    engine.PROTOCOL_ERROR
  rw [protocol_error] at vdis
  unfold connection.Ssh.receive_confirmation SshSpec.receiveConfirmation
  rw [sent_local_open_spec, found]
  simp only [bind_ok]
  cases hs : slotItem s.openings id.val with
  | none => exact ⟨dis, by simpa using hdis, wdis, kdis, by simpa using vdis⟩
  | some o0 =>
    cases aw : awaiting o0
    · exact ⟨dis, by simpa [Option.filter, aw] using hdis, wdis, kdis,
        by simpa [Option.filter, aw] using vdis⟩
    · simp only [Option.filter, aw, ↓reduceIte, Option.map_some]
      rw [peer_free_spec bi wi ai m c s wf peer]
      simp only [bind_ok]
      obtain ⟨sl, hsl, hslv⟩ := laws.asRef data
      by_cases pf : SshSpec.peerFree (view m c s) (u32 peer) = true
      case neg =>
        simp only [Bool.not_eq_true] at pf
        exact ⟨dis, by simpa [pf] using hdis, wdis, kdis, by simpa [pf] using vdis⟩
      have hnil : sl.val = [] ↔ m.bytes data = [] := by
        rw [← hslv, List.map_eq_nil_iff]
      by_cases de : m.bytes data = []
      case neg =>
        exact ⟨dis, by simpa [pf, hsl, core.slice.Slice.is_empty, hnil, de] using hdis, wdis, kdis,
          by simpa [pf, de] using vdis⟩
      obtain ⟨o', st, sp, chs', hrem, hnew, hins, w2, v2⟩ :=
        open_to_channel bi wi ai m c wf ag hs peer window maxPacket
      obtain ⟨r', hp, hh, hl⟩ := push_spec s.notices _ wf.notices (types.Notice.Opened id) notices
      refine ⟨{ s with openings := o', spare := sp, channels := chs', notices := r' }, ?_,
        { w2 with notices := ringWf_of_holds hh, caps := wf.caps.keep rfl rfl hl rfl rfl rfl rfl rfl },
        ⟨rfl, rfl⟩, ?_⟩
      · simp [pf, hsl, core.slice.Slice.is_empty, hnil, de, hrem, hnew, hins, hp]
      · have e1 : view m c { s with openings := o', spare := sp, channels := chs', notices := r' } =
            { view m c { s with openings := o', spare := sp, channels := chs' } with
              notices := (ringList r').map (notice m) } := rfl
        rw [e1, v2, ringList_of_holds hh]
        simp only [pf, de, Bool.not_true, Bool.false_or, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, List.map_append, List.map_cons, List.map_nil, notice]
        rfl

end SshRefines

#print axioms SshRefines.peer_free_spec
#print axioms SshRefines.open_to_channel
#print axioms SshRefines.receive_confirmation_spec
