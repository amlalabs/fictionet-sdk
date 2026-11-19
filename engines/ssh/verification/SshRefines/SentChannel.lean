import SshRefines.SentService
import SshRefines.OpenLocal
import SshRefines.Answer

/-! # Effects of sending connection messages (RFC 4254 sections 4, 5, 6.3, 7.1)

More arms of `SshSpec.sentEffects`, for the service queue's flush
(`flushService`): `live_by_peer_spec` (the first channel with a peer number
that has not closed both ways, `SshSpec.sentEffects`' search),
`sent_close_spec` (a sent CLOSE marks that channel), `sent_confirm_spec` (a
sent OPEN_CONFIRMATION confirms the channel and tells the application),
`sent_open_spec` (a sent CHANNEL_OPEN marks its pending open, `markSent`),
`sent_global_spec` (a global request waits for its reply; a tcpip-forward
records the remote listener) and `sent_request_spec` (a channel request waits
for its reply on its channel, `waitOut`; an X11 request records the grant).
Two machine limits of owner decision 1, stated on the spec state and asked
only where the Rust grows a list: `RemoteFits` and `RequestsOutFits`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- RFC 4254 section 5: the spec's search for the live channel with a peer
number (`SshSpec.sentEffects`, CHANNEL_REQUEST and CHANNEL_CLOSE). -/
def livePeer (peer : UInt32) (ch : SshSpec.Channel) : Bool :=
  ch.peer == peer && !(ch.sentClose && ch.receivedClose)

theorem live_by_peer_loop_spec (m : Model B N M A) (s : engine.Ssh B W A N M)
    {ks : List Nat} {xs : List (engine.Channel B)} (h : SlabHolds s.channels ks xs)
    (peer : Std.U32) :
    ∀ (k : Nat) (pos : Usize), xs.length - pos.val = k → pos.val ≤ xs.length →
      ∃ r, engine.Ssh.live_by_peer_loop s peer pos = ok r ∧
        match (xs.drop pos.val).find? (fun ch => livePeer (u32 peer) (channel m ch)) with
        | none => r = none
        | some ch => ∃ key, r = some key ∧ s.channels.slots.val[key.val]? = some (some ch) := by
  intro k
  induction k with
  | zero =>
    intro pos hk hp
    have stop : ¬ pos < s.channels.len := by have := h.1; scalar_tac
    refine ⟨none, ?_, ?_⟩
    · rw [engine.Ssh.live_by_peer_loop]
      simp only [ring.Slab.impl.len, bind_ok, stop, ↓reduceIte]
    · rw [List.drop_eq_nil_of_le (by omega)]
      rfl
  | succ k ih =>
    intro pos hk hp
    have hpx : pos.val < xs.length := by omega
    have hpk : pos.val < ks.length := by rw [h.2.1]; exact hpx
    have go : pos < s.channels.len := by have := h.1; scalar_tac
    obtain ⟨kr, hkr, hkrv⟩ := key_at_spec h pos
    rw [List.getElem?_eq_getElem hpk] at hkrv
    obtain ⟨key, rfl, hkey⟩ : ∃ key, kr = some key ∧ key.val = ks[pos.val] := by
      cases kr with
      | none => simp at hkrv
      | some key => exact ⟨key, rfl, by simpa using hkrv⟩
    have slot := slotItem_at h pos.val hpx hpk
    rw [← hkey] at slot
    have get := SlabProofs.get_spec s.channels key
    rw [slot] at get
    have cap := h.2.2.1
    have vcap := s.channels.slots.property
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hp1v
    have split : xs.drop pos.val = xs[pos.val] :: xs.drop (pos.val + 1) :=
      List.drop_eq_getElem_cons hpx
    have held : s.channels.slots.val[key.val]? = some (some xs[pos.val]) := by
      rw [hkey]; exact (h.2.2.2.2.2.1 pos.val hpx hpk).2
    rw [engine.Ssh.live_by_peer_loop]
    simp only [ring.Slab.impl.len, bind_ok, go, ↓reduceIte, hkr, get]
    rw [split, List.find?_cons]
    have pe : (channel m xs[pos.val]).peer == u32 peer ↔ xs[pos.val].peer = peer := by
      simp only [channel, beq_iff_eq]
      exact ⟨fun e => UScalar.eq_of_val_eq (u32_inj e), fun e => e ▸ rfl⟩
    by_cases hpeer : xs[pos.val].peer = peer
    · by_cases hboth : xs[pos.val].sent_close = true ∧ xs[pos.val].received_close = true
      · have np : livePeer (u32 peer) (channel m xs[pos.val]) = false := by
          simp [livePeer, channel, hboth.1, hboth.2]
        simp only [hpeer, ↓reduceIte, hboth.1, hboth.2, hp1, bind_ok, np]
        obtain ⟨r, hr, hrv⟩ := ih p1 (by omega) (by omega)
        rw [hp1v] at hrv
        exact ⟨r, hr, hrv⟩
      · have yp : livePeer (u32 peer) (channel m xs[pos.val]) = true := by
          simp only [livePeer, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
          refine ⟨pe.mpr hpeer, ?_⟩
          simp only [channel]
          cases h1 : xs[pos.val].sent_close <;> cases h2 : xs[pos.val].received_close <;>
            simp_all
        refine ⟨some key, ?_, ?_⟩
        · cases h1 : xs[pos.val].sent_close <;> cases h2 : xs[pos.val].received_close <;>
            simp_all
        · simp only [yp]
          exact ⟨key, rfl, held⟩
    · have np : livePeer (u32 peer) (channel m xs[pos.val]) = false := by
        simp only [livePeer, Bool.and_eq_false_iff]
        left
        exact Bool.eq_false_iff.mpr (fun e => hpeer (pe.mp e))
      simp only [hpeer, ↓reduceIte, hp1, bind_ok, np]
      obtain ⟨r, hr, hrv⟩ := ih p1 (by omega) (by omega)
      rw [hp1v] at hrv
      exact ⟨r, hr, hrv⟩

/-- RFC 4254 section 5: `live_by_peer` finds the channel the spec's search
finds, at its key. -/
theorem live_by_peer_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (peer : Std.U32) :
    ∃ r, engine.Ssh.live_by_peer bi wi ai s peer = ok r ∧
      match (view m c s).channels.find? (fun ch => livePeer (u32 peer) ch) with
      | none => r = none
      | some g => ∃ key ch, r = some key ∧ s.channels.slots.val[key.val]? = some (some ch) ∧
          g = channel m ch := by
  obtain ⟨ks, h⟩ := wf.channels
  obtain ⟨r, hr, hrv⟩ := live_by_peer_loop_spec m s h peer _ 0#usize rfl (by simp)
  refine ⟨r, hr, ?_⟩
  have z : (0#usize : Usize).val = 0 := rfl
  rw [z, List.drop_zero] at hrv
  have e : (view m c s).channels.find? (fun ch => livePeer (u32 peer) ch) =
      ((slabList s.channels).find? (fun ch => livePeer (u32 peer) (channel m ch))).map
        (channel m) := by
    simp only [view, List.find?_map]
    rfl
  rw [e]
  cases hf : (slabList s.channels).find? (fun ch => livePeer (u32 peer) (channel m ch)) with
  | none => rw [hf] at hrv; exact hrv
  | some ch =>
    rw [hf] at hrv
    obtain ⟨key, rfl, held⟩ := hrv
    exact ⟨key, ch, rfl, held, rfl⟩

/-- RFC 4254 section 5.3: a sent CLOSE marks the live channel with that peer
number. -/
theorem sent_close_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (peer : Std.U32) :
    ∃ s', engine.Ssh.sent_effects bi wi ai s (.ChannelClose peer) = ok s' ∧ Wf s' ∧
      Keeps s s' ∧ view m c s' = SshSpec.sentEffects c (view m c s) (.channelClose (u32 peer)) := by
  obtain ⟨r, hr, hrv⟩ := live_by_peer_spec bi wi ai m c s wf peer
  have spec : SshSpec.sentEffects c (view m c s) (.channelClose (u32 peer)) =
      match (view m c s).channels.find? (fun ch => livePeer (u32 peer) ch) with
      | none => view m c s
      | some ch => SshSpec.putChannel (view m c s) { ch with sentClose := true } := rfl
  rw [spec]
  cases hg : (view m c s).channels.find? (fun ch => livePeer (u32 peer) ch) with
  | none =>
    rw [hg] at hrv
    subst hrv
    exact ⟨s, by simp [engine.Ssh.sent_effects, hr, engine.Ssh.channel_at], wf, ⟨rfl, rfl⟩, rfl⟩
  | some g =>
    rw [hg] at hrv
    obtain ⟨key, ch, rfl, held, rfl⟩ := hrv
    have hs : slotItem s.channels key.val = some ch := by unfold slotItem; rw [held]
    obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels key
    rw [hs] at hget
    obtain ⟨bslots, border, blen⟩ := hback ch hs { ch with sent_close := true }
    have w : Written s.channels (back (some { ch with sent_close := true })) key.val
        { ch with sent_close := true } := ⟨bslots, border, blen⟩
    have wfw := Wf.written (ch' := { ch with sent_close := true }) wf held rfl rfl rfl rfl w
    have put := put_channel_view (m := m) (c := c) (ch' := { ch with sent_close := true }) wf held
      rfl rfl rfl w
    refine ⟨{ s with channels := back (some { ch with sent_close := true }) }, ?_, wfw,
      ⟨rfl, rfl⟩, ?_⟩
    · simp [engine.Ssh.sent_effects, hr, engine.Ssh.channel_at, hget]
    · rw [put]
      rfl

/-- RFC 4254 section 5.1: a sent OPEN_CONFIRMATION confirms our channel with
that number when its peer number matches, and tells the application. -/
theorem sent_confirm_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (peer id : Std.U32) (window maxPacket : UInt32) (extra : Ssh.Bytes) :
    ∃ s', engine.Ssh.sent_effects bi wi ai s (.ChannelOpenConfirmation peer id) = ok s' ∧
      Wf s' ∧ Keeps s s' ∧ view m c s' = SshSpec.sentEffects c (view m c s)
        (.channelOpenConfirmation (u32 peer) (u32 id) window maxPacket extra) := by
  obtain ⟨r, hr, hrv⟩ := find_channel_spec (bi := bi) (wi := wi) (ai := ai) (m := m) (c := c) wf id
  have spec : SshSpec.sentEffects c (view m c s)
      (.channelOpenConfirmation (u32 peer) (u32 id) window maxPacket extra) =
      match SshSpec.channel (view m c s) (u32 id) with
      | none => view m c s
      | some ch => if ch.peer = u32 peer then
          { SshSpec.putChannel (view m c s) { ch with confirmed := true } with
            notices := (view m c s).notices ++ [.opened (u32 id)] }
        else view m c s := rfl
  rw [spec]
  cases r with
  | none =>
    rw [hrv]
    exact ⟨s, by simp [engine.Ssh.sent_effects, hr, engine.Ssh.channel_at], wf, ⟨rfl, rfl⟩, rfl⟩
  | some key =>
    obtain ⟨hkey, ch, held, hch⟩ := hrv
    rw [hch]
    have hs : slotItem s.channels key.val = some ch := by unfold slotItem; rw [held]
    obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels key
    rw [hs] at hget
    have pe : (channel m ch).peer = u32 peer ↔ ch.peer = peer :=
      ⟨fun e => UScalar.eq_of_val_eq (u32_inj e), fun e => by simp [channel, e]⟩
    by_cases hp : ch.peer = peer
    · subst hp
      obtain ⟨bslots, border, blen⟩ := hback ch hs { ch with confirmed := true }
      have w : Written s.channels (back (some { ch with confirmed := true })) key.val
          { ch with confirmed := true } := ⟨bslots, border, blen⟩
      have wfw := Wf.written (ch' := { ch with confirmed := true }) wf held rfl rfl rfl rfl w
      have put := put_channel_view (m := m) (c := c) (ch' := { ch with confirmed := true }) wf
        held rfl rfl rfl w
      let s1 : engine.Ssh B W A N M := { s with channels := back (some { ch with confirmed := true }) }
      obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s1.notices _ wfw.notices
        (types.Notice.Opened id) fitsNotices
      refine ⟨{ s1 with notices := r' }, ?_,
        { wfw with notices := ringWf_of_holds hheld,
                   caps := wfw.caps.keep rfl rfl hlen rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
      · have hpush' : s.notices.push (types.Notice.Opened id) = ok (true, r') := hpush
        simp [engine.Ssh.sent_effects, hr, engine.Ssh.channel_at, hget, hpush', s1]
      · have e : view m c { s1 with notices := r' } =
            { view m c s1 with notices := (view m c s1).notices ++ [.opened (u32 id)] } := by
          simp [view, ringList_of_holds hheld, notice, s1]
        rw [e, put]
        dsimp only
        simp only [channel, ↓reduceIte]
        rfl
    · obtain ⟨bslots, border, blen⟩ := hback ch hs ch
      have w : Written s.channels (back (some ch)) key.val ch := ⟨bslots, border, blen⟩
      have same := written_same held w
      have np : ¬ (channel m ch).peer = u32 peer := fun e => hp (pe.mp e)
      refine ⟨s, ?_, wf, ⟨rfl, rfl⟩, ?_⟩
      · simp [engine.Ssh.sent_effects, hr, engine.Ssh.channel_at, hget, hp, same]
      · dsimp only
        simp only [np, ↓reduceIte]

theorem set_opt_none {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => rfl
  | cons hd tl ih =>
    unfold List.set_opt
    split <;> simp [ih]

theorem set_opt_same {α : Type} (l : List α) (i : Nat) (v : α) (h : l[i]? = some v) :
    l.set_opt i (some v) = l := by
  rw [set_opt_some]
  apply List.ext_getElem?
  intro j
  by_cases e : i = j
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1, h]
  · rw [List.getElem?_set_ne e]

/-- `get_mut` of an empty or missing slot: its write-back leaves the slab. -/
theorem get_mut_empty {T : Type} (o : ring.Slab T) (key : Usize) :
    ∃ back, ring.Slab.get_mut o key = ok (slotItem o key.val, back) ∧
      (slotItem o key.val = none → ∀ y, back y = o) := by
  unfold ring.Slab.get_mut slotItem
  simp only [alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
    lift, bind_ok]
  have back : ∀ x : Option (Option T), x = none ∨ x = some none →
      o.slots.val.set_opt key.val x = o.slots.val → { o with slots := ⟨o.slots.slice.set_opt key x⟩ } = o := by
    intro x _ e
    cases o with
    | mk slots order len =>
      cases slots with
      | mk slice =>
        simp only [ring.Slab.mk.injEq, and_true]
        congr 1
        apply Slice.ext
        rw [Slice.set_opt_val_eq]; exact e
  rcases hs : o.slots.val[key.val]? with _ | _ | x
  · have e := back none (Or.inl rfl) (set_opt_none _ _)
    simp_all [Slice.getElem?_Usize_eq, alloc.vec.Vec.val]
  · have e := back (some none) (Or.inr rfl) (set_opt_same o.slots.val key.val none hs)
    simp_all [Slice.getElem?_Usize_eq, alloc.vec.Vec.val]
  · simp_all [Slice.getElem?_Usize_eq, alloc.vec.Vec.val]

/-- RFC 4254 section 5.1: the spec's mark on our pending open numbered `id`
once its CHANNEL_OPEN is sent (`SshSpec.sentEffects`). -/
def markSent (id : UInt32) (o : SshSpec.Opening) : SshSpec.Opening :=
  if o.localId = id then { o with sent := true } else o

/-- RFC 4254 section 5.1: a sent CHANNEL_OPEN marks our pending open with that
number as sent. -/
theorem sent_open_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (id : Std.U32) (window maxPacket : UInt32)
    (kind : Ssh.ChanType) :
    ∃ s', engine.Ssh.sent_effects bi wi ai s (.ChannelOpen id) = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' =
        SshSpec.sentEffects c (view m c s) (.channelOpen (u32 id) window maxPacket kind) := by
  obtain ⟨back, hget, hempty⟩ := get_mut_empty s.openings (UScalar.cast .Usize id)
  obtain ⟨back', hget', hback⟩ := get_mut_spec s.openings (UScalar.cast .Usize id)
  have same : back' = back := by
    have := Result.ok_injective (hget'.symm.trans hget)
    exact (Prod.mk.inj this).2
  subst same
  rw [cast_usize_val] at hget' hback hempty
  have spec : SshSpec.sentEffects c (view m c s) (.channelOpen (u32 id) window maxPacket kind) =
      { view m c s with openings := (view m c s).openings.map (markSent (u32 id)) } := rfl
  rw [spec]
  have found := opening_view (m := m) (c := c) wf id
  obtain ⟨ks, h⟩ := wf.openings
  cases hs : slotItem s.openings id.val with
  | none =>
    rw [hs] at found hget'
    have keep := hempty hs none
    refine ⟨s, ?_, wf, ⟨rfl, rfl⟩, ?_⟩
    · simp [engine.Ssh.sent_effects, engine.Ssh.mark_open_sent, lift, hget', keep]
    · have none' := List.find?_eq_none.mp found
      have ids : (view m c s).openings.map (markSent (u32 id)) = (view m c s).openings := by
        conv => rhs; rw [← List.map_id (view m c s).openings]
        apply List.map_congr_left
        intro o mem
        have := none' o mem
        simp only [beq_iff_eq] at this
        simp [markSent, this]
      rw [ids]
  | some op =>
    rw [hs] at found hget'
    have held : s.openings.slots.val[id.val]? = some (some op) := by
      have hs' := hs
      unfold slotItem at hs'
      cases e : s.openings.slots.val[id.val]? with
      | none => rw [e] at hs'; cases hs'
      | some y =>
        cases y with
        | none => rw [e] at hs'; cases hs'
        | some x => rw [e] at hs'; cases hs'; rfl
    obtain ⟨k, hk, hk', at_, ex⟩ := slotItem_some h hs
    obtain ⟨bslots, border, blen⟩ := hback op hs { op with sent := true }
    have h' := SlabHolds.write h k hk hk' { op with sent := true } (by rw [at_]; exact bslots)
      border blen
    have opKey : op.id.val = id.val := wf.openingKeys _ _ held
    have list' := slabList_of_holds h'
    have inside : id.val < s.openings.slots.val.length := (List.getElem?_eq_some_iff.mp held).1
    have own : ∀ j (hj : j < (slabList s.openings).length) (hj' : j < ks.length),
        (slabList s.openings)[j].id.val = ks[j] :=
      fun j hj hj' => wf.openingKeys _ _ (h.2.2.2.2.2.1 j hj hj').2
    let s' : engine.Ssh B W A N M := { s with openings := back' (some { op with sent := true }) }
    have wf' : Wf s' := by
      refine { wf with
        openings := slabWf_of_holds h'
        caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl
        openingSlots := by simp only [s']; rw [bslots, List.length_set]; exact wf.openingSlots
        openingKeys := ?_
        disjoint := ?_ }
      · intro key' x slot
        simp only [s'] at slot
        rw [bslots] at slot
        by_cases e : id.val = key'
        · subst e
          rw [List.getElem?_set_self inside] at slot
          simp only [Option.some.injEq] at slot
          rw [← slot]
          exact opKey
        · rw [List.getElem?_set_ne e] at slot
          exact wf.openingKeys _ _ slot
      · intro ch mc o mo
        simp only [s'] at mo
        rw [list'] at mo
        rcases List.mem_or_eq_of_mem_set mo with old | rfl
        · exact wf.disjoint ch mc o old
        · have : op ∈ slabList s.openings := by rw [← ex]; exact List.getElem_mem hk
          exact wf.disjoint ch mc op this
    refine ⟨s', ?_, wf', ⟨rfl, rfl⟩, ?_⟩
    · simp [engine.Ssh.sent_effects, engine.Ssh.mark_open_sent, lift, hget', s']
    · have e : view m c s' = { view m c s with
          openings := (slabList s'.openings).map (opening m) } := rfl
      have v : (view m c s).openings = (slabList s.openings).map (opening m) := rfl
      have so : s'.openings = back' (some { op with sent := true }) := rfl
      rw [e]
      suffices lists : (slabList s'.openings).map (opening m) =
          (view m c s).openings.map (markSent (u32 id)) by rw [lists]
      rw [v, so, list']
      apply List.ext_getElem (by simp)
      intro j hj _
      have hjx : j < (slabList s.openings).length := by simpa using hj
      have hjk : j < ks.length := by rw [h.2.1]; exact hjx
      simp only [List.getElem_map, List.getElem_set, markSent]
      split
      · rename_i e
        subst e
        have lid : (opening m op).localId = u32 id := by
          simp only [opening]
          congr 1
          exact UScalar.eq_of_val_eq opKey
        simp only [ex]
        split
        · rfl
        · rename_i no
          exact absurd lid no
      · rename_i ne
        have differ : ¬ (opening m (slabList s.openings)[j]).localId = u32 id := by
          intro eq
          have ids := u32_inj eq
          rw [own j hjx hjk, ← opKey, ← ex, own k hk hk'] at ids
          exact ne ((List.Nodup.getElem_inj_iff h.2.2.2.2.1).mp ids).symm
        simp only [differ, ↓reduceIte]


/-- The remote listener list is shorter than `Usize.max`, so one more can be
recorded (owner decision 1: a machine limit on the spec state). -/
def RemoteFits (a : SshSpec.State) : Prop := a.remoteForwards.length < Usize.max

/-- The engine's global request asks the peer to listen. -/
def IsTcpipForward (request : types.GlobalReq B) : Prop :=
  ∃ addr port, request = .TcpipForward addr port

/-- RFC 4254 sections 4, 7.1: a sent global request that wants a reply waits
for it in `globalOut`, and a sent tcpip-forward records the remote listener. -/
theorem sent_global_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (reply : Bool) (request : types.GlobalReq B)
    (room : reply = true → (ringList s.global_out).length < s.global_out.slots.val.length)
    (remote : IsTcpipForward request → RemoteFits (view m c s)) :
    ∃ s', engine.Ssh.sent_effects bi wi ai s (.GlobalRequest reply request) = ok s' ∧ Wf s' ∧
      Keeps s s' ∧ view m c s' =
        SshSpec.sentEffects c (view m c s) (.globalRequest reply (globalReq m request)) := by
  -- The reply wait.
  obtain ⟨s1, h1, w1, v1, f1⟩ : ∃ s1 : engine.Ssh B W A N M,
      (if reply then do
          let (_, r) ← ring.Ring.push s.global_out
            ({ want_reply := reply, request } : engine.PendingGlobal B)
          ok { s with global_out := r }
        else ok s) = ok s1 ∧ Wf s1 ∧
      view m c s1 = (if reply then { view m c s with globalOut :=
        (view m c s).globalOut ++ [⟨reply, globalReq m request⟩] } else view m c s) ∧
      s1.remote_forwards = s.remote_forwards ∧ s1.settings = s.settings ∧ s1.world = s.world := by
    cases reply with
    | false => exact ⟨s, rfl, wf, rfl, rfl, rfl, rfl⟩
    | true =>
      obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.global_out _ wf.globalOut
        ({ want_reply := true, request } : engine.PendingGlobal B) (room rfl)
      refine ⟨{ s with global_out := r' }, by simp [hpush],
        { wf with globalOut := ringWf_of_holds hheld,
                  caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl hlen }, ?_, rfl, rfl, rfl⟩
      simp [view, ringList_of_holds hheld, pendingGlobal]
  obtain ⟨f1, set1, world1⟩ := f1
  have spec : SshSpec.sentEffects c (view m c s) (.globalRequest reply (globalReq m request)) =
      (let a := if reply then { view m c s with globalOut :=
          (view m c s).globalOut ++ [⟨reply, globalReq m request⟩] } else view m c s
        match globalReq m request with
        | .tcpipForward addr port => { a with remoteForwards := a.remoteForwards ++ [⟨addr, port⟩] }
        | .cancelTcpipForward .. => a
        | _ => a) := rfl
  rw [spec, ← v1]
  cases request with
  | TcpipForward addr port =>
    have rf : (orderedList s1.remote_forwards).length < Usize.max := by
      have := remote ⟨addr, port, rfl⟩
      unfold RemoteFits at this
      simpa [view, f1] using this
    obtain ⟨o', ho', hh'⟩ := OrderedProofs.push_spec w1.remoteForwards
      ({ address := addr, port } : world.Forward B) rf
    have rfWf : OrdWf o' := by unfold OrdWf; rw [orderedList_of_holds hh']; exact hh'
    refine ⟨{ s1 with remote_forwards := o' }, ?_,
      { w1 with remoteForwards := rfWf, caps := w1.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl },
      ⟨set1, world1⟩, ?_⟩
    · simp only [engine.Ssh.sent_effects, engine.Ssh.sent_global, laws.cloneBytes, bind_ok]
      rw [h1]
      simp [ho']
    · show { view m c s1 with remoteForwards := (orderedList o').map (forward m) } = _
      rw [orderedList_of_holds hh', List.map_append]
      rfl
  | CancelTcpipForward addr port =>
    refine ⟨s1, ?_, w1, ⟨set1, world1⟩, rfl⟩
    simp only [engine.Ssh.sent_effects, engine.Ssh.sent_global, bind_ok]
    rw [h1]
    simp
  | Other label data =>
    refine ⟨s1, ?_, w1, ⟨set1, world1⟩, rfl⟩
    simp only [engine.Ssh.sent_effects, engine.Ssh.sent_global, bind_ok]
    rw [h1]
    simp

/-- The single-connection flag of an X11 request (RFC 4254 section 6.3.1). -/
def x11Of : types.ChanReq B → Option Bool
  | .X11Req single _ _ _ => some single
  | _ => none

/-- RFC 4254 section 5.4: a request sent on channel `id` that wants a reply
waits for it, after the ones sent before it. -/
def waitOut (a : SshSpec.State) (id : UInt32) (q : SshSpec.PendingRequest) : SshSpec.State :=
  { a with requestsOut := fun i => if i = id then a.requestsOut i ++ [q] else a.requestsOut i }

/-- The outgoing requests of the live channel with that peer number are fewer
than `Usize.max`, so one more can wait for its reply (owner decision 1: a
machine limit on the spec state; the spec leaves this trusted growth
unbounded). -/
def RequestsOutFits (a : SshSpec.State) (peer : UInt32) : Prop :=
  ∀ g, a.channels.find? (fun ch => livePeer peer ch) = some g →
    (a.requestsOut g.localId).length < Usize.max

/-- RFC 4254 sections 5.4, 6.3.1: a sent channel request that wants a reply
waits for it on its channel, and a sent X11 request records the grant. -/
theorem sent_request_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (peer : Std.U32) (reply : Bool)
    (request : types.ChanReq B)
    (fits : reply = true → RequestsOutFits (view m c s) (u32 peer)) :
    ∃ s', engine.Ssh.sent_effects bi wi ai s (.ChannelRequest peer reply request) = ok s' ∧
      Wf s' ∧ Keeps s s' ∧ view m c s' = SshSpec.sentEffects c (view m c s)
        (.channelRequest (u32 peer) reply (chanReq m request)) := by
  obtain ⟨r, hr, hrv⟩ := live_by_peer_spec bi wi ai m c s wf peer
  have spec : ∀ a : SshSpec.State, SshSpec.sentEffects c a
      (.channelRequest (u32 peer) reply (chanReq m request)) =
      match a.channels.find? (fun ch => livePeer (u32 peer) ch) with
      | none => a
      | some g =>
        let a1 := if reply then waitOut a g.localId ⟨reply, chanReq m request⟩ else a
        match x11Of request with
        | some single => SshSpec.putChannel a1 { g with x11 := some single, x11Used := false }
        | none => a1 := by
    intro a
    cases request <;> rfl
  rw [spec]
  cases hg : (view m c s).channels.find? (fun ch => livePeer (u32 peer) ch) with
  | none =>
    rw [hg] at hrv
    subst hrv
    refine ⟨s, ?_, wf, ⟨rfl, rfl⟩, rfl⟩
    simp only [engine.Ssh.sent_effects, engine.Ssh.sent_channel_request, hr, bind_ok,
      engine.Ssh.channel_at]
    cases request <;> simp
  | some g =>
    rw [hg] at hrv
    obtain ⟨key, ch, rfl, held, rfl⟩ := hrv
    obtain ⟨ks, hks⟩ := wf.channels
    have hs : slotItem s.channels key.val = some ch := by unfold slotItem; rw [held]
    obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels key
    rw [hs] at hget
    have mem : ch ∈ slabList s.channels := by
      obtain ⟨k, hk, hk', e, x⟩ := slotItem_some hks hs
      rw [slabList_of_holds hks]
      exact x ▸ List.getElem_mem hk
    obtain ⟨rb, rin, rout, lb, lin⟩ := wf.channelRings ch mem
    have chKey : ch.id.val = key.val := wf.channelKeys _ _ held
    have reqOut : (view m c s).requestsOut (u32 ch.id) =
        (ringList ch.requests_out).map (pendingRequest m) := by
      have := requestsOut_slot (m := m) hks wf.channelKeys ch.id
      rw [chKey, hs] at this
      exact this
    have reqIn : (view m c s).requestsIn (u32 ch.id) =
        (ringList ch.requests_in).map (pendingRequest m) := by
      have := requestsIn_slot (m := m) hks wf.channelKeys ch.id
      rw [chKey, hs] at this
      exact this
    -- The request ring after the wait.
    obtain ⟨ro, hheld, hpushed, hkept⟩ : ∃ ro, Holds ro (ringList ch.requests_out ++
          (if reply then [({ want_reply := reply, request } : engine.PendingRequest B)] else [])) ∧
        (reply = true → ring.Ring.push_growing ch.requests_out
          ({ want_reply := true, request } : engine.PendingRequest B) = ok ro) ∧
        (reply = false → ro = ch.requests_out) := by
      cases reply with
      | false =>
        refine ⟨ch.requests_out, ?_, fun e => absurd e (by decide), fun _ => rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact rout
      | true =>
        have room := fits rfl (channel m ch) hg
        rw [show (channel m ch).localId = u32 ch.id from rfl, reqOut, List.length_map] at room
        obtain ⟨r', hpush, hh⟩ := push_growing_spec ch.requests_out _ rout
          ({ want_reply := true, request } : engine.PendingRequest B) room
        exact ⟨r', by simpa using hh, fun _ => hpush, fun e => by cases e⟩
    let ch1 : engine.Channel B := { ch with requests_out := ro }
    let ch2 : engine.Channel B := match x11Of request with
      | none => ch1
      | some single => { ch1 with x11_used := false, x11 := some single }
    obtain ⟨bslots, border, blen⟩ := hback ch hs ch2
    have w : Written s.channels (back (some ch2)) key.val ch2 := ⟨bslots, border, blen⟩
    have same : ch2.id = ch.id := by simp only [ch2]; split <;> rfl
    have rings2 : RingWf ch2.buffered ∧ RingWf ch2.requests_in ∧ RingWf ch2.requests_out ∧
        ch2.buffered.slots.val.length = s.settings.buffer_limit.val ∧
        ch2.requests_in.slots.val.length = s.settings.request_limit.val := by
      have r2 : RingWf ro := ringWf_of_holds hheld
      simp only [ch2]
      split <;> exact ⟨rb, rin, r2, lb, lin⟩
    have wf2 := Wf.replaced (ch' := ch2) wf held same rings2 w
    have put := put_channel_view_requests (m := m) (c := c) (ch' := ch2) wf held same w
    refine ⟨{ s with channels := back (some ch2) }, ?_, wf2, ⟨rfl, rfl⟩, ?_⟩
    · simp only [engine.Ssh.sent_effects, engine.Ssh.sent_channel_request, hr, bind_ok,
        engine.Ssh.channel_at, hget]
      simp only [ch2, ch1]
      cases reply with
      | false => cases request <;> simp [x11Of, hkept rfl]
      | true => cases request <;> simp [x11Of, hpushed rfl]
    · rw [put]
      have inEq : (fun i => if i = u32 ch.id then
          (ringList ch2.requests_in).map (pendingRequest m) else (view m c s).requestsIn i) =
          (view m c s).requestsIn := by
        have e2 : ch2.requests_in = ch.requests_in := by simp only [ch2]; split <;> rfl
        funext i
        by_cases e : i = u32 ch.id
        · simp only [e, ↓reduceIte, reqIn, e2]
        · simp only [e, ↓reduceIte]
      have o2 : ch2.requests_out = ro := by simp only [ch2]; split <;> rfl
      rw [inEq, o2, ringList_of_holds hheld]
      let a1 := if reply then waitOut (view m c s) (channel m ch).localId
        ⟨reply, chanReq m request⟩ else view m c s
      have outEq : (fun i => if i = u32 ch.id then
          (ringList ch.requests_out ++ (if reply then
            [({ want_reply := reply, request } : engine.PendingRequest B)] else [])).map
            (pendingRequest m) else (view m c s).requestsOut i) = a1.requestsOut := by
        funext i
        cases reply with
        | false =>
          by_cases e : i = u32 ch.id
          · simp only [a1, e, ↓reduceIte, reqOut, List.append_nil, Bool.false_eq_true]
          · simp only [a1, e, ↓reduceIte, Bool.false_eq_true]
        | true =>
          by_cases e : i = u32 ch.id
          · simp only [a1, waitOut, e, ↓reduceIte, reqOut, List.map_append, channel]
            rfl
          · have e' : ¬ i = (channel m ch).localId := e
            simp only [a1, waitOut, e, e', ↓reduceIte]
      rw [outEq]
      have held' := putChannel_held (m := m) (c := c) wf held
      have chs := congrArg SshSpec.State.channels held'
      have ka : ∀ y : SshSpec.Channel, SshSpec.putChannel a1 y =
          { a1 with channels := (SshSpec.putChannel (view m c s) y).channels } := by
        intro y
        simp only [a1]
        cases reply <;> rfl
      have left : ∀ y : SshSpec.Channel, ({ SshSpec.putChannel (view m c s) y with
          requestsIn := (view m c s).requestsIn, requestsOut := a1.requestsOut } : SshSpec.State) =
          { a1 with channels := (SshSpec.putChannel (view m c s) y).channels } := by
        intro y
        simp only [a1]
        cases reply <;> rfl
      rw [left]
      cases hx : x11Of request with
      | none =>
        have c2 : channel m ch2 = channel m ch := by simp only [ch2, hx]; rfl
        rw [c2, chs]
        show _ = a1
        simp only [a1]
        cases reply <;> rfl
      | some single =>
        have c2 : channel m ch2 = { channel m ch with x11 := some single, x11Used := false } := by
          simp only [ch2, hx]; rfl
        rw [c2]
        show _ = SshSpec.putChannel a1 { channel m ch with x11 := some single, x11Used := false }
        rw [ka]

end SshRefines

#print axioms SshRefines.sent_open_spec
#print axioms SshRefines.sent_confirm_spec
#print axioms SshRefines.live_by_peer_spec
#print axioms SshRefines.sent_close_spec

#print axioms SshRefines.sent_global_spec
#print axioms SshRefines.sent_request_spec
