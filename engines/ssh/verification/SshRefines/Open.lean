import SshRefines.Retire

/-! # Answering the peer's channel open

`answerOpen_refines` (RFC 4254 sections 5.1, 5.4): the application answers
an open the peer asked for. The open leaves the open table; on acceptance
that the configuration authorizes, a channel with the open's number, the
peer's window and largest packet and our own takes its place, built from
empty storage (a retired channel's or new), and CHANNEL_OPEN_CONFIRMATION
joins the service queue; otherwise CHANNEL_OPEN_FAILURE with the given
reason does. Refused when the connection is closed, the service queue is
full, the reason may not be sent, or no open the peer asked for has that
number.

Slab lemmas: `keys_of_own` and `own_of_keys` move between "each slot holds
an item with its own number" and the same fact at each place of the order;
`own_eraseIdx` keeps it through a removal; `nodup_room` is the room a free
number leaves. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-! ## Slab numbering -/

theorem own_of_keys {T : Type} {o : ring.Slab T} {ks : List Nat} {xs : List T}
    (h : SlabHolds o ks xs) (idOf : T → Std.U32)
    (keys : ∀ key x, o.slots.val[key]? = some (some x) → (idOf x).val = key) :
    ∀ j (hj : j < xs.length) (hj' : j < ks.length), (idOf xs[j]).val = ks[j] :=
  fun j hj hj' => keys _ _ (h.2.2.2.2.2.1 j hj hj').2

theorem keys_of_own {T : Type} {o : ring.Slab T} {ks : List Nat} {xs : List T}
    (h : SlabHolds o ks xs) (idOf : T → Std.U32)
    (own : ∀ j (hj : j < xs.length) (hj' : j < ks.length), (idOf xs[j]).val = ks[j]) :
    ∀ key x, o.slots.val[key]? = some (some x) → (idOf x).val = key := by
  intro key x held
  have item : slotItem o key = some x := by unfold slotItem; rw [held]
  obtain ⟨j, hj, hj', at_, ex⟩ := slotItem_some h item
  rw [← ex, ← at_]
  exact own j hj hj'

theorem own_eraseIdx {T : Type} {ks : List Nat} {xs : List T} (idOf : T → Std.U32)
    (lens : ks.length = xs.length)
    (own : ∀ j (hj : j < xs.length) (hj' : j < ks.length), (idOf xs[j]).val = ks[j]) (k : Nat) :
    ∀ j (hj : j < (xs.eraseIdx k).length) (hj' : j < (ks.eraseIdx k).length),
      (idOf (xs.eraseIdx k)[j]).val = (ks.eraseIdx k)[j] := by
  intro j hj hj'
  have bound : j + 1 < xs.length ∨ (j < xs.length ∧ xs.length ≤ k) := by
    rw [List.length_eraseIdx] at hj; split at hj <;> omega
  by_cases hjk : j < k
  · simp only [List.getElem_eraseIdx, hjk, ↓reduceDIte]
    exact own j (by omega) (by omega)
  · simp only [List.getElem_eraseIdx, hjk, ↓reduceDIte]
    rcases bound with b | b
    · exact own (j + 1) b (by omega)
    · omega

/-- Distinct numbers below `n` with `key` free among them leave room. -/
theorem nodup_room {ks : List Nat} {n key : Nat} (nd : ks.Nodup) (bound : ∀ x ∈ ks, x < n)
    (inside : key < n) (free : key ∉ ks) : ks.length < n := by
  have sub : (key :: ks) ⊆ List.range n := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact List.mem_range.mpr inside
    · exact List.mem_range.mpr (bound x h)
  have le := ((List.Nodup.cons free nd).subperm sub).length_le
  simp only [List.length_cons, List.length_range] at le
  omega

/-- A key in a slab's order names one of its slots. -/
theorem key_inside {T : Type} {o : ring.Slab T} {ks : List Nat} {xs : List T}
    (h : SlabHolds o ks xs) : ∀ x ∈ ks, x < o.slots.val.length := by
  intro x mem
  obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem mem
  have hj : j < xs.length := by rw [← h.2.1]; exact hj'
  exact (List.getElem?_eq_some_iff.mp (h.2.2.2.2.2.1 j hj hj').2).1

/-- An open of the view's table sits in the slot of its number. -/
theorem slot_of_mem_openings {s : engine.Ssh B W A N M} (wf : Wf s) {o : engine.Opening B}
    (mem : o ∈ slabList s.openings) : slotItem s.openings o.id.val = some o := by
  obtain ⟨ks, h⟩ := wf.openings
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  have hj' : j < ks.length := by rw [h.2.1]; exact hj
  have slot := (h.2.2.2.2.2.1 j hj hj').2
  rw [wf.openingKeys _ _ slot]
  unfold slotItem
  rw [slot]

/-! ## The translated pieces -/

/-- RFC 4254 section 5.1: the reasons an open failure may carry, 1 to 4 and
the private range. -/
theorem open_reason_sendable_spec (r : Std.U32) :
    step.open_reason_sendable r =
      ok (decide (1 ≤ r.val ∧ r.val ≤ 4 ∨ 4261412864 ≤ r.val)) := by
  have e1 : (1#u32 ≤ r) ↔ 1 ≤ r.val := by constructor <;> intro h <;> scalar_tac
  have e2 : (r ≤ 4#u32) ↔ r.val ≤ 4 := by constructor <;> intro h <;> scalar_tac
  have e3 : (r ≥ 4261412864#u32) ↔ 4261412864 ≤ r.val := by
    constructor <;> intro h <;> scalar_tac
  unfold step.open_reason_sendable
  by_cases h1 : 1 ≤ r.val <;> by_cases h2 : r.val ≤ 4 <;> by_cases h3 : 4261412864 ≤ r.val <;>
    simp [e1, e2, e3, h1, h2, h3]

/-- `remote_open id`: the key `id` when slot `id` holds an open the peer
asked for. -/
theorem remote_open_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (s : engine.Ssh B W A N M) (id : Std.U32) :
    step.Ssh.remote_open bi wi ai s id = ok (match slotItem s.openings id.val with
      | some o => if o.peer.isSome then some (UScalar.cast .Usize id) else none
      | none => none) := by
  have get := SlabProofs.get_spec s.openings (UScalar.cast .Usize id)
  rw [cast_usize_val] at get
  generalize slotItem s.openings id.val = item at get
  simp only [step.Ssh.remote_open, lift, bind_ok, get]
  cases item with
  | none => rfl
  | some o => cases h : o.peer.isSome <;> simp [core.option.Option.is_some, h]

/-- `channel_storage`: empty storage of the setup sizes, the spare pool's
oldest when it has one, and the pool keeps the rest. -/
theorem channel_storage_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (s : engine.Ssh B W A N M) (spare : RingWf s.spare)
    (spares : ∀ x ∈ ringList s.spare, SpareReady s.settings x) :
    ∃ st sp, connection.Ssh.channel_storage bi wi ai s = ok (st, { s with spare := sp }) ∧
      SpareReady s.settings st ∧ RingWf sp ∧ sp.slots.val.length = s.spare.slots.val.length ∧
      ∀ x ∈ ringList sp, SpareReady s.settings x := by
  obtain ⟨sp, hpop, hheld, hlen⟩ := pop_spec s.spare (ringList s.spare) spare
  have rest : ∀ x ∈ ringList sp, SpareReady s.settings x := by
    intro x mem
    rw [ringList_of_holds hheld] at mem
    exact spares x (List.mem_of_mem_tail mem)
  cases hl : ringList s.spare with
  | nil =>
    obtain ⟨r1, h1, e1, l1⟩ := new_spec (engine.Segment B) s.settings.buffer_limit
    obtain ⟨r2, h2, e2, l2⟩ := new_spec (engine.PendingRequest B) s.settings.request_limit
    obtain ⟨r3, h3, e3, _⟩ := new_spec (engine.PendingRequest B) 0#usize
    refine ⟨{ buffered := r1, requests_in := r2, requests_out := r3 }, sp, ?_,
      ⟨ringWf_of_holds e1, ringWf_of_holds e2, ringWf_of_holds e3, ringList_of_holds e1,
        ringList_of_holds e2, ringList_of_holds e3, l1, l2⟩, ringWf_of_holds hheld, hlen, rest⟩
    rw [hl] at hpop
    simp [connection.Ssh.channel_storage, hpop, h1, h2, h3]
  | cons x xs =>
    rw [hl] at hpop
    refine ⟨x, sp, by simp [connection.Ssh.channel_storage, hpop],
      spares x (by rw [hl]; exact List.mem_cons_self), ringWf_of_holds hheld, hlen, rest⟩

/-- The channel `new_channel` builds from an open and storage `x`. -/
def freshChannel (st : engine.Settings) (o : engine.Opening B) (peer window maxPacket : Std.U32)
    (x : engine.Spare B) : engine.Channel B :=
  { id := o.id, peer, send_window := window, receive_window := st.receive_window,
    peer_max := maxPacket, own_max := st.receive_max_packet, local_session := o.peer.isNone,
    confirmed := o.peer.isNone, sent_eof := false, received_eof := false, sent_close := false,
    received_close := false, closing := false, eof_delivered := false, started := false,
    x11_used := false, exit_reported := false, local_flow := false, x11 := none,
    buffered := x.buffered, kind := o.kind, requests_in := x.requests_in,
    requests_out := x.requests_out }

theorem new_channel_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (s : engine.Ssh B W A N M) (spare : RingWf s.spare)
    (spares : ∀ x ∈ ringList s.spare, SpareReady s.settings x) (o : engine.Opening B)
    (peer window maxPacket : Std.U32) :
    ∃ st sp, connection.Ssh.new_channel bi wi ai s o peer window maxPacket =
        ok (freshChannel s.settings o peer window maxPacket st, { s with spare := sp }) ∧
      SpareReady s.settings st ∧ RingWf sp ∧ sp.slots.val.length = s.spare.slots.val.length ∧
      ∀ x ∈ ringList sp, SpareReady s.settings x := by
  obtain ⟨st, sp, h, rest⟩ := channel_storage_spec bi wi ai s spare spares
  exact ⟨st, sp, by simp [connection.Ssh.new_channel, h, freshChannel,
    core.option.Option.is_none], rest⟩

/-- The view of a fresh channel is the spec's `newChannel`. -/
theorem fresh_view (m : Model B N M A) (c : SshSpec.Config) {st : engine.Settings}
    (ag : Agrees st c) (o : engine.Opening B) (peer window maxPacket : Std.U32)
    (x : engine.Spare B) (empty : ringList x.buffered = []) :
    channel m (freshChannel st o peer window maxPacket x) =
      SshSpec.newChannel c (opening m o) (u32 peer) (u32 window) (u32 maxPacket) := by
  simp only [channel, freshChannel, SshSpec.newChannel, opening, empty, List.map_nil,
    ag.receiveWindow, ag.receiveMaxPacket, u32_toNat', Option.isNone_map]

/-! ## The step -/

/-- RFC 4254 sections 5.1, 5.4: the application's answer to the peer's open. -/
theorem answerOpen_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (id : Std.U32) (accepted : Bool) (reason : Std.U32) :
    StepRefines bi wi ai m c (.AnswerOpen id accepted reason)
      (.answerOpen (u32 id) accepted (u32 reason)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  -- Every reason the spec has no step.
  have no : (s.closed = true ∨ ¬ (ringList s.ready).length < c.readyLimit ∨
      ¬ (1 ≤ reason.val ∧ reason.val ≤ 4 ∨ 4261412864 ≤ reason.val) ∨
      ∀ o, slotItem s.openings id.val = some o → o.peer = none) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.answerOpen (u32 id) accepted (u32 reason)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.answerOpen (u32 id) accepted (u32 reason) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case answerOpen o acc rsn live room pending remote reasonValid =>
      simp only [SshSpec.Input.answerOpen.injEq] at hi
      obtain ⟨hid, rfl, rfl⟩ := hi
      simp only [view] at live
      simp only [SshSpec.readyRoom, view, List.length_map] at room
      simp only [u32_toNat'] at reasonValid
      rcases h with h | h | h | h
      · simp_all
      · exact h room
      · exact h reasonValid
      · simp only [view, List.mem_map] at pending
        obtain ⟨o0, mem, rfl⟩ := pending
        have slot := slot_of_mem_openings wf mem
        have same : o0.id.val = id.val := u32_inj (hid.symm : u32 o0.id = u32 id)
        rw [same] at slot
        have := h o0 slot
        simp [opening, this] at remote
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_open, hc]) rfl
      (no (Or.inl hc))
  have room_eq := ready_room_spec bi wi ai c s wf ag
  by_cases room : (ringList s.ready).length < c.readyLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_open, hc, room_eq, room])
      rfl (no (Or.inr (Or.inl room)))
  have rs := open_reason_sendable_spec reason
  by_cases rv : 1 ≤ reason.val ∧ reason.val ≤ 4 ∨ 4261412864 ≤ reason.val
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_open, hc, room_eq, room, rs,
      rv]) rfl (no (Or.inr (Or.inr (Or.inl rv))))
  have remote := remote_open_spec bi wi ai s id
  generalize hs : slotItem s.openings id.val = item at remote no
  cases item with
  | none =>
    simp only at remote
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_open, hc, room_eq, room, rs,
      rv, remote]) rfl (no (Or.inr (Or.inr (Or.inr fun _ e => by cases e))))
  | some o0 =>
    simp only at remote
    cases hp : o0.peer with
    | none =>
      simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at remote
      exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_open, hc, room_eq, room,
        rs, rv, remote]) rfl (no (Or.inr (Or.inr (Or.inr fun o e => by cases e; exact hp))))
    | some peer =>
      simp only [hp, Option.isSome_some, ↓reduceIte] at remote
      -- The open leaves its slot.
      obtain ⟨oks, hoks⟩ := wf.openings
      obtain ⟨k, hk, hk', at_, ex⟩ := slotItem_some hoks hs
      obtain ⟨o', hrem, _, hrest⟩ := remove_spec hoks (UScalar.cast .Usize id)
      rw [cast_usize_val, hs] at hrem
      obtain ⟨h', oslots, _⟩ := hrest k hk' (by rw [cast_usize_val]; exact at_)
      have olist : slabList o' = (slabList s.openings).eraseIdx k := slabList_of_holds h'
      have oown := own_of_keys hoks (·.id) wf.openingKeys
      have oid : o0.id.val = id.val := by rw [← ex, oown k hk hk', at_]
      have o0mem : o0 ∈ slabList s.openings := ex ▸ List.getElem_mem hk
      -- The numbers of the other opens differ from `id`.
      have odistinct : ∀ j (hj : j < (slabList s.openings).length), j ≠ k →
          (slabList s.openings)[j].id.val ≠ id.val := by
        intro j hj ne same
        have hj' : j < oks.length := by rw [hoks.2.1]; exact hj
        rw [oown j hj hj', ← at_] at same
        exact ne ((List.Nodup.getElem_inj_iff hoks.2.2.2.2.1).mp same)
      have idv0 : u32 o0.id = u32 id := UInt32.toNat_inj.mp (by rw [u32_toNat', u32_toNat', oid])
      have opensAfter : (slabList o').map (opening m) =
          ((slabList s.openings).map (opening m)).filter (fun x => x.localId != u32 id) := by
        rw [olist, List.filter_map]
        congr 1
        symm
        apply filter_eq_eraseIdx _ _ k hk
        · simp [Function.comp, opening, ex, idv0]
        · intro j hj ne
          simp only [Function.comp, opening, bne_iff_ne, ne_eq]
          exact fun e => odistinct j hj ne (u32_inj e)
      have openingsWf : SlabWf o' := slabWf_of_holds h'
      have openingKeys' : ∀ key (o : engine.Opening B), o'.slots.val[key]? = some (some o) →
          o.id.val = key :=
        keys_of_own h' (·.id) (own_eraseIdx (·.id) hoks.2.1 oown k)
      have fits : (ringList s.ready).length < s.ready.slots.val.length := by
        have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
      obtain ⟨e, he, hev⟩ := laws.empty
      have authorize := laws.authorizeOpen s.auth.user o0.kind
      have known : (opening m o0) ∈ (view m c s).openings := by
        simp only [view]; exact List.mem_map_of_mem o0mem
      have localId : (opening m o0).localId = u32 id :=
        UInt32.toNat_inj.mp (by simp only [opening, u32_toNat', oid])
      have stepped := SshSpec.EngineStep.answerOpen (view m c s) (opening m o0) accepted (u32 reason)
        (by simpa [view] using hc) (by simpa [SshSpec.readyRoom, view] using room) known
        (by simp [opening, hp]) (by simpa [u32_toNat'] using rv)
      rw [localId] at stepped
      have target := SshSpec.Transition.step _ _ _ valid stepped
      simp only [SshSpec.observe] at target
      cases hok : (accepted && c.authorizeOpen (m.bytes s.auth.user) (chanType m o0.kind))
      case false =>
        -- CHANNEL_OPEN_FAILURE with the application's reason.
        obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.ready (ringList s.ready) wf.ready
          (types.Msg.ChannelOpenFailure peer reason e e) fits
        have wf' : Wf { s with ready := r', openings := o' } :=
          { wf with
            ready := ringWf_of_holds hheld
            openings := openingsWf
            openingSlots := by rw [oslots]; exact wf.openingSlots
            openingKeys := openingKeys'
            caps := wf.caps.keep rfl rfl rfl rfl hlen rfl rfl rfl
            disjoint := fun x mem o mo => wf.disjoint x mem o (by
              rw [olist] at mo; exact List.mem_of_mem_eraseIdx mo) }
        refine taken (s' := { s with ready := r', openings := o' }) (obs := .None) r ?_ wf' rfl rfl ?_
        · cases hacc : accepted
          · simp [step.Ssh.step, step.Ssh.on_answer_open, hc, room_eq, room, rs, rv, remote, hrem, hp,
              he, hpush]
          · rw [hacc, Bool.true_and] at hok
            simp [step.Ssh.step, step.Ssh.on_answer_open, hc, room_eq, room, rs, rv, remote, hrem, hp,
              authorize, hok, he, hpush]
        · have after : view m c { s with ready := r', openings := o' } =
              SshSpec.answerOpen c (view m c s) (opening m o0) accepted (u32 reason) := by
            have e1 : view m c { s with ready := r', openings := o' } =
                { view m c s with
                  openings := (slabList o').map (opening m)
                  ready := (ringList r').map (msg m) } := rfl
            rw [e1, opensAfter, ringList_of_holds hheld]
            simp only [SshSpec.answerOpen, opening, hp, Option.map_some]
            have hok' : (accepted && c.authorizeOpen (view m c s).auth.user (chanType m o0.kind)) =
                false := by simpa [view, authentication] using hok
            simp only [hok', Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons,
              List.map_nil, msg, hev]
            rw [idv0]
            rfl
          rw [after]
          simpa [observation] using target
      case true =>
        obtain ⟨hacc, hauth⟩ := Bool.and_eq_true_iff.mp hok
        -- The new channel takes the number the open left.
        obtain ⟨st, sp, hnew, ready, spWf, spLen, spRest⟩ := new_channel_spec bi wi ai
          { s with closed := false, openings := o' } wf.spare wf.spares o0 peer o0.window o0.max_packet
        let ch := freshChannel s.settings o0 peer o0.window o0.max_packet st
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
          have := key_inside hoks id.val (by rw [← at_]; exact List.getElem_mem hk')
          exact this
        have roomC : (slabList s.channels).length < s.channels.order.val.length := by
          rw [hcks.2.2.2.1, ← hcks.2.1]
          exact nodup_room hcks.2.2.2.2.1 (key_inside hcks) inside free
        obtain ⟨chs', hins, hheldC, cslots, _⟩ := insert_spec hcks (UScalar.cast .Usize id) ch
          (by rw [cast_usize_val] at *; exact roomC) (by rw [cast_usize_val]; exact inside)
          (by rw [cast_usize_val]; exact free)
        rw [cast_usize_val] at hheldC
        have clist : slabList chs' = slabList s.channels ++ [ch] := slabList_of_holds hheldC
        obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.ready (ringList s.ready) wf.ready
          (types.Msg.ChannelOpenConfirmation peer id s.settings.receive_window
            s.settings.receive_max_packet e) fits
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
        have wf' : Wf { s with ready := r', openings := o', spare := sp, channels := chs' } :=
          { wf with
            ready := ringWf_of_holds hheld
            openings := openingsWf
            openingSlots := by rw [oslots]; exact wf.openingSlots
            openingKeys := openingKeys'
            channels := slabWf_of_holds hheldC
            channelSlots := by rw [cslots]; exact wf.channelSlots
            channelKeys := keys_of_own hheldC (·.id) chOwn
            channelRings := fun x mem => by
              simp only [clist, List.mem_append, List.mem_singleton] at mem
              rcases mem with old | rfl
              · exact wf.channelRings x old
              · obtain ⟨b, qi, qo, _, _, _, lb, lqi⟩ := ready
                exact ⟨b, qi, qo, lb, lqi⟩
            caps := wf.caps.keep rfl rfl rfl rfl hlen rfl rfl rfl
            spare := spWf
            spareSlots := by rw [spLen]; exact wf.spareSlots
            spares := spRest
            disjoint := fun x mem o mo => by
              simp only [clist, List.mem_append, List.mem_singleton] at mem
              rw [olist] at mo
              rcases mem with old | rfl
              · exact wf.disjoint x old o (List.mem_of_mem_eraseIdx mo)
              · obtain ⟨j, hj, ne, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp mo
                intro same
                exact odistinct j hj ne (by rw [← same]; exact chId) }
        refine taken (s' := { s with ready := r', openings := o', spare := sp, channels := chs' })
          (obs := .None) r ?_ wf' rfl rfl ?_
        · simp [step.Ssh.step, step.Ssh.on_answer_open, hc, room_eq, room, rs, rv, remote, hrem, hp,
            hacc, authorize, hauth, hnew, ch, hins, he, hpush]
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
              SshSpec.newChannel c (opening m o0) (u32 peer) (u32 o0.window) (u32 o0.max_packet) :=
            fresh_view m c ag o0 peer o0.window o0.max_packet st eb
          have after : view m c { s with ready := r', openings := o', spare := sp, channels := chs' } =
              SshSpec.answerOpen c (view m c s) (opening m o0) accepted (u32 reason) := by
            have e1 : view m c { s with ready := r', openings := o', spare := sp, channels := chs' } =
                { view m c s with
                  openings := (slabList o').map (opening m)
                  ready := (ringList r').map (msg m)
                  channels := (slabList chs').map (channel m)
                  requestsIn := requestsIn m (slabList chs')
                  requestsOut := requestsOut m (slabList chs') } := rfl
            rw [e1, opensAfter, ringList_of_holds hheld, clist, rinEq, routEq, List.map_append,
              List.map_cons, List.map_nil, fresh]
            simp only [opening] at fresh
            simp only [SshSpec.answerOpen, opening, hp, Option.map_some]
            have hok' : (accepted && c.authorizeOpen (view m c s).auth.user (chanType m o0.kind)) =
                true := by simpa [view, authentication] using hok
            simp only [hok', ↓reduceIte, List.map_append, List.map_cons, List.map_nil, msg, hev,
              ← ag.receiveWindow, ← ag.receiveMaxPacket]
            rw [idv0]
            rfl
          rw [after]
          simpa [observation] using target

end SshRefines

#print axioms SshRefines.answerOpen_refines
