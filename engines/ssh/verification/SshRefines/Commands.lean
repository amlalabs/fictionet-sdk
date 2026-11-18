import SshRefines.Channels
import SshRefines.Sending
import SshCreditEquivalence

/-! # Channel commands

Each application command on a channel (RFC 4254 sections 5-6) refines its
spec input from every related state: the engine refuses exactly when the
spec has no step, and otherwise takes the spec's step.

`Wf.written`: writing a channel back over its own slot, with the same
number and the same rings, keeps `Wf`. `sending_channel_spec`: the lookup
of a channel that may still send.

`endOutput_refines` (RFC 4254 section 5.3): CHANNEL_EOF joins the service
queue and the channel records it, while the connection is live, the queue
has room and the channel is not closing, not closed by the peer and has not
sent EOF. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- Writing back a channel with the same number and rings keeps `Wf`. -/
theorem Wf.written {s : engine.Ssh B W A N M} (wf : Wf s) {key : Nat}
    {ch ch' : engine.Channel B} (held : s.channels.slots.val[key]? = some (some ch))
    (same : ch'.id = ch.id) (buffered : ch'.buffered = ch.buffered)
    (rin : ch'.requests_in = ch.requests_in) (rout : ch'.requests_out = ch.requests_out)
    {o' : ring.Slab (engine.Channel B)} (w : Written s.channels o' key ch') :
    Wf { s with channels := o' } := by
  obtain ⟨ks, h⟩ := wf.channels
  obtain ⟨k, hk, hk', at_, ex, h'⟩ := written_holds h held w
  have list : slabList o' = (slabList s.channels).set k ch' := slabList_of_holds h'
  refine { wf with
    channels := slabWf_of_holds h'
    channelSlots := by rw [w.slots, List.length_set]; exact wf.channelSlots
    channelKeys := written_keys wf.channelKeys held same w
    disjoint := by rw [list]; exact disjoint_set wf.disjoint hk (by rw [ex]; exact same)
    caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl
    channelRings := fun x mem => ?_ }
  rw [list] at mem
  rcases List.mem_or_eq_of_mem_set mem with old | new
  · exact wf.channelRings x old
  · subst new
    rw [buffered, rin, rout]
    exact wf.channelRings ch (ex ▸ List.getElem_mem hk)

/-- `sending_channel id`: the key `id` when slot `id` holds a channel that is
not closing, not closed by the peer and has not sent EOF. -/
theorem sending_channel_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (s : engine.Ssh B W A N M) (id : Std.U32) :
    step.Ssh.sending_channel bi wi ai s id = ok (match slotItem s.channels id.val with
      | some ch => if ch.closing || ch.received_close || ch.sent_eof then none
          else some (UScalar.cast .Usize id)
      | none => none) := by
  have get := SlabProofs.get_spec s.channels (UScalar.cast .Usize id)
  rw [cast_usize_val] at get
  generalize slotItem s.channels id.val = item at get
  simp only [step.Ssh.sending_channel, engine.Ssh.find_channel, lift, bind_ok, get]
  cases item with
  | none => simp
  | some ch =>
    simp only [bind_ok, get]
    cases ch.closing <;> cases ch.received_close <;> cases ch.sent_eof <;> simp

/-- RFC 4254 section 5.3: `endOutput` sends CHANNEL_EOF and records it. -/
theorem endOutput_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a) (id : Std.U32) :
    StepRefines bi wi ai m c (.EndOutput id) (.endOutput (u32 id)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have chv := channel_view (m := m) (c := c) wf id
  have no : (s.closed = true ∨ ¬ (ringList s.ready).length < c.readyLimit ∨
      ∀ ch, slotItem s.channels id.val = some ch →
        (ch.closing || ch.received_close || ch.sent_eof) = true) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.endOutput (u32 id)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.endOutput (u32 id) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case endOutput ch live room known notClosing =>
      simp only [SshSpec.Input.endOutput.injEq] at hi
      rw [← hi, chv] at known
      obtain ⟨ch0, held, rfl⟩ := Option.map_eq_some_iff.mp known
      simp only [view] at live
      simp only [SshSpec.readyRoom, view, List.length_map] at room
      obtain ⟨n1, n2, n3⟩ := notClosing
      simp only [channel] at n1 n2 n3
      rcases h with h | h | h
      · simp_all
      · exact h room
      · simp_all
  have room_eq := ready_room_spec bi wi ai c s wf ag
  have send := sending_channel_spec bi wi ai s id
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_end_output, hc]) rfl
      (no (Or.inl hc))
  by_cases room : (ringList s.ready).length < c.readyLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_end_output, hc, room_eq, room]) rfl
      (no (Or.inr (Or.inl room)))
  generalize hs : slotItem s.channels id.val = item at send no chv
  cases item with
  | none =>
    simp only at send
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_end_output, hc, room_eq, room, send])
      rfl (no (Or.inr (Or.inr fun _ e => by cases e)))
  | some ch =>
    simp only at send
    cases flags : (ch.closing || ch.received_close || ch.sent_eof)
    case true =>
      rw [flags] at send
      exact refused valid r
        (by simp [step.Ssh.step, step.Ssh.on_end_output, hc, room_eq, room, send]) rfl
        (no (Or.inr (Or.inr fun ch' e => by cases e; exact flags)))
    rw [flags] at send
    simp only [Bool.false_eq_true, ↓reduceIte] at send
    obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels (UScalar.cast .Usize id)
    rw [cast_usize_val, hs] at hget
    obtain ⟨bslots, border, blen⟩ := hback ch (by rw [cast_usize_val]; exact hs)
      { ch with sent_eof := true }
    rw [cast_usize_val] at bslots
    have held : s.channels.slots.val[id.val]? = some (some ch) := by
      unfold slotItem at hs; split at hs <;> simp_all
    have w : Written s.channels (back (some { ch with sent_eof := true })) id.val
        { ch with sent_eof := true } := ⟨bslots, border, blen⟩
    have fits : (ringList s.ready).length < s.ready.slots.val.length := by
      have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
    obtain ⟨r', hpush, hheld, hlen⟩ :=
      push_spec s.ready (ringList s.ready) wf.ready (types.Msg.ChannelEof ch.peer) fits
    have wfw := Wf.written (ch' := { ch with sent_eof := true }) wf held rfl rfl rfl rfl w
    refine taken (s' := { s with ready := r', channels := back (some { ch with sent_eof := true }) })
      (obs := .None) r
      (by simp [step.Ssh.step, step.Ssh.on_end_output, hc, room_eq, room, send, hget, hpush])
      { wfw with ready := ringWf_of_holds hheld,
                 caps := wf.caps.keep rfl rfl rfl rfl hlen rfl rfl rfl } rfl rfl ?_
    have put := put_channel_view (m := m) (c := c) (ch' := { ch with sent_eof := true }) wf held rfl
      rfl rfl w
    have after : view m c { s with ready := r', channels := back (some { ch with sent_eof := true }) } =
        { SshSpec.putChannel (view m c s) { channel m ch with sentEof := true } with
          ready := (view m c s).ready ++ [.channelEof (u32 ch.peer)] } := by
      have e : view m c { s with ready := r', channels := back (some { ch with sent_eof := true }) } =
          { view m c { s with channels := back (some { ch with sent_eof := true }) } with
            ready := (ringList r').map (msg m) } := rfl
      rw [e, put, ringList_of_holds hheld]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rfl
    have chId : (channel m ch).localId = u32 id := by
      have key := wf.channelKeys _ _ held
      apply UInt32.toNat_inj.mp
      simp only [channel, u32_toNat', key]
    have known : SshSpec.channel (view m c s) (channel m ch).localId = some (channel m ch) := by
      rw [chId, chv]; rfl
    simp only [Bool.or_eq_false_iff] at flags
    obtain ⟨⟨f1, f2⟩, f3⟩ := flags
    have st := SshSpec.Transition.step _ (.endOutput (channel m ch).localId) _ valid
      (SshSpec.EngineStep.endOutput (view m c s) (channel m ch) (by simpa [view] using hc)
        (by simpa [SshSpec.readyRoom, view] using room) known ⟨f1, f2, f3⟩)
    rw [after]
    simp only [SshSpec.observe] at st
    exact chId ▸ st

/-- A slab equal field by field is the same slab. -/
theorem slab_eq {T : Type} {o o' : ring.Slab T} (slots : o'.slots.val = o.slots.val)
    (order : o'.order = o.order) (len : o'.len = o.len) : o' = o := by
  cases o; cases o'
  simp only at slots order len
  rw [alloc.vec.Vec.ext _ _ slots, order, len]

/-- Writing a channel back unchanged leaves the slab as it was. -/
theorem written_same {o o' : ring.Slab (engine.Channel B)} {key : Nat} {ch : engine.Channel B}
    (held : o.slots.val[key]? = some (some ch)) (w : Written o o' key ch) : o' = o := by
  have inside : key < o.slots.val.length := (List.getElem?_eq_some_iff.mp held).1
  refine slab_eq ?_ w.order w.len
  rw [w.slots]
  apply List.ext_getElem?
  intro j
  by_cases e : key = j
  · subst e; rw [List.getElem?_set_self inside, held]
  · rw [List.getElem?_set_ne e]

/-- `open_channel id`: the key `id` when slot `id` holds a channel that is
not closing. -/
theorem open_channel_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (s : engine.Ssh B W A N M) (id : Std.U32) :
    step.Ssh.open_channel bi wi ai s id = ok (match slotItem s.channels id.val with
      | some ch => if ch.closing then none else some (UScalar.cast .Usize id)
      | none => none) := by
  have get := SlabProofs.get_spec s.channels (UScalar.cast .Usize id)
  rw [cast_usize_val] at get
  generalize slotItem s.channels id.val = item at get
  simp only [step.Ssh.open_channel, engine.Ssh.find_channel, lift, bind_ok, get]
  cases item with
  | none => simp
  | some ch =>
    simp only [bind_ok, get]
    cases ch.closing <;> simp

/-- RFC 4254 section 5.2: `grantWindow` sends WINDOW_ADJUST and widens the
receive window, refused past 2^32 - 1. -/
theorem grantWindow_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a) (id bytes : Std.U32) :
    StepRefines bi wi ai m c (.GrantWindow id bytes) (.grantWindow (u32 id) (u32 bytes)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have chv := channel_view (m := m) (c := c) wf id
  have no : (s.closed = true ∨ ¬ (ringList s.ready).length < c.readyLimit ∨
      ∀ ch, slotItem s.channels id.val = some ch →
        (ch.closing || ch.received_close ||
          decide (SshSpec.windowLimit < ch.receive_window.val + bytes.val)) = true) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.grantWindow (u32 id) (u32 bytes)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.grantWindow (u32 id) (u32 bytes) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case grantWindow ch more live room known notClosing bounded =>
      simp only [SshSpec.Input.grantWindow.injEq] at hi
      obtain ⟨hid, hmore⟩ := hi
      rw [← hid, chv] at known
      obtain ⟨ch0, held, rfl⟩ := Option.map_eq_some_iff.mp known
      simp only [view] at live
      simp only [SshSpec.readyRoom, view, List.length_map] at room
      obtain ⟨n1, n2⟩ := notClosing
      rw [SshSpec.CreditEquivalence.grantBounded_iff, ← hmore] at bounded
      simp only [channel, u32_toNat'] at n1 n2 bounded
      rcases h with h | h | h
      · simp_all
      · exact h room
      · have := h ch0 held
        simp only [n1, n2, Bool.false_or, decide_eq_true_eq] at this
        omega
  have room_eq := ready_room_spec bi wi ai c s wf ag
  have opn := open_channel_spec bi wi ai s id
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_grant_window, hc]) rfl
      (no (Or.inl hc))
  have eta : ({ s with closed := false } : engine.Ssh B W A N M) = s := by
    cases s; simp_all
  by_cases room : (ringList s.ready).length < c.readyLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_grant_window, hc, room_eq, room])
      rfl (no (Or.inr (Or.inl room)))
  generalize hs : slotItem s.channels id.val = item at opn no chv
  cases item with
  | none =>
    simp only at opn
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_grant_window, hc, room_eq, room, opn])
      rfl (no (Or.inr (Or.inr fun _ e => by cases e)))
  | some ch =>
    simp only at opn
    have held : s.channels.slots.val[id.val]? = some (some ch) := by
      unfold slotItem at hs; split at hs <;> simp_all
    obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels (UScalar.cast .Usize id)
    rw [cast_usize_val, hs] at hget
    have backAt := fun y => hback ch (by rw [cast_usize_val]; exact hs) y
    have same : back (some ch) = s.channels := by
      obtain ⟨bslots, border, blen⟩ := backAt ch
      rw [cast_usize_val] at bslots
      exact written_same held ⟨bslots, border, blen⟩
    cases hclosing : ch.closing
    case true =>
      simp only [hclosing, ↓reduceIte] at opn
      exact refused valid r
        (by simp [step.Ssh.step, step.Ssh.on_grant_window, hc, room_eq, room, opn]) rfl
        (no (Or.inr (Or.inr fun ch' e => by cases e; simp [hclosing])))
    simp only [hclosing, Bool.false_eq_true, ↓reduceIte] at opn
    cases hrc : ch.received_close
    case true =>
      exact refused valid r
        (by simp [step.Ssh.step, step.Ssh.on_grant_window, hc, room_eq, room, opn, hget, hrc, same, eta])
        rfl (no (Or.inr (Or.inr fun ch' e => by cases e; simp [hrc])))
    obtain ⟨w64, hw64, hw64v⟩ := ok_of_spec (U64.add_spec
      (x := UScalar.cast .U64 ch.receive_window) (y := UScalar.cast .U64 bytes) (by scalar_tac))
    have wv : w64.val = ch.receive_window.val + bytes.val := by
      rw [hw64v]; simp
    by_cases over : SshSpec.windowLimit < ch.receive_window.val + bytes.val
    · have big : connection.WINDOW_LIMIT.val < w64.val := by
        have : connection.WINDOW_LIMIT.val = SshSpec.windowLimit := by
          simp [connection.WINDOW_LIMIT, SshSpec.windowLimit]
        omega
      exact refused valid r
        (by simp [step.Ssh.step, step.Ssh.on_grant_window, hc, room_eq, room, opn, hget, hrc,
          hw64, big, same, lift, eta])
        rfl (no (Or.inr (Or.inr fun ch' e => by cases e; simp [over])))
    have small : ¬ connection.WINDOW_LIMIT.val < w64.val := by
      have : connection.WINDOW_LIMIT.val = SshSpec.windowLimit := by
        simp [connection.WINDOW_LIMIT, SshSpec.windowLimit]
      omega
    let ch' : engine.Channel B := { ch with receive_window := UScalar.cast .U32 w64 }
    have newWindow : (UScalar.cast .U32 w64).val = ch.receive_window.val + bytes.val := by
      have : w64.val < 2 ^ 32 := by unfold SshSpec.windowLimit at over; omega
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simpa using this), wv]
    obtain ⟨bslots, border, blen⟩ := backAt ch'
    rw [cast_usize_val] at bslots
    have w : Written s.channels (back (some ch')) id.val ch' := ⟨bslots, border, blen⟩
    have fits : (ringList s.ready).length < s.ready.slots.val.length := by
      have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
    obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.ready (ringList s.ready) wf.ready
      (types.Msg.ChannelWindowAdjust ch.peer bytes) fits
    have wfw := Wf.written (ch' := ch') wf held rfl rfl rfl rfl w
    refine taken (s' := { s with ready := r', channels := back (some ch') }) (obs := .None) r
      (by simp [step.Ssh.step, step.Ssh.on_grant_window, hc, room_eq, room, opn, hget, hrc, hw64,
        small, hpush, lift, ch'])
      { wfw with ready := ringWf_of_holds hheld,
                 caps := wf.caps.keep rfl rfl rfl rfl hlen rfl rfl rfl } rfl rfl ?_
    have put := put_channel_view (m := m) (c := c) (ch' := ch') wf held rfl rfl rfl w
    have after : view m c { s with ready := r', channels := back (some ch') } =
        { SshSpec.putChannel (view m c s)
            { channel m ch with receiveWindow := (channel m ch).receiveWindow + (u32 bytes).toNat } with
          ready := (view m c s).ready ++ [.channelWindowAdjust (u32 ch.peer) (u32 bytes)] } := by
      have e : view m c { s with ready := r', channels := back (some ch') } =
          { view m c { s with channels := back (some ch') } with
            ready := (ringList r').map (msg m) } := rfl
      rw [e, put, ringList_of_holds hheld]
      simp only [List.map_append, List.map_cons, List.map_nil]
      have cw : channel m ch' =
          { channel m ch with receiveWindow := (channel m ch).receiveWindow + (u32 bytes).toNat } := by
        simp only [channel, ch', newWindow, u32_toNat']
      rw [cw]
      rfl
    have chId : (channel m ch).localId = u32 id := by
      have key := wf.channelKeys _ _ held
      apply UInt32.toNat_inj.mp
      simp only [channel, u32_toNat', key]
    have known : SshSpec.channel (view m c s) (channel m ch).localId = some (channel m ch) := by
      rw [chId, chv]; rfl
    have bounded : ((ByteStream.Credit.ofWindow (channel m ch).receiveWindow).grant
        (u32 bytes).toNat SshSpec.windowLimit).isSome := by
      rw [SshSpec.CreditEquivalence.grantBounded_iff]
      simp only [channel, u32_toNat']
      omega
    have st := SshSpec.Transition.step _ (.grantWindow (channel m ch).localId (u32 bytes)) _ valid
      (SshSpec.EngineStep.grantWindow (view m c s) (channel m ch) (u32 bytes)
        (by simpa [view] using hc) (by simpa [SshSpec.readyRoom, view] using room) known
        ⟨hclosing, hrc⟩ bounded)
    rw [after]
    simp only [SshSpec.observe] at st
    exact chId ▸ st

end SshRefines

#print axioms SshRefines.grantWindow_refines
#print axioms SshRefines.endOutput_refines
#print axioms SshRefines.put_channel_view
#print axioms SshRefines.find_channel_spec
#print axioms SshRefines.SlabProofs.remove_spec
