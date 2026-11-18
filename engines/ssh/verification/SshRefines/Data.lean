import SshRefines.Commands

/-! # Channel data

`sendData_refines` (RFC 4254 sections 5.2, 6.6): CHANNEL_DATA or
CHANNEL_EXTENDED_DATA joins the service queue and the channel's send window
is debited by its length, while the connection is live, the queue has room,
the channel is confirmed, may still send, the bytes fit its send window and
the peer's largest packet, and the message may be sent and fits under the
current sending keys. Otherwise the command is refused. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- `data_peer pos length`: the peer number of the channel at `pos` when it
is confirmed and `length` fits its send window and the peer's largest
packet. -/
theorem data_peer_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (s : engine.Ssh B W A N M) (pos length : Std.Usize) :
    step.Ssh.data_peer bi wi ai s pos length = ok (match slotItem s.channels pos.val with
      | some ch => if ch.confirmed = true ∧ length.val ≤ ch.send_window.val ∧
          length.val ≤ ch.peer_max.val then some ch.peer else none
      | none => none) := by
  have get := SlabProofs.get_spec s.channels pos
  generalize slotItem s.channels pos.val = item at get
  simp only [step.Ssh.data_peer, get, bind_ok]
  cases item with
  | none => rfl
  | some ch =>
    simp only [lift, bind_ok]
    have e1 : (UScalar.cast .Usize ch.send_window).val = ch.send_window.val := by simp
    have e2 : (UScalar.cast .Usize ch.peer_max).val = ch.peer_max.val := by simp
    have l1 : (length ≤ UScalar.cast .Usize ch.send_window) ↔ length.val ≤ ch.send_window.val := by
      rw [UScalar.le_equiv, e1]
    have l2 : (length ≤ UScalar.cast .Usize ch.peer_max) ↔ length.val ≤ ch.peer_max.val := by
      rw [UScalar.le_equiv, e2]
    by_cases h : ch.confirmed = true ∧ length.val ≤ ch.send_window.val ∧ length.val ≤ ch.peer_max.val
    · obtain ⟨h1, h2, h3⟩ := h
      simp [h1, l1.mpr h2, l2.mpr h3, h2, h3]
    · simp only [eq_false h, ↓reduceIte]
      cases hc : ch.confirmed
      · simp
      · by_cases h2 : length.val ≤ ch.send_window.val
        · have h3 : ¬ length.val ≤ ch.peer_max.val := fun h3 => h ⟨hc, h2, h3⟩
          simp [l1.mpr h2, mt l2.mp h3]
        · simp [mt l1.mp h2]

/-- The data message of `code`: CHANNEL_DATA without one, CHANNEL_EXTENDED_DATA
with it (RFC 4254 sections 5.2, 5.3). -/
def dataMsg (peer : Std.U32) (code : Option Std.U32) (bytes : B) : types.Msg B N :=
  match code with
  | none => .ChannelData peer bytes
  | some k => .ChannelExtendedData peer k bytes

/-- The spec's data message, as `EngineStep.sendData` builds it. -/
def specData (peer : UInt32) (kind : Option UInt32) (bytes : Ssh.Bytes) : Ssh.Msg :=
  match kind with
  | none => .channelData peer bytes
  | some k => .channelExtendedData peer k bytes

theorem msg_dataMsg (m : Model B N M A) (peer : Std.U32) (code : Option Std.U32) (bytes : B) :
    msg m (dataMsg (N := N) peer code bytes) = specData (u32 peer) (code.map u32) (m.bytes bytes) := by
  cases code <;> rfl

/-- RFC 4254 sections 5.2, 6.6: `sendData` queues the bytes for the peer and
debits the channel's send window by their length. -/
theorem sendData_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (id : Std.U32) (code : Option Std.U32) (bytes : B) :
    StepRefines bi wi ai m c (.SendData id code bytes)
      (.sendData (u32 id) (code.map u32) (m.bytes bytes)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have chv := channel_view (m := m) (c := c) wf id
  -- Every reason the spec has no step.
  have no : (s.closed = true ∨ ¬ (ringList s.ready).length < c.readyLimit ∨
      ∀ ch, slotItem s.channels id.val = some ch →
        (ch.closing || ch.received_close || ch.sent_eof) = true ∨
        ¬ (ch.confirmed = true ∧ (m.bytes bytes).length ≤ ch.send_window.val ∧
          (m.bytes bytes).length ≤ ch.peer_max.val) ∨
        (c.codec.messageSendValid (specData (u32 ch.peer) (code.map u32) (m.bytes bytes)) &&
          c.codec.sendFits (view m c s).sendMaterial
            (specData (u32 ch.peer) (code.map u32) (m.bytes bytes))) = false) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.sendData (u32 id) (code.map u32) (m.bytes bytes)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.sendData (u32 id) (code.map u32) (m.bytes bytes) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case sendData ch kind data live room known confirmed notClosing window packet sendValid fits =>
      simp only [SshSpec.Input.sendData.injEq] at hi
      obtain ⟨hid, hkind, hdata⟩ := hi
      subst hkind hdata
      rw [← hid, chv] at known
      obtain ⟨ch0, held, rfl⟩ := Option.map_eq_some_iff.mp known
      simp only [view] at live
      simp only [SshSpec.readyRoom, view, List.length_map] at room
      obtain ⟨n1, n2, n3⟩ := notClosing
      simp only [channel, u32_toNat'] at n1 n2 n3 confirmed window packet sendValid fits
      rcases h with h | h | h
      · simp_all
      · exact h room
      · rcases h ch0 held with h | h | h
        · simp_all
        · exact h ⟨confirmed, window, packet⟩
        · have e1 : c.codec.messageSendValid (specData (u32 ch0.peer) (code.map u32) (m.bytes bytes)) = true := by
            cases code <;> exact sendValid
          have e2 : c.codec.sendFits (view m c s).sendMaterial
              (specData (u32 ch0.peer) (code.map u32) (m.bytes bytes)) = true := by
            cases code <;> exact fits
          simp [e1, e2] at h
  have room_eq := ready_room_spec bi wi ai c s wf ag
  have send := sending_channel_spec bi wi ai s id
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_send_data, hc]) rfl
      (no (Or.inl hc))
  by_cases room : (ringList s.ready).length < c.readyLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_send_data, hc, room_eq, room]) rfl
      (no (Or.inr (Or.inl room)))
  generalize hs : slotItem s.channels id.val = item at send no chv
  cases item with
  | none =>
    simp only at send
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_send_data, hc, room_eq, room, send])
      rfl (no (Or.inr (Or.inr fun _ e => by cases e)))
  | some ch =>
    simp only at send
    cases flags : (ch.closing || ch.received_close || ch.sent_eof)
    case true =>
      rw [flags] at send
      exact refused valid r
        (by simp [step.Ssh.step, step.Ssh.on_send_data, hc, room_eq, room, send]) rfl
        (no (Or.inr (Or.inr fun ch' e => by cases e; exact Or.inl flags)))
    rw [flags] at send
    simp only [Bool.false_eq_true, ↓reduceIte] at send
    obtain ⟨sl, hsl, hslv⟩ := laws.asRef bytes
    have hlen : (Slice.len sl).val = (m.bytes bytes).length := by
      rw [Slice.len_val, ← hslv, List.length_map]
    have peer := data_peer_spec bi wi ai s (UScalar.cast .Usize id) (Slice.len sl)
    rw [cast_usize_val, hs, hlen] at peer
    simp only at peer
    by_cases ok : ch.confirmed = true ∧ (m.bytes bytes).length ≤ ch.send_window.val ∧
        (m.bytes bytes).length ≤ ch.peer_max.val
    case neg =>
      simp only [eq_false ok, ↓reduceIte] at peer
      exact refused valid r
        (by simp [step.Ssh.step, step.Ssh.on_send_data, hc, room_eq, room, send, hsl, peer]) rfl
        (no (Or.inr (Or.inr fun ch' e => by cases e; exact Or.inr (Or.inl ok))))
    simp only [eq_true ok, ↓reduceIte] at peer
    have sd := sendable_spec bi wi ai m c s laws (dataMsg ch.peer code bytes)
    rw [msg_dataMsg] at sd
    cases hsd : (c.codec.messageSendValid (specData (u32 ch.peer) (code.map u32) (m.bytes bytes)) &&
        c.codec.sendFits (view m c s).sendMaterial
          (specData (u32 ch.peer) (code.map u32) (m.bytes bytes)))
    · rw [hsd] at sd
      exact refused valid r
        (by cases code <;> simp only [dataMsg] at sd <;>
          simp [step.Ssh.step, step.Ssh.on_send_data, hc, room_eq, room, send, hsl, peer, sd]) rfl
        (no (Or.inr (Or.inr fun ch' e => by cases e; exact Or.inr (Or.inr hsd))))
    rw [hsd] at sd
    obtain ⟨okConfirmed, okWindow, okPacket⟩ := ok
    have held : s.channels.slots.val[id.val]? = some (some ch) := by
      unfold slotItem at hs; split at hs <;> simp_all
    obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels (UScalar.cast .Usize id)
    rw [cast_usize_val, hs] at hget
    have hcast : (UScalar.cast .U32 (Slice.len sl)).val = (m.bytes bytes).length := by
      have : (Slice.len sl).val < 2 ^ 32 := by
        have := ch.send_window.hBounds; rw [hlen]; scalar_tac
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simpa using this), hlen]
    obtain ⟨w', hw', hw'v⟩ := ok_of_spec (U32.sub_spec (x := ch.send_window)
      (y := UScalar.cast .U32 (Slice.len sl)) (by rw [hcast]; exact okWindow))
    have wv : w'.val = ch.send_window.val - (m.bytes bytes).length := by
      rw [hw'v.1, hcast]
    let ch' : engine.Channel B := { ch with send_window := w' }
    obtain ⟨bslots, border, blen⟩ := hback ch (by rw [cast_usize_val]; exact hs) ch'
    rw [cast_usize_val] at bslots
    have w : Written s.channels (back (some ch')) id.val ch' := ⟨bslots, border, blen⟩
    have fits : (ringList s.ready).length < s.ready.slots.val.length := by
      have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
    obtain ⟨r', hpush, hheld, hlen'⟩ := push_spec s.ready (ringList s.ready) wf.ready
      (dataMsg ch.peer code bytes) fits
    have wfw := Wf.written (ch' := ch') wf held rfl rfl rfl rfl w
    refine taken (s' := { s with ready := r', channels := back (some ch') }) (obs := .None) r
      (by cases code <;> simp only [dataMsg] at sd hpush <;>
        simp [step.Ssh.step, step.Ssh.on_send_data, hc, room_eq, room, send, hsl, peer,
          sd, hget, lift, hw', hpush, ch'])
      { wfw with ready := ringWf_of_holds hheld,
                 caps := wf.caps.keep rfl rfl rfl rfl hlen' rfl rfl rfl } rfl rfl ?_
    have put := put_channel_view (m := m) (c := c) (ch' := ch') wf held rfl rfl rfl w
    have after : view m c { s with ready := r', channels := back (some ch') } =
        SshSpec.sendData (view m c s) (channel m ch) (code.map u32) (m.bytes bytes) := by
      have e : view m c { s with ready := r', channels := back (some ch') } =
          { view m c { s with channels := back (some ch') } with
            ready := (ringList r').map (msg m) } := rfl
      rw [e, put, ringList_of_holds hheld]
      simp only [List.map_append, List.map_cons, List.map_nil, msg_dataMsg]
      have cw : channel m ch' =
          { channel m ch with sendWindow := (channel m ch).sendWindow - (m.bytes bytes).length } := by
        simp only [channel, ch', wv]
      rw [cw]
      cases code <;> rfl
    have chId : (channel m ch).localId = u32 id := by
      have key := wf.channelKeys _ _ held
      apply UInt32.toNat_inj.mp
      simp only [channel, u32_toNat', key]
    have known : SshSpec.channel (view m c s) (channel m ch).localId = some (channel m ch) := by
      rw [chId, chv]; rfl
    simp only [Bool.or_eq_false_iff] at flags
    obtain ⟨⟨f1, f2⟩, f3⟩ := flags
    obtain ⟨sendValid, sendFits⟩ := Bool.and_eq_true_iff.mp hsd
    have st := SshSpec.Transition.step _ (.sendData (channel m ch).localId (code.map u32)
        (m.bytes bytes)) _ valid
      (SshSpec.EngineStep.sendData (view m c s) (channel m ch) (code.map u32) (m.bytes bytes)
        (by simpa [view] using hc) (by simpa [SshSpec.readyRoom, view] using room) known
        okConfirmed ⟨f1, f2, f3⟩ okWindow (by simpa [channel, u32_toNat'] using okPacket)
        (by cases code <;> exact sendValid) (by cases code <;> exact sendFits))
    rw [after]
    simp only [SshSpec.observe] at st
    exact chId ▸ st

theorem notice_room_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (c : SshSpec.Config) (s : engine.Ssh B W A N M)
    (wf : Wf s) (ag : Agrees s.settings c) :
    step.Ssh.notice_room bi wi ai s = ok (decide ((ringList s.notices).length < c.noticeLimit)) := by
  have hlen := wf.notices.1
  simp only [step.Ssh.notice_room, ring.Ring.impl.len, bind_ok, ag.noticeLimit]
  congr 1
  simp only [decide_eq_decide, ← hlen]
  exact ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩

/-- `find_channel id`: the key `id` when slot `id` holds a channel. -/
theorem find_channel_eq (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (s : engine.Ssh B W A N M) (id : Std.U32) :
    engine.Ssh.find_channel bi wi ai s id = ok (match slotItem s.channels id.val with
      | some _ => some (UScalar.cast .Usize id)
      | none => none) := by
  have get := SlabProofs.get_spec s.channels (UScalar.cast .Usize id)
  rw [cast_usize_val] at get
  simp only [engine.Ssh.find_channel, lift, bind_ok, get]
  cases slotItem s.channels id.val <;> rfl

/-- RFC 4254 section 5.3: once every buffered byte was read, the peer's EOF
is delivered to the application, once. -/
theorem deliverEof_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a) (id : Std.U32) :
    StepRefines bi wi ai m c (.DeliverEof id) (.deliverEof (u32 id)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have chv := channel_view (m := m) (c := c) wf id
  have no : (¬ (ringList s.notices).length < c.noticeLimit ∨
      ∀ ch, slotItem s.channels id.val = some ch →
        ¬ (ch.received_eof = true ∧ ch.eof_delivered = false ∧ ringList ch.buffered = [])) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.deliverEof (u32 id)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.deliverEof (u32 id) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case deliverEof ch room known eof once empty =>
      simp only [SshSpec.Input.deliverEof.injEq] at hi
      rw [← hi, chv] at known
      obtain ⟨ch0, held, rfl⟩ := Option.map_eq_some_iff.mp known
      simp only [SshSpec.noticeRoom, view, List.length_map] at room
      simp only [channel, List.map_eq_nil_iff] at eof once empty
      rcases h with h | h
      · exact h room
      · exact h ch0 held ⟨eof, once, empty⟩
  have room_eq := notice_room_spec bi wi ai c s wf ag
  have find := find_channel_eq bi wi ai s id
  by_cases room : (ringList s.notices).length < c.noticeLimit
  case neg =>
    exact not_taken (by simp [step.Ssh.step, step.Ssh.on_deliver_eof, room_eq, room])
      (no (Or.inl room))
  generalize hs : slotItem s.channels id.val = item at find no chv
  cases item with
  | none =>
    simp only at find
    exact not_taken (by simp [step.Ssh.step, step.Ssh.on_deliver_eof, room_eq, room, find])
      (no (Or.inr fun _ e => by cases e))
  | some ch =>
    simp only at find
    have held : s.channels.slots.val[id.val]? = some (some ch) := by
      unfold slotItem at hs; split at hs <;> simp_all
    obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels (UScalar.cast .Usize id)
    rw [cast_usize_val, hs] at hget
    have backAt := fun y => hback ch (by rw [cast_usize_val]; exact hs) y
    have same : back (some ch) = s.channels := by
      obtain ⟨bslots, border, blen⟩ := backAt ch
      rw [cast_usize_val] at bslots
      exact written_same held ⟨bslots, border, blen⟩
    have eta : ({ s with channels := s.channels } : engine.Ssh B W A N M) = s := rfl
    have wfc := wf.channelRings ch (by
      obtain ⟨ks, h⟩ := wf.channels
      obtain ⟨k, hk, hk', e, x⟩ := slotItem_some h hs
      rw [slabList_of_holds h]
      exact x ▸ List.getElem_mem hk)
    have empty := is_empty_spec ch.buffered (ringList ch.buffered) wfc.1
    cases heof : ch.received_eof
    case false =>
      exact not_taken
        (by simp [step.Ssh.step, step.Ssh.on_deliver_eof, room_eq, room, find, hget, heof, same])
        (no (Or.inr fun ch' e => by cases e; simp [heof]))
    cases hdel : ch.eof_delivered
    case true =>
      exact not_taken
        (by simp [step.Ssh.step, step.Ssh.on_deliver_eof, room_eq, room, find, hget, heof, hdel,
          same])
        (no (Or.inr fun ch' e => by cases e; simp [hdel]))
    by_cases hemp : ringList ch.buffered = []
    case neg =>
      exact not_taken
        (by simp [step.Ssh.step, step.Ssh.on_deliver_eof, room_eq, room, find, hget, heof, hdel,
          empty, hemp, same])
        (no (Or.inr fun ch' e => by cases e; simp [hemp]))
    let ch' : engine.Channel B := { ch with eof_delivered := true }
    obtain ⟨bslots, border, blen⟩ := backAt ch'
    rw [cast_usize_val] at bslots
    have w : Written s.channels (back (some ch')) id.val ch' := ⟨bslots, border, blen⟩
    have fits : (ringList s.notices).length < s.notices.slots.val.length := by
      have := wf.caps.notices; rw [← ag.noticeLimit] at this; omega
    obtain ⟨r', hpush, hheld, hlen'⟩ := push_spec s.notices (ringList s.notices) wf.notices
      (types.Notice.Eof id) fits
    have wfw := Wf.written (ch' := ch') wf held rfl rfl rfl rfl w
    refine taken (s' := { s with notices := r', channels := back (some ch') }) (obs := .None) r
      (by simp [step.Ssh.step, step.Ssh.on_deliver_eof, room_eq, room, find, hget, heof, hdel,
        empty, hemp, hpush, ch'])
      { wfw with notices := ringWf_of_holds hheld,
                 caps := wf.caps.keep rfl rfl hlen' rfl rfl rfl rfl rfl } rfl rfl ?_
    have put := put_channel_view (m := m) (c := c) (ch' := ch') wf held rfl rfl rfl w
    have chId : (channel m ch).localId = u32 id := by
      have key := wf.channelKeys _ _ held
      apply UInt32.toNat_inj.mp
      simp only [channel, u32_toNat', key]
    have after : view m c { s with notices := r', channels := back (some ch') } =
        { SshSpec.putChannel (view m c s) { channel m ch with eofDelivered := true } with
          notices := (view m c s).notices ++ [.eof (channel m ch).localId] } := by
      have e : view m c { s with notices := r', channels := back (some ch') } =
          { view m c { s with channels := back (some ch') } with
            notices := (ringList r').map (notice m c) } := rfl
      rw [e, put, ringList_of_holds hheld, chId]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rfl
    have known : SshSpec.channel (view m c s) (channel m ch).localId = some (channel m ch) := by
      rw [chId, chv]; rfl
    have st := SshSpec.Transition.step _ (.deliverEof (channel m ch).localId) _ valid
      (SshSpec.EngineStep.deliverEof (view m c s) (channel m ch)
        (by simpa [SshSpec.noticeRoom, view] using room) known
        (by simpa [channel] using heof) (by simpa [channel] using hdel)
        (by simp [channel, hemp]))
    rw [after]
    simp only [SshSpec.observe] at st
    exact chId ▸ st

end SshRefines

#print axioms SshRefines.sendData_refines
#print axioms SshRefines.deliverEof_refines
