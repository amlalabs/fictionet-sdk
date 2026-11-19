import SshRefines.ChannelNotice

/-! # A message to an established channel (RFC 4254 sections 5-8)

`receive_channel_spec`: `receive_channel` on the channel in slot `pos` is
`SshSpec.receiveChannel` of the view, for every message: a channel closed by
the peer or not yet confirmed is a protocol error; data goes through
`receive_data_spec`, WINDOW_ADJUST grows the send window up to the uint32
limit, EOF is taken once, CLOSE through `receive_close_spec`, requests
through `channel_notice_spec` or `queue_channel_request_spec` (none after
our CLOSE), replies through `receive_request_reply_spec`, and any other
message is a protocol error. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- The bytes of a data or extended data message. -/
def dataOf : types.Msg B N → Option B
  | .ChannelData _ data => some data
  | .ChannelExtendedData _ _ data => some data
  | _ => none

/-- RFC 4254 sections 5-8: `receive_channel` is `SshSpec.receiveChannel` of
the view. Room: output and notices for a disconnect and two notices, the
ready batch of a peer CLOSE (`readyBatchRoom`), and a free segment in the
channel's ring only where `receive_data` keeps data (`SshSpec.bufferFull`). -/
theorem receive_channel_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c)
    (laws : Laws bi wi ai m c s.world)
    (out : (ringList s.output).length + 1 < s.output.slots.val.length)
    (notices : (ringList s.notices).length + 1 < s.notices.slots.val.length)
    (batch : (ringList s.ready).length + (c.requestLimit + 1) ≤ c.readyLimit)
    {pos : Usize} {ch : engine.Channel B} (held : s.channels.slots.val[pos.val]? = some (some ch))
    (x : types.Msg B N)
    (room : ∀ data, dataOf x = some data → ch.confirmed = true → ch.received_eof = false →
      ch.received_close = false → (m.bytes data).length ≤ ch.own_max.val →
      (m.bytes data).take ch.receive_window.val ≠ [] →
      (ringList ch.buffered).length < ch.buffered.slots.val.length) :
    ∃ s', connection.Ssh.receive_channel bi wi ai s pos x = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.receiveChannel c (view m c s) (channel m ch) (msg m x) := by
  have hs : slotItem s.channels pos.val = some ch := by unfold slotItem; rw [held]
  obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels pos
  rw [hs] at hget
  have backAt := fun y => hback ch hs y
  have same : back (some ch) = s.channels := by
    obtain ⟨bslots, border, blen⟩ := backAt ch
    exact written_same held ⟨bslots, border, blen⟩
  have eta : ({ s with channels := s.channels } : engine.Ssh B W A N M) = s := rfl
  obtain ⟨dis, hdis, wdis, kdis, vdis⟩ := disconnect_spec bi wi ai m c s wf laws out (by omega)
    engine.PROTOCOL_ERROR
  rw [protocol_error] at vdis
  unfold connection.Ssh.receive_channel SshSpec.receiveChannel
  by_cases rc : ch.received_close = true
  · refine ⟨dis, by simp [hget, rc, same, hdis], wdis, kdis, ?_⟩
    rw [vdis]; simp [channel, rc]
  by_cases cf : ch.confirmed = true
  case neg =>
    refine ⟨dis, by simp [hget, rc, cf, same, hdis], wdis, kdis, ?_⟩
    rw [vdis]; simp [channel, rc, cf]
  have rc' : (channel m ch).receivedClose = false := by simpa [channel] using rc
  have cf' : (channel m ch).confirmed = true := cf
  simp only [rc', cf', Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have rcF : ch.received_close = false := by simpa using rc
  cases x
  case ChannelData r data =>
    obtain ⟨s', h', w', k', v'⟩ := receive_data_spec bi wi ai m c s wf laws out (by omega) held none
      data (room data rfl cf)
    exact ⟨s', by simp [hget, rcF, cf, same]; exact h', w', k', by rw [v']; rfl⟩
  case ChannelExtendedData r code data =>
    obtain ⟨s', h', w', k', v'⟩ := receive_data_spec bi wi ai m c s wf laws out (by omega) held
      (some code) data (room data rfl cf)
    exact ⟨s', by simp [hget, rcF, cf, same]; exact h', w', k', by rw [v']; rfl⟩
  case ChannelClose r =>
    obtain ⟨s', h', w', k', v'⟩ := receive_close_spec bi wi ai m c s wf ag held batch
    exact ⟨s', by simp [hget, rcF, cf, same]; exact h', w', k', by rw [v']; rfl⟩
  case ChannelSuccess r =>
    obtain ⟨s', h', w', k', v'⟩ := receive_request_reply_spec bi wi ai m c s wf laws out notices
      held true
    exact ⟨s', by simp [hget, rcF, cf, same]; exact h', w', k', by rw [v']; rfl⟩
  case ChannelFailure r =>
    obtain ⟨s', h', w', k', v'⟩ := receive_request_reply_spec bi wi ai m c s wf laws out notices
      held false
    exact ⟨s', by simp [hget, rcF, cf, same]; exact h', w', k', by rw [v']; rfl⟩
  case ChannelRequest r reply request =>
    cases hcl : ch.closing
    case true =>
      refine ⟨s, by simp [hget, rcF, cf, hcl, same], wf, Keeps.refl s, ?_⟩
      simp [msg, channel, hcl]
    have notice := is_notice_spec m request
    by_cases nt : SshSpec.isNotice (chanReq m request) = true
    · obtain ⟨s', h', w', k', v'⟩ := channel_notice_spec bi wi ai m c s wf laws out notices held
        reply request
      refine ⟨s', by simp [hget, rcF, cf, hcl, notice, nt, same]; exact h', w', k', ?_⟩
      rw [v']
      simp [msg, channel, hcl, nt, noticeArm]
      rfl
    · have rfits : (ringList s.ready).length < s.ready.slots.val.length := by
        have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
      obtain ⟨s', h', w', k', v'⟩ := queue_channel_request_spec bi wi ai m c s wf ag laws rfits
        (by omega) held reply request
      refine ⟨s', by simp [hget, rcF, cf, hcl, notice, nt, same]; exact h', w', k', ?_⟩
      rw [v']
      simp [msg, channel, hcl, nt]
  case ChannelEof r =>
    cases he : ch.received_eof
    case true =>
      refine ⟨dis, by simp [hget, rcF, cf, he, same, hdis], wdis, kdis, ?_⟩
      rw [vdis]; simp [msg, channel, he]
    let ch' : engine.Channel B := { ch with received_eof := true }
    obtain ⟨bslots, border, blen⟩ := backAt ch'
    have w : Written s.channels (back (some ch')) pos.val ch' := ⟨bslots, border, blen⟩
    have wfw := Wf.written (ch' := ch') wf held rfl rfl rfl rfl w
    have put := put_channel_view (m := m) (c := c) (ch' := ch') wf held rfl rfl rfl w
    refine ⟨{ s with channels := back (some ch') }, by simp [hget, rcF, cf, he, ch'], wfw,
      ⟨rfl, rfl⟩, ?_⟩
    rw [put]
    simp [msg, channel, he, ch', cf, rcF]
  case ChannelWindowAdjust r bytes =>
    obtain ⟨w64, hw64, hw64v⟩ := ok_of_spec (U64.add_spec
      (x := UScalar.cast .U64 ch.send_window) (y := UScalar.cast .U64 bytes) (by scalar_tac))
    have wv : w64.val = ch.send_window.val + bytes.val := by
      rw [hw64v]; simp
    have lim : connection.WINDOW_LIMIT.val = SshSpec.windowLimit := by
      simp [connection.WINDOW_LIMIT, SshSpec.windowLimit]
    have spec_none := SshSpec.CreditEquivalence.grant_isNone (channel m ch).sendWindow
      (u32 bytes).toNat
    by_cases over : SshSpec.windowLimit < ch.send_window.val + bytes.val
    · have big : connection.WINDOW_LIMIT.val < w64.val := by omega
      refine ⟨dis, by simp [hget, rcF, cf, hw64, big, same, lift, hdis], wdis, kdis, ?_⟩
      rw [vdis]
      have : ((ByteStream.Credit.ofWindow (channel m ch).sendWindow).grant (u32 bytes).toNat
          SshSpec.windowLimit).isNone = true := by
        rw [spec_none]; simp [channel, u32_toNat']; omega
      simp [msg, this]
    have small : ¬ connection.WINDOW_LIMIT.val < w64.val := by omega
    have notNone : ((ByteStream.Credit.ofWindow (channel m ch).sendWindow).grant (u32 bytes).toNat
        SshSpec.windowLimit).isNone = false := by
      rw [spec_none]; simp [channel, u32_toNat']; omega
    let ch' : engine.Channel B := { ch with send_window := UScalar.cast .U32 w64 }
    have newWindow : (UScalar.cast .U32 w64).val = ch.send_window.val + bytes.val := by
      have : w64.val < 2 ^ 32 := by unfold SshSpec.windowLimit at over; omega
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simpa using this), wv]
    obtain ⟨bslots, border, blen⟩ := backAt ch'
    have w : Written s.channels (back (some ch')) pos.val ch' := ⟨bslots, border, blen⟩
    have wfw := Wf.written (ch' := ch') wf held rfl rfl rfl rfl w
    have put := put_channel_view (m := m) (c := c) (ch' := ch') wf held rfl rfl rfl w
    refine ⟨{ s with channels := back (some ch') }, by
        simp [hget, rcF, cf, hw64, small, lift, ch'], wfw, ⟨rfl, rfl⟩, ?_⟩
    rw [put]
    have cw : channel m ch' =
        { channel m ch with sendWindow := (channel m ch).sendWindow + (u32 bytes).toNat } := by
      simp only [channel, ch', newWindow, u32_toNat']
    simp only [msg, notNone, Bool.false_eq_true, ↓reduceIte, cw]
    simp [channel, cf, rcF]
  all_goals
    refine ⟨dis, by simp [hget, same, hdis], wdis, kdis, ?_⟩
    rw [vdis]; simp [msg]

end SshRefines

#print axioms SshRefines.receive_channel_spec
