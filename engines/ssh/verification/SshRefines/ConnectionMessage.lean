import SshRefines.ReceiveChannel

/-! # One connection-protocol message (RFC 4254 sections 4-7)

`connection_message_spec`: `connection_message` is
`SshSpec.connectionMessage` of the view, for every message: global requests
and replies, channel opens and the answers to ours, messages to a channel
found by its number (`receive_channel_spec`), and every other message, or a
channel message whose number is not a channel, is a protocol error. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- The channel and bytes of a data or extended data message. -/
def dataTo : types.Msg B N → Option (Std.U32 × B)
  | .ChannelData r data => some (r, data)
  | .ChannelExtendedData r _ data => some (r, data)
  | _ => none

theorem dataTo_of_dataOf {x : types.Msg B N} {d : B} (h : dataOf x = some d) :
    ∃ r, dataTo x = some (r, d) := by
  cases x <;> simp [dataOf] at h <;> subst h <;> simp [dataTo]

/-- A free segment in the addressed channel's ring, only where `receive_data`
keeps data: a confirmed channel the peer has not ended, data within the
channel's maximum packet and partly inside its window (`SshSpec.appendsData`,
`SshSpec.bufferFull`). -/
def DataRoom (m : Model B N M A) (s : engine.Ssh B W A N M) (x : types.Msg B N) : Prop :=
  ∀ (key : Nat) (ch : engine.Channel B) r d, s.channels.slots.val[key]? = some (some ch) →
    dataTo x = some (r, d) → ch.id = r → ch.confirmed = true → ch.received_eof = false →
    ch.received_close = false → (m.bytes d).length ≤ ch.own_max.val →
    (m.bytes d).take ch.receive_window.val ≠ [] →
    (ringList ch.buffered).length < ch.buffered.slots.val.length

/-- A remote forwarding the peer allocated (`ReplyGrows`) fits in memory. -/
def RemoteRoom (m : Model B N M A) (c : SshSpec.Config) (s : engine.Ssh B W A N M)
    (x : types.Msg B N) : Prop :=
  ∀ d, x = .RequestSuccess d → ReplyGrows c (view m c s) true (m.bytes d) →
    RemoteFits (view m c s)

/-- Room for one connection message (owner decision 1 limits included), each
asked only where the Rust uses it. -/
structure ConnectionRoom (m : Model B N M A) (c : SshSpec.Config) (s : engine.Ssh B W A N M)
    (x : types.Msg B N) : Prop where
  out : (ringList s.output).length + 1 < s.output.slots.val.length
  notices : (ringList s.notices).length + 1 < s.notices.slots.val.length
  batch : (ringList s.ready).length + (c.requestLimit + 1) ≤ c.readyLimit
  data : DataRoom m s x
  remote : RemoteRoom m c s x

/-- RFC 4254 sections 4-7: `connection_message` is `SshSpec.connectionMessage`
of the view. -/
theorem connection_message_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c) (lim : Limits s.settings)
    (laws : Laws bi wi ai m c s.world) (x : types.Msg B N) (room : ConnectionRoom m c s x) :
    ∃ s', connection.Ssh.connection_message bi wi ai s x = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.connectionMessage c (view m c s) (msg m x) := by
  have out := room.out
  have notices := room.notices
  have nfits : (ringList s.notices).length < s.notices.slots.val.length := by omega
  have rfits : (ringList s.ready).length < s.ready.slots.val.length := by
    have := wf.caps.ready; rw [← ag.readyLimit] at this; have := room.batch; omega
  obtain ⟨dis, hdis, wdis, kdis, vdis⟩ := disconnect_spec bi wi ai m c s wf laws out nfits
    engine.PROTOCOL_ERROR
  rw [protocol_error] at vdis
  -- A message to a channel by its number.
  have toChannel : ∀ r : Std.U32, (∀ r' d, dataTo x = some (r', d) → r' = r) →
      ∃ s', (do
          let pos ← engine.Ssh.find_channel bi wi ai s r
          match pos with
          | none => engine.Ssh.disconnect bi wi ai s engine.PROTOCOL_ERROR
          | some pos1 => connection.Ssh.receive_channel bi wi ai s pos1 x) = ok s' ∧ Wf s' ∧
        Keeps s s' ∧
        view m c s' = (match SshSpec.channel (view m c s) (u32 r) with
          | none => SshSpec.disconnect (view m c s) 2
          | some ch => SshSpec.receiveChannel c (view m c s) ch (msg m x)) := by
    intro r hr
    obtain ⟨found, hf, hfv⟩ := find_channel_spec (m := m) (c := c) wf r
    rw [hf, bind_ok]
    cases found with
    | none =>
      simp only at hfv
      exact ⟨dis, hdis, wdis, kdis, by rw [vdis, hfv]⟩
    | some key =>
      obtain ⟨kv, ch, held, hch⟩ := hfv
      have idEq : ch.id = r := by
        apply UScalar.eq_of_val_eq
        rw [wf.channelKeys _ _ held, kv]
      obtain ⟨s', h', w', k', v'⟩ := receive_channel_spec bi wi ai m c s wf ag laws out notices
        room.batch held x (fun d hd cf => by
          obtain ⟨r', hd'⟩ := dataTo_of_dataOf hd
          have e := hr r' d hd'
          subst e
          exact room.data key.val ch r' d held hd' idEq cf)
      exact ⟨s', h', w', k', by rw [v', hch]⟩
  unfold connection.Ssh.connection_message SshSpec.connectionMessage
  cases x
  case GlobalRequest reply request =>
    obtain ⟨s', h', w', k', v'⟩ := queue_global_spec bi wi ai m c s wf ag laws rfits nfits reply
      request
    exact ⟨s', h', w', k', by rw [v']; rfl⟩
  case RequestSuccess d =>
    obtain ⟨s', h', w', k', v'⟩ := receive_global_reply_spec bi wi ai m c s wf laws out notices
      true d (room.remote d rfl)
    exact ⟨s', h', w', k', by rw [v']; rfl⟩
  case RequestFailure =>
    obtain ⟨e, he, hev⟩ := laws.empty
    obtain ⟨s', h', w', k', v'⟩ := receive_global_reply_spec bi wi ai m c s wf laws out notices
      false e (fun g => by simp [ReplyGrows] at g)
    exact ⟨s', by simp only [he, bind_ok]; exact h', w', k', by rw [v', hev]; rfl⟩
  case ChannelOpen peer window maxPacket kind =>
    obtain ⟨s', h', w', k', v'⟩ := receive_open_spec bi wi ai m c s wf ag lim laws out nfits
      rfits peer window maxPacket kind
    exact ⟨s', h', w', k', by rw [v']; rfl⟩
  case ChannelOpenConfirmation id peer window maxPacket d =>
    obtain ⟨s', h', w', k', v'⟩ := receive_confirmation_spec bi wi ai m c s wf ag laws out nfits
      id peer window maxPacket d
    exact ⟨s', h', w', k', by rw [v']; rfl⟩
  case ChannelOpenFailure id reason desc lang =>
    obtain ⟨s', h', w', k', v'⟩ := receive_open_failure_spec bi wi ai m c s wf laws out nfits
      id reason
    exact ⟨s', h', w', k', by rw [v']; rfl⟩
  case ChannelWindowAdjust r n =>
    exact toChannel r (fun _ _ h => by simp [dataTo] at h)
  case ChannelData r d =>
    exact toChannel r (fun _ _ h => by simp [dataTo] at h; exact h.1.symm)
  case ChannelExtendedData r code d =>
    exact toChannel r (fun _ _ h => by simp [dataTo] at h; exact h.1.symm)
  case ChannelEof r =>
    exact toChannel r (fun _ _ h => by simp [dataTo] at h)
  case ChannelClose r =>
    exact toChannel r (fun _ _ h => by simp [dataTo] at h)
  case ChannelRequest r reply request =>
    exact toChannel r (fun _ _ h => by simp [dataTo] at h)
  case ChannelSuccess r =>
    exact toChannel r (fun _ _ h => by simp [dataTo] at h)
  case ChannelFailure r =>
    exact toChannel r (fun _ _ h => by simp [dataTo] at h)
  all_goals
    exact ⟨dis, hdis, wdis, kdis, by rw [vdis]; rfl⟩

end SshRefines

#print axioms SshRefines.connection_message_spec
