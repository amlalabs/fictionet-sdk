import SshRefines.SentChannel

/-! # The service queue's flush (RFC 4253 sections 6.1, 7.1, 7.3; RFC 4254)

`sent_service_spec`: the effects of sending any message the service queue
holds are the spec's (`SshSpec.sentEffects`). The room and machine limits
each arm needs are asked only for the messages that use them. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

theorem globalReq_clone {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
    {m : Model B N M A} {c : SshSpec.Config} {w : W} (laws : Laws bi wi ai m c w)
    (q : types.GlobalReq B) :
    types.GlobalReq.Insts.CoreCloneClone.clone bi.corecloneCloneInst q = ok q := by
  have cl := laws.cloneBytes
  cases q <;> simp [types.GlobalReq.Insts.CoreCloneClone.clone, cl,
    core.clone.impls.CloneU32.clone, lift]

theorem chanReq_clone {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
    {m : Model B N M A} {c : SshSpec.Config} {w : W} (laws : Laws bi wi ai m c w)
    (q : types.ChanReq B) :
    types.ChanReq.Insts.CoreCloneClone.clone bi.corecloneCloneInst q = ok q := by
  have cl := laws.cloneBytes
  cases q <;> simp [types.ChanReq.Insts.CoreCloneClone.clone, cl,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneBool.clone, lift]

/-- RFC 4252, RFC 4254: the effects of sending any message that is not a key
exchange packet are the spec's (`SshSpec.sentEffects`). -/
theorem sent_service_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (ag : Agrees s.settings c)
    (x : types.Msg B N) (kind : SshSpec.Memory.nonKex (msg m x) = true)
    (fitsOutput : (ringList s.output).length + 1 < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (count : ∀ names, msg m x = .userauthFailure names false → FailureFits (view m c s))
    (globalRoom : ∀ request, x = .GlobalRequest true request →
      (ringList s.global_out).length < s.global_out.slots.val.length)
    (remote : ∀ reply request, x = .GlobalRequest reply request → IsTcpipForward request →
      RemoteFits (view m c s))
    (requests : ∀ peer request, x = .ChannelRequest peer true request →
      RequestsOutFits (view m c s) (u32 peer)) :
    ∃ sent s', engine.sent_of bi.corecloneCloneInst x = ok sent ∧
      engine.Ssh.sent_effects bi wi ai s sent = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.sentEffects c (view m c s) (msg m x) := by
  have nothing : ∀ sent, sent = engine.Sent.Nothing →
      (∀ a : SshSpec.State, SshSpec.sentEffects c a (msg m x) = a) →
      engine.sent_of bi.corecloneCloneInst x = ok sent →
      ∃ sent s', engine.sent_of bi.corecloneCloneInst x = ok sent ∧
        engine.Ssh.sent_effects bi wi ai s sent = ok s' ∧ Wf s' ∧ Keeps s s' ∧
        view m c s' = SshSpec.sentEffects c (view m c s) (msg m x) := by
    intro sent e same h
    subst e
    exact ⟨_, s, h, sent_nothing_spec bi wi ai s, wf, Keeps.refl s, (same _).symm⟩
  cases x <;> simp [msg, SshSpec.Memory.nonKex, SshSpec.Memory.isKex,
    SshSpec.Memory.isKexinit, SshSpec.Memory.isReply, SshSpec.Memory.isNewkeys] at kind
  case Disconnect reason desc lang =>
    obtain ⟨s', h, w', k', v⟩ := sent_disconnect_spec bi wi ai m c s wf (by omega) fitsNotices
      reason (m.bytes desc) (m.bytes lang)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case UserauthFailure names partialSuccess =>
    obtain ⟨s', h, w', k', v⟩ := sent_failure_spec bi wi ai m c s wf laws ag fitsOutput
      fitsNotices (names.val.map m.bytes) partialSuccess
      (fun e => count (names.val.map m.bytes) (by simp [msg, e]))
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case UserauthFailureMethods ms partialSuccess =>
    obtain ⟨s', h, w', k', v⟩ := sent_failure_spec bi wi ai m c s wf laws ag fitsOutput
      fitsNotices (methods ms) partialSuccess
      (fun e => count (methods ms) (by simp [msg, e]))
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case UserauthSuccess =>
    obtain ⟨s', h, w', k', v⟩ := sent_success_spec bi wi ai m c s wf laws fitsNotices
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case UserauthPkOk alg blob =>
    obtain ⟨s', h, w', k', v⟩ := sent_pause_spec bi wi ai m c s wf
      (.userauthPkOk (m.bytes alg) (m.bytes blob)) (Or.inl ⟨_, _, rfl⟩)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case UserauthPasswdChangereq prompt lang =>
    obtain ⟨s', h, w', k', v⟩ := sent_pause_spec bi wi ai m c s wf
      (.userauthPasswdChangereq (m.bytes prompt) (m.bytes lang)) (Or.inr ⟨_, _, rfl⟩)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case GlobalRequest reply request =>
    obtain ⟨s', h, w', k', v⟩ := sent_global_spec bi wi ai m c s wf laws reply request
      (fun e => globalRoom request (by rw [e])) (remote reply request rfl)
    exact ⟨_, s', by simp [engine.sent_of, globalReq_clone laws], h, w', k', v⟩
  case ChannelRequest peer reply request =>
    obtain ⟨s', h, w', k', v⟩ := sent_request_spec bi wi ai m c s wf peer reply request
      (fun e => requests peer request (by rw [e]))
    exact ⟨_, s', by simp [engine.sent_of, chanReq_clone laws], h, w', k', v⟩
  case ChannelClose peer =>
    obtain ⟨s', h, w', k', v⟩ := sent_close_spec bi wi ai m c s wf peer
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case ChannelOpen sender window maxPacket ck =>
    obtain ⟨s', h, w', k', v⟩ := sent_open_spec bi wi ai m c s wf sender (u32 window)
      (u32 maxPacket) (chanType m ck)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case ChannelOpenConfirmation recipient sender window maxPacket data =>
    obtain ⟨s', h, w', k', v⟩ := sent_confirm_spec bi wi ai m c s wf fitsNotices recipient sender
      (u32 window) (u32 maxPacket) (m.bytes data)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  all_goals
    exact nothing _ rfl (fun a => by simp [msg, SshSpec.sentEffects]) (by simp [engine.sent_of])

end SshRefines

#print axioms SshRefines.sent_service_spec
