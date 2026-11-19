import SshRefines.GlobalReply

/-! # A received notification request (RFC 4254 sections 5.4, 6.7-6.10)

`noticeArm` names the notification arm of `SshSpec.receiveChannel`: a
notification that asks for a reply is a protocol error; an allowed one is
shown to the application and takes effect, except a signal the world does
not support, which is only shown.

`channel_notice_spec`: `channel_notice` on the channel in slot `pos` is
`noticeArm` of the view. Two notice slots are asked: the request notice and
the terminal notice a window-change gives. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- The notification arm of `SshSpec.receiveChannel`, as written there. -/
def noticeArm (c : SshSpec.Config) (s : SshSpec.State) (ch : SshSpec.Channel) (reply : Bool)
    (request : SshSpec.ChanReq) : SshSpec.State :=
  if reply then SshSpec.disconnect s 2
  else if SshSpec.requestAllowed c ch request then
    let s := { s with notices := s.notices ++ [.request ch.localId request] }
    if (match request with | .signal .. => !c.signalsSupported | _ => false) then s
    else SshSpec.applyRequest c s ch request
  else s

/-- RFC 4254 sections 5.4, 6.7-6.10: `channel_notice` is `noticeArm` of the
view. -/
theorem channel_notice_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (out : (ringList s.output).length + 1 < s.output.slots.val.length)
    (notices : (ringList s.notices).length + 1 < s.notices.slots.val.length)
    {pos : Usize} {ch : engine.Channel B} (held : s.channels.slots.val[pos.val]? = some (some ch))
    (reply : Bool) (request : types.ChanReq B) :
    ∃ s', connection.Ssh.channel_notice bi wi ai s pos reply request = ok s' ∧ Wf s' ∧
      Keeps s s' ∧
      view m c s' = noticeArm c (view m c s) (channel m ch) reply (chanReq m request) := by
  have hs : slotItem s.channels pos.val = some ch := by unfold slotItem; rw [held]
  unfold connection.Ssh.channel_notice noticeArm
  cases reply
  case true =>
    obtain ⟨dis, hdis, wdis, kdis, vdis⟩ := disconnect_spec bi wi ai m c s wf laws out (by omega)
      engine.PROTOCOL_ERROR
    rw [protocol_error] at vdis
    exact ⟨dis, by simp [hdis], wdis, kdis, by simpa using vdis⟩
  have allowed := request_allowed_spec bi wi ai m c s laws ch request
  by_cases al : SshSpec.requestAllowed c (channel m ch) (chanReq m request) = true
  case neg =>
    simp only [Bool.not_eq_true] at al
    refine ⟨s, by simp [SlabProofs.get_spec, hs, allowed, al], wf, Keeps.refl s, ?_⟩
    simp [al]
  obtain ⟨r1, hp1, hh1, hl1⟩ := push_spec s.notices _ wf.notices
    (types.Notice.Request ch.id request) (by omega)
  let s1 : engine.Ssh B W A N M := { s with notices := r1 }
  have wf1 : Wf s1 :=
    { wf with notices := ringWf_of_holds hh1, caps := wf.caps.keep rfl rfl hl1 rfl rfl rfl rfl rfl }
  have v1 : view m c s1 = { view m c s with
      notices := (view m c s).notices ++ [.request (u32 ch.id) (chanReq m request)] } := by
    change { view m c s with notices := (ringList r1).map (notice m) } = _
    rw [ringList_of_holds hh1]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rfl
  have nfits : (ringList s1.notices).length < s1.notices.slots.val.length := by
    change (ringList r1).length < r1.slots.val.length
    rw [ringList_of_holds hh1, hl1, List.length_append]; simp; omega
  have sig := laws.signalsSupported
  cases hr : request
  case Signal label =>
    cases hsup : c.signalsSupported
    · refine ⟨s1, ?_, wf1, ⟨rfl, rfl⟩, ?_⟩
      · subst hr
        simp [SlabProofs.get_spec, hs, allowed, al, sig, hsup, chanReq_clone laws, hp1]
        rfl
      · subst hr
        rw [v1]
        simp only [chanReq] at al ⊢
        simp [al]
        rfl
    · obtain ⟨s2, h2, wf2, set2, world2, -, -, v2⟩ :=
        apply_request_spec bi wi ai m c s1 wf1 laws (key := pos) held nfits request
      refine ⟨s2, ?_, wf2, ⟨set2, world2⟩, ?_⟩
      · subst hr
        simp [SlabProofs.get_spec, hs, allowed, al, sig, hsup, chanReq_clone laws, hp1]
        exact h2
      · subst hr
        rw [v2, v1]
        simp only [chanReq] at al ⊢
        simp [al]
        rfl
  all_goals
    obtain ⟨s2, h2, wf2, set2, world2, -, -, v2⟩ :=
      apply_request_spec bi wi ai m c s1 wf1 laws (key := pos) held nfits request
    refine ⟨s2, ?_, wf2, ⟨set2, world2⟩, ?_⟩
    · subst hr
      simp [SlabProofs.get_spec, hs, allowed, al, chanReq_clone laws, hp1]
      exact h2
    · subst hr
      rw [v2, v1]
      simp only [chanReq] at al ⊢
      simp [al]
      rfl

end SshRefines

#print axioms SshRefines.channel_notice_spec
