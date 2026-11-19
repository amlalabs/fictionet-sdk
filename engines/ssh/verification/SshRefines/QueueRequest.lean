import SshRefines.ReceiveData
import SshRefines.Answer

/-! # A received channel request that waits for the application (RFC 4254 sections 4, 5.4)

`queue_channel_request_spec`: `queue_channel_request` on the channel in slot
`pos` is `SshSpec.queueChannelRequest` of the view. With no room configured
the request is refused at once (a CHANNEL_FAILURE when a reply is wanted);
otherwise it joins the channel's request queue with a notice, and a request
that finds the queue full is left (`process` waits before such a request,
`requestFull`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- The view's incoming requests of the channel in slot `pos` are its ring. -/
theorem requestsIn_held {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    (wf : Wf s) {pos : Nat} {ch : engine.Channel B}
    (held : s.channels.slots.val[pos]? = some (some ch)) :
    (view m c s).requestsIn (u32 ch.id) = (ringList ch.requests_in).map (pendingRequest m) := by
  obtain ⟨ks, hks⟩ := wf.channels
  have key : ch.id.val = pos := wf.channelKeys _ _ held
  have hs : slotItem s.channels pos = some ch := by unfold slotItem; rw [held]
  have := requestsIn_slot (m := m) hks wf.channelKeys ch.id
  rw [key, hs] at this
  exact this

/-- The view's outgoing requests of the channel in slot `pos` are its ring. -/
theorem requestsOut_held {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    (wf : Wf s) {pos : Nat} {ch : engine.Channel B}
    (held : s.channels.slots.val[pos]? = some (some ch)) :
    (view m c s).requestsOut (u32 ch.id) = (ringList ch.requests_out).map (pendingRequest m) := by
  obtain ⟨ks, hks⟩ := wf.channels
  have key : ch.id.val = pos := wf.channelKeys _ _ held
  have hs : slotItem s.channels pos = some ch := by unfold slotItem; rw [held]
  have := requestsOut_slot (m := m) hks wf.channelKeys ch.id
  rw [key, hs] at this
  exact this

/-- RFC 4254 sections 4, 5.4: `queue_channel_request` is
`SshSpec.queueChannelRequest` of the view. -/
theorem queue_channel_request_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c)
    (laws : Laws bi wi ai m c s.world)
    (ready : (ringList s.ready).length < s.ready.slots.val.length)
    (notices : (ringList s.notices).length < s.notices.slots.val.length)
    {pos : Usize} {ch : engine.Channel B} (held : s.channels.slots.val[pos.val]? = some (some ch))
    (reply : Bool) (request : types.ChanReq B) :
    ∃ s', connection.Ssh.queue_channel_request bi wi ai s pos reply request = ok s' ∧ Wf s' ∧
      Keeps s s' ∧
      view m c s' = SshSpec.queueChannelRequest c (view m c s) (channel m ch) reply
        (chanReq m request) := by
  have hs : slotItem s.channels pos.val = some ch := by unfold slotItem; rw [held]
  obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels pos
  rw [hs] at hget
  have same : back (some ch) = s.channels := by
    obtain ⟨bslots, border, blen⟩ := hback ch hs ch
    exact written_same held ⟨bslots, border, blen⟩
  have eta : ({ s with channels := s.channels } : engine.Ssh B W A N M) = s := rfl
  have mem : ch ∈ slabList s.channels := by
    obtain ⟨ks, h⟩ := wf.channels
    obtain ⟨k, hk, hk', e, x⟩ := slotItem_some h hs
    rw [slabList_of_holds h]
    exact x ▸ List.getElem_mem hk
  obtain ⟨rb, rin, rout, lb, lin⟩ := wf.channelRings ch mem
  have rin0 : Holds ch.requests_in (ringList ch.requests_in) := rin
  have inV := requestsIn_held (m := m) (c := c) wf held
  unfold connection.Ssh.queue_channel_request SshSpec.queueChannelRequest
  by_cases hz : s.settings.request_limit = 0#usize
  · have cz : c.requestLimit = 0 := by rw [ag.requestLimit, hz]; rfl
    simp only [hget, bind_ok, hz, ↓reduceIte, cz]
    cases reply
    · refine ⟨s, by simp [same], wf, Keeps.refl s, ?_⟩
      simp [SshSpec.requestReply]
    · obtain ⟨r1, hp1, hh1, hl1⟩ := push_spec s.ready _ wf.ready
        (types.Msg.ChannelFailure ch.peer) ready
      refine ⟨{ s with ready := r1 }, by
          simp [connection.request_reply, hp1, same],
        { wf with ready := ringWf_of_holds hh1,
                  caps := wf.caps.keep rfl rfl rfl rfl hl1 rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
      simp [view, ringList_of_holds hh1, msg, SshSpec.requestReply, channel]
  · have cz : c.requestLimit ≠ 0 := by
      rw [ag.requestLimit]
      intro h
      exact hz (UScalar.eq_of_val_eq (by simpa using h))
    have hlen : ch.requests_in.len.val = (ringList ch.requests_in).length := rin0.1
    simp only [cz, ↓reduceIte]
    by_cases full : ch.requests_in.len ≥ s.settings.request_limit
    · have no : ¬ ((view m c s).requestsIn (channel m ch).localId).length < c.requestLimit := by
        change ¬ ((view m c s).requestsIn (u32 ch.id)).length < c.requestLimit
        rw [inV, List.length_map, ag.requestLimit, ← hlen]
        scalar_tac
      have fullN : s.settings.request_limit.val ≤ ch.requests_in.len.val := by scalar_tac
      refine ⟨s, by simp [hget, hz, ring.Ring.impl.len, fullN, same], wf, Keeps.refl s, ?_⟩
      simp only [no, ↓reduceIte]
    · have yes : ((view m c s).requestsIn (channel m ch).localId).length < c.requestLimit := by
        change ((view m c s).requestsIn (u32 ch.id)).length < c.requestLimit
        rw [inV, List.length_map, ag.requestLimit, ← hlen]
        scalar_tac
      have room : (ringList ch.requests_in).length < ch.requests_in.slots.val.length := by
        rw [lin, ← hlen]; scalar_tac
      obtain ⟨r1, hp1, hh1, hl1⟩ := push_spec ch.requests_in _ rin0
        ({ want_reply := reply, request } : engine.PendingRequest B) room
      obtain ⟨r2, hp2, hh2, hl2⟩ := push_spec s.notices _ wf.notices
        (types.Notice.Request ch.id request) notices
      let ch1 : engine.Channel B := { ch with requests_in := r1 }
      obtain ⟨bs, bo, bl⟩ := hback ch hs ch1
      have w : Written s.channels (back (some ch1)) pos.val ch1 := ⟨bs, bo, bl⟩
      have wf1 : Wf { s with channels := back (some ch1) } := Wf.replaced (ch' := ch1) wf held rfl
        ⟨rb, ringWf_of_holds hh1, rout, lb, by rw [hl1]; exact lin⟩ w
      have put := put_channel_view_requests (m := m) (c := c) (ch' := ch1) wf held rfl w
      have outV := requestsOut_held (m := m) (c := c) wf held
      have outEq : (fun i => if i = u32 ch.id then
          (ringList ch1.requests_out).map (pendingRequest m) else (view m c s).requestsOut i) =
          (view m c s).requestsOut := by
        funext i
        by_cases e : i = u32 ch.id
        · simp only [e, ↓reduceIte, outV]; rfl
        · simp only [e, ↓reduceIte]
      have fullN : ¬ s.settings.request_limit.val ≤ ch.requests_in.len.val := by scalar_tac
      simp only [yes, ↓reduceIte]
      refine ⟨{ s with notices := r2, channels := back (some ch1) }, by
          simp [hget, hz, ring.Ring.impl.len, fullN, chanReq_clone laws, hp1, hp2, ch1],
        { wf1 with notices := ringWf_of_holds hh2,
                   caps := wf1.caps.keep rfl rfl hl2 rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
      have e : view m c { s with notices := r2, channels := back (some ch1) } =
          { view m c { s with channels := back (some ch1) } with
            notices := (ringList r2).map (notice m) } := rfl
      rw [e, put, outEq, ringList_of_holds hh1, ringList_of_holds hh2,
        show channel m ch1 = channel m ch from rfl, putChannel_held wf held]
      rw [show (channel m ch).localId = u32 ch.id from rfl]
      simp +contextual only [inV, List.map_append, List.map_cons, List.map_nil]
      rfl

end SshRefines

#print axioms SshRefines.queue_channel_request_spec
