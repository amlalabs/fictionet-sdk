import SshRefines.QueueRequest

/-! # The peer's reply to one of our channel requests (RFC 4254 sections 4, 5.4, 6.5)

`receive_request_reply_spec`: `receive_request_reply` on the channel in slot
`pos` is `SshSpec.receiveRequestReply` of the view. A reply with no request
waiting, or a success for a second program, is a protocol error. Otherwise
the oldest request leaves the queue with a result notice; an accepted request
takes effect (`apply_request_spec`), and a refused X11 request clears the
channel's X11 grant. Two notice slots are asked: the result and the terminal
notice an accepted pty-req or window-change gives. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- RFC 4254 sections 4, 5.4, 6.5: `receive_request_reply` is
`SshSpec.receiveRequestReply` of the view. -/
theorem receive_request_reply_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s)
    (laws : Laws bi wi ai m c s.world)
    (out : (ringList s.output).length + 1 < s.output.slots.val.length)
    (notices : (ringList s.notices).length + 1 < s.notices.slots.val.length)
    {pos : Usize} {ch : engine.Channel B} (held : s.channels.slots.val[pos.val]? = some (some ch))
    (accepted : Bool) :
    ∃ s', connection.Ssh.receive_request_reply bi wi ai s pos accepted = ok s' ∧ Wf s' ∧
      Keeps s s' ∧
      view m c s' = SshSpec.receiveRequestReply c (view m c s) (channel m ch) accepted := by
  have hs : slotItem s.channels pos.val = some ch := by unfold slotItem; rw [held]
  have inside : pos.val < s.channels.slots.val.length := (List.getElem?_eq_some_iff.mp held).1
  have mem : ch ∈ slabList s.channels := by
    obtain ⟨ks, h⟩ := wf.channels
    obtain ⟨k, hk, hk', e, x⟩ := slotItem_some h hs
    rw [slabList_of_holds h]
    exact x ▸ List.getElem_mem hk
  obtain ⟨rb, rin, rout, lb, lin⟩ := wf.channelRings ch mem
  have rout0 : Holds ch.requests_out (ringList ch.requests_out) := rout
  have outV := requestsOut_held (m := m) (c := c) wf held
  have inV := requestsIn_held (m := m) (c := c) wf held
  obtain ⟨dis, hdis, wdis, kdis, vdis⟩ := disconnect_spec bi wi ai m c s wf laws out (by omega)
    engine.PROTOCOL_ERROR
  rw [protocol_error] at vdis
  have hfront := front_spec ch.requests_out _ rout0
  unfold connection.Ssh.receive_request_reply SshSpec.receiveRequestReply
  rw [show (channel m ch).localId = u32 ch.id from rfl, outV]
  generalize hq : ringList ch.requests_out = queue at rout0 hfront
  cases queue with
  | nil =>
    refine ⟨dis, by simp [SlabProofs.get_spec, hs, hfront, hdis], wdis, kdis, ?_⟩
    simpa using vdis
  | cons q rest =>
  have prog := is_program_spec m q.request
  by_cases bad : accepted = true ∧ Ssh.isProgramReq (chanReq m q.request) = true ∧ ch.started = true
  · obtain ⟨b1, b2, b3⟩ := bad
    refine ⟨dis, by simp [SlabProofs.get_spec, hs, hfront, prog, b1, b2, b3, hdis], wdis, kdis, ?_⟩
    simp only [List.map_cons, pendingRequest, b1, b2, channel, b3, Bool.and_self, ↓reduceIte]
    exact vdis
  have good : (accepted && Ssh.isProgramReq (chanReq m q.request) && ch.started) = false := by
    cases accepted <;> cases h2 : Ssh.isProgramReq (chanReq m q.request) <;>
      cases h3 : ch.started <;> simp_all
  -- The request leaves the queue.
  obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels pos
  rw [hs] at hget
  obtain ⟨ro, hpop, hro, hrol⟩ := pop_spec ch.requests_out (q :: rest) rout0
  simp only [List.head?_cons, List.tail_cons] at hpop hro
  let ch1 : engine.Channel B := { ch with requests_out := ro }
  obtain ⟨bs, bo, bl⟩ := hback ch hs ch1
  have w : Written s.channels (back (some ch1)) pos.val ch1 := ⟨bs, bo, bl⟩
  have wf1 : Wf { s with channels := back (some ch1) } := Wf.replaced (ch' := ch1) wf held rfl
    ⟨rb, rin, ringWf_of_holds hro, lb, lin⟩ w
  have held1 : (back (some ch1)).slots.val[pos.val]? = some (some ch1) := by
    rw [bs, List.getElem?_set_self inside]
  have put := put_channel_view_requests (m := m) (c := c) (ch' := ch1) wf held rfl w
  have inEq : (fun i => if i = u32 ch.id then
      (ringList ch1.requests_in).map (pendingRequest m) else (view m c s).requestsIn i) =
      (view m c s).requestsIn := by
    funext i
    by_cases e : i = u32 ch.id
    · simp only [e, ↓reduceIte, inV]; rfl
    · simp only [e, ↓reduceIte]
  -- The result notice.
  have nfits : (ringList s.notices).length < s.notices.slots.val.length := by omega
  obtain ⟨r2, hp2, hh2, hl2⟩ := push_spec s.notices _ wf.notices
    (types.Notice.RequestResult ch.id q.request accepted) nfits
  let s2 : engine.Ssh B W A N M := { s with notices := r2, channels := back (some ch1) }
  have wf2 : Wf s2 :=
    { wf1 with notices := ringWf_of_holds hh2, caps := wf1.caps.keep rfl rfl hl2 rfl rfl rfl rfl rfl }
  have view2 : view m c s2 = { view m c s with
      requestsOut := fun i => if i = u32 ch.id then rest.map (pendingRequest m)
        else (view m c s).requestsOut i,
      notices := (view m c s).notices ++
        [.requestResult (u32 ch.id) (chanReq m q.request) accepted] } := by
    have e : view m c s2 = { view m c { s with channels := back (some ch1) } with
        notices := (ringList r2).map (notice m) } := rfl
    rw [e, put, inEq, ringList_of_holds hh2, ringList_of_holds hro,
      show channel m ch1 = channel m ch from rfl, putChannel_held wf held]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rfl
  have specHead : (q :: rest).map (pendingRequest m) =
      ⟨q.want_reply, chanReq m q.request⟩ :: rest.map (pendingRequest m) := rfl
  rw [specHead]
  have good2 : (accepted && Ssh.isProgramReq (chanReq m q.request) && (channel m ch).started) = false := good
  simp only [good2, Bool.false_eq_true, ↓reduceIte]
  have hs1 : slotItem (back (some ch1)) pos.val = some ch1 := by unfold slotItem; rw [held1]
  have g : accepted = true → Ssh.isProgramReq (chanReq m q.request) = true →
      ch.started = false := by
    intro ha h; simpa [ha, h] using good
  obtain ⟨want, req⟩ := q
  have applied := apply_request_spec bi wi ai m c s2 wf2 laws (key := pos) held1
    (by change (ringList r2).length < r2.slots.val.length
        rw [ringList_of_holds hh2, hl2, List.length_append]; simp; omega) req
  cases req
  case X11Req single proto cookie screen =>
    clear applied
    cases accepted
    case true =>
      -- RFC 4254 section 6.3.1: the grant set when the request was sent stays.
      refine ⟨s2, ?_, wf2, ⟨rfl, rfl⟩, ?_⟩
      · simp [SlabProofs.get_spec, hs, hfront, prog, hget, hpop, chanReq_clone laws, hp2, chanReq,
          Ssh.isProgramReq]
        rfl
      · rw [view2]
        rfl
    case false =>
      obtain ⟨back2, hget2, hback2⟩ := get_mut_spec (back (some ch1)) pos
      rw [hs1] at hget2
      dsimp only [ch1] at hget2
      let ch2 : engine.Channel B := { ch1 with x11 := none }
      obtain ⟨bs2, bo2, bl2⟩ := hback2 ch1 hs1 ch2
      have w2 : Written s2.channels (back2 (some ch2)) pos.val ch2 := ⟨bs2, bo2, bl2⟩
      have wf3 := Wf.written (s := s2) (ch' := ch2) wf2 held1 rfl rfl rfl rfl w2
      have put2 := put_channel_view (m := m) (c := c) (s := s2) (ch' := ch2) wf2 held1 rfl rfl rfl w2
      refine ⟨{ s2 with channels := back2 (some ch2) }, ?_, wf3, ⟨rfl, rfl⟩, ?_⟩
      · simp [SlabProofs.get_spec, hs, hfront, hget, hpop, chanReq_clone laws, hp2, hget2]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [put2, view2]
        simp only [chanReq, Bool.false_eq_true, ↓reduceIte]
        rfl
  all_goals
    cases accepted
    case true =>
      obtain ⟨s3, h3, wf3, set3, world3, -, -, view3⟩ := applied
      refine ⟨s3, ?_, wf3, ⟨set3, world3⟩, ?_⟩
      · simp [SlabProofs.get_spec, hs, hfront, prog, hget, hpop, chanReq_clone laws, hp2, chanReq,
          Ssh.isProgramReq]
        first
          | exact h3
          | (split
             · next h => exact absurd h (by simp [g rfl rfl])
             · exact h3)
      · rw [view3, view2]
        rfl
    case false =>
      clear applied
      refine ⟨s2, ?_, wf2, ⟨rfl, rfl⟩, ?_⟩
      · simp [SlabProofs.get_spec, hs, hfront, hget, hpop, chanReq_clone laws, hp2]
        rfl
      · rw [view2]
        rfl

end SshRefines

#print axioms SshRefines.receive_request_reply_spec
