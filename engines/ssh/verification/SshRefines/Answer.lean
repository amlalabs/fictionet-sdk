import SshRefines.Request

/-! # Answers to the peer's channel requests

`answerRequest_refines` (RFC 4254 sections 4, 5.4, 6.2-6.10): the
application answers the oldest pending request of an open channel. The
request leaves the channel's queue. It takes effect when the application
accepts it, the direction and budget rules allow it
(`SshSpec.requestAllowed`) and the account may make it
(`Config.authorizeRequest`); a pty-req or window-change then tells the
terminal service its size. CHANNEL_SUCCESS or CHANNEL_FAILURE joins the
service queue when the peer wants a reply. With no open channel or no
pending request the command is refused. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- Popping an empty ring leaves it as it is. -/
theorem pop_nil {T : Type} (r : ring.Ring T) (h : Holds r []) : ring.Ring.pop r = ok (none, r) := by
  have hl := h.1
  have hz : r.len = 0#usize := by simp at hl; scalar_tac
  unfold ring.Ring.pop
  simp only [hz, ↓reduceIte]

/-- `request_allowed ch r` is `SshSpec.requestAllowed` of the channel's view. -/
theorem request_allowed_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) (ch : engine.Channel B)
    (x : types.ChanReq B) :
    connection.Ssh.request_allowed bi wi ai s ch x =
      ok (SshSpec.requestAllowed c (channel m ch) (chanReq m x)) := by
  have sess := is_session_spec m ch.kind
  unfold connection.Ssh.request_allowed SshSpec.requestAllowed
  rw [sess]
  simp only [bind_ok, channel]
  by_cases hk : (chanType m ch.kind == .session) = true <;>
    by_cases hc : ch.closing = true <;> by_cases hr : ch.received_close = true <;>
    by_cases hl : ch.local_session = true <;> by_cases hp : c.privilegesDropped = true <;>
    cases x <;>
    simp_all [chanReq, Ssh.isProgramReq, connection.is_program, laws.privilegesDropped,
      laws.environmentAllowed]

/-- RFC 4254 sections 6.2, 6.7: a terminal dimension, characters before
pixels, unspecified when both are zero. -/
theorem dimension_spec (cells pixels : Std.U32) :
    types.dimension cells pixels =
      ok (if cells.val ≠ 0 then some (.Characters cells)
        else if pixels.val ≠ 0 then some (.Pixels pixels) else none) ∧
    (if cells.val ≠ 0 then some (types.Dimension.Characters cells)
        else if pixels.val ≠ 0 then some (.Pixels pixels) else none).map dimension =
      Ssh.terminalDimension none (u32 cells) (u32 pixels) := by
  have z : ∀ x : Std.U32, u32 x = 0 ↔ x.val = 0 := fun x => by
    constructor
    · intro h
      have := congrArg UInt32.toNat h
      simpa [u32_toNat'] using this
    · intro h
      apply UInt32.toNat_inj.mp
      simp [u32_toNat', h]
  have zz : ∀ x : Std.U32, x = 0#u32 ↔ x.val = 0 := fun x => by
    constructor
    · intro h; rw [h]; rfl
    · intro h; scalar_tac
  refine ⟨?_, ?_⟩
  · unfold types.dimension
    by_cases hc : cells.val = 0 <;> by_cases hp : pixels.val = 0 <;> simp [hc, hp, zz]
  · unfold Ssh.terminalDimension
    by_cases hc : cells.val = 0 <;> by_cases hp : pixels.val = 0 <;>
      simp [hc, hp, (z cells).not, (z pixels).not, (z cells).mpr, (z pixels).mpr, dimension]

/-- Writing the same channel twice: the second write wins. -/
theorem putChannel_putChannel (a : SshSpec.State) (x y : SshSpec.Channel)
    (e : x.localId = y.localId) :
    SshSpec.putChannel (SshSpec.putChannel a x) y = SshSpec.putChannel a y := by
  simp only [SshSpec.putChannel, List.map_map]
  congr 1
  apply List.map_congr_left
  intro old _
  by_cases h : old.localId = x.localId
  · simp [h, e]
  · have h' : ¬ old.localId = y.localId := by rw [← e]; exact h
    simp [h, h']

/-- Writing a held channel's own view over it changes nothing. -/
theorem putChannel_held {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    (wf : Wf s) {key : Nat} {ch : engine.Channel B}
    (held : s.channels.slots.val[key]? = some (some ch)) :
    SshSpec.putChannel (view m c s) (channel m ch) = view m c s := by
  have inside : key < s.channels.slots.val.length := (List.getElem?_eq_some_iff.mp held).1
  have w : Written s.channels s.channels key ch := by
    refine ⟨?_, rfl, rfl⟩
    apply List.ext_getElem?
    intro j
    by_cases e : key = j
    · subst e; rw [List.getElem?_set_self inside, held]
    · rw [List.getElem?_set_ne e]
  exact (put_channel_view (m := m) (c := c) wf held rfl rfl rfl w).symm

/-- The channel `apply_request` writes back: a program start spends the
start budget, X11 forwarding is recorded unspent, xon-xoff sets the flow
mode. -/
def applied (ch : engine.Channel B) (x : types.ChanReq B) : engine.Channel B :=
  { ch with
    started := ch.started || (match x with | .Shell | .Exec _ | .Subsystem _ => true | _ => false)
    x11_used := (match x with | .X11Req .. => false | _ => ch.x11_used)
    local_flow := (match x with | .XonXoff d => d | _ => ch.local_flow)
    x11 := (match x with | .X11Req single _ _ _ => some single | _ => ch.x11) }

/-- RFC 4254 sections 6.2-6.10: `apply_request` on the channel held at
`key` is `SshSpec.applyRequest` of the view. A pty-req or window-change
tells the terminal service its size (room from `noticeRoom`). -/
theorem apply_request_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c)
    (laws : Laws bi wi ai m c s.world) {key : Std.Usize} {ch : engine.Channel B}
    (held : s.channels.slots.val[key.val]? = some (some ch))
    (nroom : (ringList s.notices).length < c.noticeLimit) (x : types.ChanReq B) :
    ∃ s', connection.Ssh.apply_request bi wi ai s key x = ok s' ∧ Wf s' ∧
      s'.settings = s.settings ∧ s'.world = s.world ∧ s'.ready = s.ready ∧ s'.auth = s.auth ∧
      view m c s' = SshSpec.applyRequest c (view m c s) (channel m ch) (chanReq m x) := by
  have hs : slotItem s.channels key.val = some ch := by unfold slotItem; rw [held]
  obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels key
  rw [hs] at hget
  obtain ⟨bslots, border, blen⟩ := hback ch hs (applied ch x)
  have w : Written s.channels (back (some (applied ch x))) key.val (applied ch x) :=
    ⟨bslots, border, blen⟩
  have wfw := Wf.written (ch' := applied ch x) wf held rfl rfl rfl rfl w
  have put := put_channel_view (m := m) (c := c) (ch' := applied ch x) wf held rfl rfl rfl w
  have nfits : (ringList s.notices).length < s.notices.slots.val.length := by
    have := wf.caps.notices; rw [← ag.noticeLimit] at this; omega
  have clone := laws.cloneBytes
  cases x
  case PtyReq term cols rows width height modes =>
    obtain ⟨d1, d1v⟩ := dimension_spec cols width
    obtain ⟨d2, d2v⟩ := dimension_spec rows height
    obtain ⟨known, hknown, knownv⟩ := laws.terminalModes modes
    obtain ⟨r1, hpush, hheld, hlen⟩ := push_spec s.notices (ringList s.notices) wf.notices
      (types.Notice.Terminal ch.id
        (if cols.val ≠ 0 then some (.Characters cols) else if width.val ≠ 0 then some (.Pixels width)
          else none)
        (if rows.val ≠ 0 then some (.Characters rows) else if height.val ≠ 0 then
          some (.Pixels height) else none) known) nfits
    refine ⟨{ s with notices := r1, channels := back (some (applied ch (.PtyReq term cols rows
      width height modes))) }, ?_,
      { wfw with notices := ringWf_of_holds hheld,
                 caps := wf.caps.keep rfl rfl hlen rfl rfl rfl rfl rfl }, rfl, rfl, rfl, rfl, ?_⟩
    · simp only [ne_eq, ite_not] at hpush
      by_cases hst : ch.started = true <;>
        simp [hst, connection.Ssh.apply_request, connection.is_program, hget, d1, d2, hknown, hpush,
          applied]
    · have e : view m c { s with notices := r1, channels := back (some (applied ch (.PtyReq term
            cols rows width height modes))) } =
          { view m c { s with channels := back (some (applied ch (.PtyReq term cols rows width
            height modes))) } with notices := (ringList r1).map (notice m c) } := rfl
      rw [e, put, ringList_of_holds hheld]
      simp only [SshSpec.applyRequest, chanReq, List.map_append, List.map_cons, List.map_nil,
        notice, d1v, d2v, knownv]
      rfl
  case WindowChange cols rows width height =>
    obtain ⟨d1, d1v⟩ := dimension_spec cols width
    obtain ⟨d2, d2v⟩ := dimension_spec rows height
    obtain ⟨r1, hpush, hheld, hlen⟩ := push_spec s.notices (ringList s.notices) wf.notices
      (types.Notice.Terminal ch.id
        (if cols.val ≠ 0 then some (.Characters cols) else if width.val ≠ 0 then some (.Pixels width)
          else none)
        (if rows.val ≠ 0 then some (.Characters rows) else if height.val ≠ 0 then
          some (.Pixels height) else none) (alloc.vec.Vec.new types.TerminalMode)) nfits
    refine ⟨{ s with notices := r1, channels := back (some (applied ch (.WindowChange cols rows
      width height))) }, ?_,
      { wfw with notices := ringWf_of_holds hheld,
                 caps := wf.caps.keep rfl rfl hlen rfl rfl rfl rfl rfl }, rfl, rfl, rfl, rfl, ?_⟩
    · simp only [ne_eq, ite_not] at hpush
      by_cases hst : ch.started = true <;>
        simp [hst, connection.Ssh.apply_request, connection.is_program, hget, d1, d2, hpush, applied]
    · have e : view m c { s with notices := r1, channels := back (some (applied ch (.WindowChange
            cols rows width height))) } =
          { view m c { s with channels := back (some (applied ch (.WindowChange cols rows width
            height))) } with notices := (ringList r1).map (notice m c) } := rfl
      rw [e, put, ringList_of_holds hheld]
      simp only [SshSpec.applyRequest, chanReq, List.map_append, List.map_cons, List.map_nil,
        notice, d1v, d2v]
      rfl
  all_goals
    refine ⟨{ s with channels := back (some (applied ch _)) }, ?_, wfw, rfl, rfl, rfl, rfl, ?_⟩
    · by_cases hst : ch.started = true <;>
        simp [hst, connection.Ssh.apply_request, connection.is_program, hget, applied]
    · rw [put]
      simp only [SshSpec.applyRequest, chanReq, Ssh.isProgramReq]
      first
        | (rw [putChannel_putChannel]; rfl; rfl)
        | rfl

/-- RFC 4254 sections 4, 5.4, 6.2-6.10: `answerRequest` answers the oldest
pending request of an open channel, in order. -/
theorem answerRequest_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (id : Std.U32) (accepted : Bool) :
    StepRefines bi wi ai m c (.AnswerRequest id accepted) (.answerRequest (u32 id) accepted) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have chv := channel_view (m := m) (c := c) wf id
  obtain ⟨ks, hks⟩ := wf.channels
  have reqv := requestsIn_slot (m := m) hks wf.channelKeys id
  -- Every reason the spec has no step.
  have no : (s.closed = true ∨ ¬ (ringList s.ready).length < c.readyLimit ∨
      ¬ (ringList s.notices).length < c.noticeLimit ∨
      ∀ ch, slotItem s.channels id.val = some ch → ch.closing = true ∨ ringList ch.requests_in = []) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.answerRequest (u32 id) accepted) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.answerRequest (u32 id) accepted = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case answerRequest ch acc live room notices known notClosing pending =>
      simp only [SshSpec.Input.answerRequest.injEq] at hi
      obtain ⟨hid, rfl⟩ := hi
      rw [← hid, chv] at known
      obtain ⟨ch0, held, rfl⟩ := Option.map_eq_some_iff.mp known
      simp only [view] at live
      simp only [SshSpec.readyRoom, view, List.length_map] at room
      simp only [SshSpec.noticeRoom, view, List.length_map] at notices
      rcases h with h | h | h | h
      · simp_all
      · exact h room
      · exact h notices
      · rcases h ch0 held with h | h
        · simp [channel, h] at notClosing
        · apply pending
          rw [← hid]
          change requestsIn m (slabList s.channels) (u32 id) = []
          rw [reqv, held]
          simp [h]
  have room_eq := ready_room_spec bi wi ai c s wf ag
  have nroom_eq := notice_room_spec bi wi ai c s wf ag
  have opn := open_channel_spec bi wi ai s id
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_request, hc]) rfl
      (no (Or.inl hc))
  by_cases room : (ringList s.ready).length < c.readyLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_request, hc, room_eq, room])
      rfl (no (Or.inr (Or.inl room)))
  by_cases nroom : (ringList s.notices).length < c.noticeLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_request, hc, room_eq, room,
      nroom_eq, nroom]) rfl (no (Or.inr (Or.inr (Or.inl nroom))))
  generalize hs : slotItem s.channels id.val = item at opn no chv reqv
  cases item with
  | none =>
    simp only at opn
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_request, hc, room_eq, room,
      nroom_eq, nroom, opn]) rfl (no (Or.inr (Or.inr (Or.inr fun _ e => by cases e))))
  | some ch =>
  simp only at opn
  cases hclosing : ch.closing
  case true =>
    simp only [hclosing, ↓reduceIte] at opn
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_request, hc, room_eq, room,
      nroom_eq, nroom, opn]) rfl
      (no (Or.inr (Or.inr (Or.inr fun ch' e => by cases e; exact Or.inl hclosing))))
  simp only [hclosing, Bool.false_eq_true, ↓reduceIte] at opn
  have held : s.channels.slots.val[id.val]? = some (some ch) := by
    unfold slotItem at hs; split at hs <;> simp_all
  have inside : id.val < s.channels.slots.val.length := (List.getElem?_eq_some_iff.mp held).1
  obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels (UScalar.cast .Usize id)
  rw [cast_usize_val, hs] at hget
  have mem : ch ∈ slabList s.channels := by
    obtain ⟨k, hk, hk', e, x⟩ := slotItem_some hks hs
    rw [slabList_of_holds hks]
    exact x ▸ List.getElem_mem hk
  obtain ⟨rb, rin, rout, lb, lin⟩ := wf.channelRings ch mem
  have key : ch.id.val = id.val := wf.channelKeys _ _ held
  have chId : (channel m ch).localId = u32 id := by
    apply UInt32.toNat_inj.mp
    simp only [channel, u32_toNat', key]
  have rin0 : Holds ch.requests_in (ringList ch.requests_in) := rin
  have reqv0 : requestsIn m (slabList s.channels) (u32 id) =
      (ringList ch.requests_in).map (pendingRequest m) := by rw [reqv]; rfl
  generalize hq : ringList ch.requests_in = queue at rin0 reqv0
  cases queue with
  | nil =>
    -- No pending request: the channel is written back unchanged.
    have pop := pop_nil ch.requests_in rin0
    have seta : ({ s with closed := false } : engine.Ssh B W A N M) = s := by cases s; simp_all
    obtain ⟨bs, bo, bl⟩ := hback ch (by rw [cast_usize_val]; exact hs) ch
    rw [cast_usize_val] at bs
    have same := written_same held ⟨bs, bo, bl⟩
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_request, hc, room_eq, room,
      nroom_eq, nroom, opn, hget, pop, same, seta]) rfl
      (no (Or.inr (Or.inr (Or.inr fun ch' e => by cases e; exact Or.inr hq))))
  | cons q rest =>
  obtain ⟨ri, hpop, hri, hril⟩ := pop_spec ch.requests_in (q :: rest) rin0
  simp only [List.head?_cons, List.tail_cons] at hpop hri
  let ch1 : engine.Channel B := { ch with requests_in := ri }
  obtain ⟨bs, bo, bl⟩ := hback ch (by rw [cast_usize_val]; exact hs) ch1
  rw [cast_usize_val] at bs
  have w : Written s.channels (back (some ch1)) id.val ch1 := ⟨bs, bo, bl⟩
  let s1 : engine.Ssh B W A N M := { s with channels := back (some ch1) }
  have wf1 : Wf s1 := Wf.replaced (ch' := ch1) wf held rfl
    ⟨rb, ringWf_of_holds hri, rout, lb, by rw [hril]; exact lin⟩ w
  have held1 : s1.channels.slots.val[(UScalar.cast .Usize id : Std.Usize).val]? =
      some (some ch1) := by
    rw [cast_usize_val]; change (back (some ch1)).slots.val[id.val]? = _
    rw [bs, List.getElem?_set_self inside]
  -- The view after the request leaves the queue.
  have put := put_channel_view_requests (m := m) (c := c) (ch' := ch1) wf held rfl w
  have reqOut : (view m c s).requestsOut (u32 ch.id) =
      (ringList ch.requests_out).map (pendingRequest m) := by
    have := requestsOut_slot (m := m) hks wf.channelKeys ch.id
    rw [key, hs] at this
    exact this
  have outEq : (fun i => if i = u32 ch.id then
      (ringList ch1.requests_out).map (pendingRequest m) else (view m c s).requestsOut i) =
      (view m c s).requestsOut := by
    funext i
    by_cases e : i = u32 ch.id
    · simp only [e, ↓reduceIte, reqOut]; rfl
    · simp only [e, ↓reduceIte]
  have view1 : view m c s1 = { view m c s with requestsIn := fun i =>
      if i = (channel m ch).localId then rest.map (pendingRequest m) else (view m c s).requestsIn i } := by
    change view m c { s with channels := back (some ch1) } = _
    rw [put, outEq, ringList_of_holds hri]
    rw [show channel m ch1 = channel m ch from rfl, putChannel_held wf held]
    rfl
  -- The checks and the effect.
  have allowedEq : connection.Ssh.request_allowed_at bi wi ai s1 (UScalar.cast .Usize id) q.request =
      ok (SshSpec.requestAllowed c (channel m ch) (chanReq m q.request)) := by
    have hs1 : slotItem s1.channels (UScalar.cast .Usize id : Std.Usize).val = some ch1 := by
      unfold slotItem; rw [held1]
    simp only [connection.Ssh.request_allowed_at, SlabProofs.get_spec, hs1, bind_ok]
    exact request_allowed_spec bi wi ai m c s1 laws ch1 q.request
  have authEq := laws.authorizeRequest s.auth.user q.request
  obtain ⟨s2, happ, wf2, set2, world2, ready2, auth2, view2⟩ :=
    apply_request_spec bi wi ai m c s1 wf1 ag laws held1 nroom q.request
  generalize hal : SshSpec.requestAllowed c (channel m ch) (chanReq m q.request) = al at allowedEq
  generalize hau : c.authorizeRequest (m.bytes s.auth.user) (chanReq m q.request) = au at authEq
  have rfits : (ringList s.ready).length < s.ready.slots.val.length := by
    have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
  obtain ⟨rF, hpF, hhF, hlF⟩ := push_spec s.ready (ringList s.ready) wf.ready
    (types.Msg.ChannelFailure ch.peer) rfits
  obtain ⟨rS, hpS, hhS, hlS⟩ := push_spec s.ready (ringList s.ready) wf.ready
    (types.Msg.ChannelSuccess ch.peer) rfits
  have pre : step.Ssh.step bi wi ai s (.AnswerRequest id accepted) =
      (do
        let s3 ← if (accepted && al && au) then
            connection.Ssh.apply_request bi wi ai s1 (UScalar.cast .Usize id) q.request
          else ok s1
        if q.want_reply then
          if (accepted && al && au) then
            let (_, r) ← ring.Ring.push s3.ready (types.Msg.ChannelSuccess ch.peer)
            ok (some step.Observation.None, { s3 with ready := r })
          else
            let (_, r) ← ring.Ring.push s3.ready (types.Msg.ChannelFailure ch.peer)
            ok (some step.Observation.None, { s3 with ready := r })
        else ok (some step.Observation.None, s3)) := by
    cases accepted <;> cases al <;> cases au <;> cases hw : q.want_reply <;>
      simp only [step.Ssh.step, step.Ssh.on_answer_request, eq_false hc, ↓reduceIte] <;>
      simp [room_eq, room, nroom_eq, nroom, opn,
        hget, hpop, allowedEq, authEq, s1, ch1, hw, happ, ready2, hpF, hpS]
  -- The spec's step.
  have known : SshSpec.channel (view m c s) (channel m ch).localId = some (channel m ch) := by
    rw [chId, chv]; rfl
  have pending : (view m c s).requestsIn (channel m ch).localId =
      pendingRequest m q :: rest.map (pendingRequest m) := by
    rw [chId]; change requestsIn m (slabList s.channels) (u32 id) = _
    exact reqv0
  have stepped := SshSpec.EngineStep.answerRequest (view m c s) (channel m ch) accepted
    (by simpa [view] using hc) (by simpa [SshSpec.readyRoom, view] using room)
    (by simpa [SshSpec.noticeRoom, view] using nroom) known hclosing (by rw [pending]; simp)
  rw [chId] at stepped
  have target := SshSpec.Transition.step _ _ _ valid stepped
  simp only [SshSpec.observe] at target
  let s4 : SshSpec.State := { view m c s with requestsIn := fun i =>
    if i = (channel m ch).localId then rest.map (pendingRequest m) else (view m c s).requestsIn i }
  have spec : SshSpec.answerRequest c (view m c s) (channel m ch) accepted =
      let s5 := if (accepted && al && au) then
        SshSpec.applyRequest c s4 (channel m ch) (chanReq m q.request) else s4
      let reply := SshSpec.requestReply (u32 ch.peer) q.want_reply (accepted && al && au)
      { s5 with ready := s5.ready ++ reply } := by
    unfold SshSpec.answerRequest
    rw [pending]
    simp only [pendingRequest, ← hal, ← hau]
    rfl
  have hvr : (view m c s).ready = (ringList s.ready).map (msg m) := rfl
  -- The four ways out: effect or not, reply or not.
  cases hok : (accepted && al && au)
  · cases hw : q.want_reply
    · refine taken (s' := s1) (obs := .None) r
        (by rw [pre]; simp [hok, hw]) wf1 rfl rfl ?_
      rw [view1]
      rw [spec, hok, hw] at target
      simpa [observation, SshSpec.requestReply, s4, hvr] using target
    · refine taken (s' := { s1 with ready := rF }) (obs := .None) r
        (by rw [pre]; simp [hok, hw, s1, hpF])
        { wf1 with ready := ringWf_of_holds hhF,
                   caps := wf.caps.keep rfl rfl rfl rfl hlF rfl rfl rfl } rfl rfl ?_
      have e : view m c { s1 with ready := rF } =
          { view m c s1 with ready := (ringList rF).map (msg m) } := rfl
      rw [e, view1, ringList_of_holds hhF]
      rw [spec, hok, hw] at target
      simpa [observation, SshSpec.requestReply, msg, s4, hvr] using target
  · cases hw : q.want_reply
    · refine taken (s' := s2) (obs := .None) r
        (by rw [pre]; simp [hok, hw, happ]) wf2 set2 world2 ?_
      have fin : view m c s2 = SshSpec.answerRequest c (view m c s) (channel m ch) accepted := by
        rw [spec, hok, hw, view2, view1]
        simp only [SshSpec.requestReply, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rfl
      rw [fin]
      exact target
    · refine taken (s' := { s2 with ready := rS }) (obs := .None) r
        (by rw [pre]; simp [hok, hw, happ, ready2, s1, hpS])
        { wf2 with ready := ringWf_of_holds hhS,
                   caps := wf2.caps.keep rfl rfl rfl rfl (by rw [hlS, ready2]) rfl rfl rfl } set2 world2 ?_
      have e : view m c { s2 with ready := rS } =
          { view m c s2 with ready := (ringList rS).map (msg m) } := rfl
      have keep : ∀ x, (SshSpec.applyRequest c s4 (channel m ch) x).ready = s4.ready := fun x => by
        cases x <;> rfl
      have fin : view m c { s2 with ready := rS } =
          SshSpec.answerRequest c (view m c s) (channel m ch) accepted := by
        rw [spec, hok, hw, e, view2, view1, ringList_of_holds hhS]
        simp only [SshSpec.requestReply, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
          keep, msg]
        rfl
      rw [fin]
      exact target

end SshRefines

#print axioms SshRefines.answerRequest_refines
