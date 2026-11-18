import SshRefines.Open
import SshRefines.Kex

/-! # Channel requests from the application

`channelRequest_refines` (RFC 4254 sections 5.4, 6.2-6.10): the application
sends a channel request on a confirmed session channel open both ways, in
the direction RFC 4254 assigns to it, with want-reply false for a
notification and true for a program start. CHANNEL_REQUEST joins the service
queue. An X11 request (section 6.3.1) carries a fresh fake cookie of the
next draw, and the X11 service is told the mapping from fake to real
cookie. Otherwise the command is refused. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

theorem is_notice_spec (m : Model B N M A) (x : types.ChanReq B) :
    connection.is_notice x = ok (SshSpec.isNotice (chanReq m x)) := by
  cases x <;> rfl

theorem is_program_spec (m : Model B N M A) (x : types.ChanReq B) :
    connection.is_program x = ok (Ssh.isProgramReq (chanReq m x)) := by
  cases x <;> rfl

theorem is_session_spec (m : Model B N M A) (k : types.ChanType B) :
    connection.is_session k = ok (chanType m k == .session) := by
  cases k <;> simp [connection.is_session, chanType]

/-- RFC 4254 sections 6.2-6.10: the direction rule of
`SshSpec.outgoingRequestAllowed`. -/
def outgoingDirection (localSession : Bool) : Ssh.ChanReq → Bool
  | .ptyReq .. | .x11Req .. | .env .. | .shell | .exec .. | .subsystem .. |
      .windowChange .. | .signal .. => localSession
  | .xonXoff .. => !localSession
  | .exitStatus .. | .exitSignal .. | .other .. => false

theorem outgoing_request_allowed_spec (m : Model B N M A) (ls : Bool) (x : types.ChanReq B) :
    step.outgoing_request_allowed ls x = ok (outgoingDirection ls (chanReq m x)) := by
  cases x <;> simp [step.outgoing_request_allowed, outgoingDirection, chanReq]

theorem outgoingRequestAllowed_eq (ch : SshSpec.Channel) (r : Ssh.ChanReq) :
    SshSpec.outgoingRequestAllowed ch r =
      (ch.kind == .session && !ch.closing && !ch.receivedClose &&
        outgoingDirection ch.localSession r) := by
  cases r <;> rfl

/-- `request_peer pos r`: the peer number of the channel at `pos` when this
side may send it `r`. -/
theorem request_peer_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (s : engine.Ssh B W A N M) (pos : Std.Usize)
    (x : types.ChanReq B) :
    step.Ssh.request_peer bi wi ai s pos x = ok (match slotItem s.channels pos.val with
      | some ch => if (SshSpec.outgoingRequestAllowed (channel m ch) (chanReq m x) && ch.confirmed)
          then some ch.peer else none
      | none => none) := by
  have get := SlabProofs.get_spec s.channels pos
  generalize slotItem s.channels pos.val = item at get
  simp only [step.Ssh.request_peer, get, bind_ok]
  cases item with
  | none => rfl
  | some ch =>
    simp only [is_session_spec m, outgoing_request_allowed_spec m, bind_ok,
      outgoingRequestAllowed_eq, channel]
    cases (chanType m ch.kind == .session) <;> cases ch.closing <;> cases ch.received_close <;>
      cases ch.confirmed <;> cases outgoingDirection ch.local_session (chanReq m x) <;> rfl

/-- The request the engine sends: an X11 request carries the fake cookie. -/
def requestValue (x : types.ChanReq B) (fake : B) : types.ChanReq B :=
  match x with
  | .X11Req single protocol _ screen => .X11Req single protocol fake screen
  | other => other

/-- An X11 request (RFC 4254 section 6.3.1): the only request that draws. -/
def IsX11 (x : types.ChanReq B) : Prop :=
  ∃ single protocol cookie screen, x = .X11Req single protocol cookie screen

theorem requestValue_view (m : Model B N M A) (c : SshSpec.Config) (a : SshSpec.State)
    (x : types.ChanReq B) (fake : B)
    (hf : IsX11 x → m.bytes fake = c.crypto.fakeX11Cookie c.connection a.randomIndex) :
    chanReq m (requestValue x fake) = SshSpec.localRequestValue c a (chanReq m x) := by
  cases x <;> simp [requestValue, chanReq, SshSpec.localRequestValue]
  exact hf ⟨_, _, _, _, rfl⟩

/-- RFC 4254 sections 5.4, 6.2-6.10: `channelRequest` queues CHANNEL_REQUEST
for the peer; an X11 request also tells the X11 service its cookies. -/
theorem channelRequest_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (id : Std.U32) (reply : Bool)
    (request : types.ChanReq B)
    (draw : IsX11 request → DrawFits a)
    (cookieFits : IsX11 request → Fits (c.crypto.fakeX11Cookie c.connection a.randomIndex)) :
    StepRefines bi wi ai m c (.ChannelRequest id reply request)
      (.channelRequest (u32 id) reply (chanReq m request)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have chv := channel_view (m := m) (c := c) wf id
  -- The world is asked for a fake cookie only for an X11 request; any other
  -- request carries no cookie, so `fake` is then an unused placeholder.
  obtain ⟨fake, hfake, hfv⟩ : ∃ fake : B,
      (IsX11 request → wi.fake_x11_cookie s.world s.random_index = ok fake) ∧
      (IsX11 request → m.bytes fake = c.crypto.fakeX11Cookie c.connection s.random_index.val) := by
    by_cases x : IsX11 request
    · obtain ⟨b, hb, hbv⟩ := laws.fakeX11Cookie s.random_index (by simpa [view] using cookieFits x)
      exact ⟨b, fun _ => hb, fun _ => hbv⟩
    · obtain ⟨e, _, _⟩ := laws.empty
      exact ⟨e, fun h => absurd h x, fun h => absurd h x⟩
  have value := requestValue_view m c (view m c s) request fake (by simpa [view] using hfv)
  -- Every reason the spec has no step.
  have no : (s.closed = true ∨ ¬ (ringList s.ready).length < c.readyLimit ∨
      ¬ (ringList s.notices).length < c.noticeLimit ∨
      (SshSpec.isNotice (chanReq m request) = true ∧ reply = true) ∨
      (Ssh.isProgramReq (chanReq m request) = true ∧ reply = false) ∨
      ∀ ch, slotItem s.channels id.val = some ch →
        (SshSpec.outgoingRequestAllowed (channel m ch) (chanReq m request) && ch.confirmed) = false ∨
        (c.codec.messageSendValid (msg m (types.Msg.ChannelRequest ch.peer reply
            (requestValue request fake))) &&
          c.codec.sendFits (view m c s).sendMaterial
            (msg m (types.Msg.ChannelRequest ch.peer reply (requestValue request fake)))) = false) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s)
        (.channelRequest (u32 id) reply (chanReq m request)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.channelRequest (u32 id) reply (chanReq m request) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case channelRequest ch rep req live room notices known allowed confirmed noReply startReply
        sendValid fits =>
      simp only [SshSpec.Input.channelRequest.injEq] at hi
      obtain ⟨hid, rfl, rfl⟩ := hi
      rw [← hid, chv] at known
      obtain ⟨ch0, held, rfl⟩ := Option.map_eq_some_iff.mp known
      simp only [view] at live
      simp only [SshSpec.readyRoom, view, List.length_map] at room
      simp only [SshSpec.noticeRoom, view, List.length_map] at notices
      simp only [msg, value] at h
      rcases h with h | h | h | h | h | h
      · simp_all
      · exact h room
      · exact h notices
      · exact absurd (noReply h.1) (by simp [h.2])
      · exact absurd (startReply h.1) (by simp [h.2])
      · rcases h ch0 held with h | h
        · simp [allowed, show ch0.confirmed = true from confirmed] at h
        · simp only [channel] at sendValid fits
          simp [sendValid, fits] at h
  have room_eq := ready_room_spec bi wi ai c s wf ag
  have nroom_eq := notice_room_spec bi wi ai c s wf ag
  have find := find_channel_eq bi wi ai s id
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_channel_request, hc]) rfl
      (no (Or.inl hc))
  by_cases room : (ringList s.ready).length < c.readyLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_channel_request, hc, room_eq,
      room]) rfl (no (Or.inr (Or.inl room)))
  by_cases nroom : (ringList s.notices).length < c.noticeLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_channel_request, hc, room_eq,
      room, nroom_eq, nroom]) rfl (no (Or.inr (Or.inr (Or.inl nroom))))
  have peerOf := request_peer_spec bi wi ai m s (UScalar.cast .Usize id) request
  rw [cast_usize_val] at peerOf
  generalize hs : slotItem s.channels id.val = item at find no chv peerOf
  cases item with
  | none =>
    simp only at find
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_channel_request, hc, room_eq, room,
      nroom_eq, nroom, find]) rfl
      (no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ e => by cases e))))))
  | some ch =>
    simp only at find peerOf
    have isN := is_notice_spec m request
    have isP := is_program_spec m request
    cases hok : (SshSpec.outgoingRequestAllowed (channel m ch) (chanReq m request) && ch.confirmed)
    case false =>
      rw [hok] at peerOf
      exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_channel_request, hc, room_eq, room,
        nroom_eq, nroom, find, peerOf]) rfl
        (no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun ch' e => by cases e; exact Or.inl hok))))))
    simp only [hok, ↓reduceIte] at peerOf
    by_cases nr : SshSpec.isNotice (chanReq m request) = true ∧ reply = true
    · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_channel_request, hc, room_eq, room,
        nroom_eq, nroom, find, peerOf, isN, nr.1, nr.2]) rfl
        (no (Or.inr (Or.inr (Or.inr (Or.inl nr)))))
    by_cases pr : Ssh.isProgramReq (chanReq m request) = true ∧ reply = false
    · have notN : SshSpec.isNotice (chanReq m request) = false := by
        cases request <;> simp_all [chanReq, Ssh.isProgramReq, SshSpec.isNotice]
      exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_channel_request, hc, room_eq, room,
        nroom_eq, nroom, find, peerOf, isN, notN, isP, pr.1, pr.2]) rfl
        (no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl pr))))))
    have sd := sendable_spec bi wi ai m c s laws
      (types.Msg.ChannelRequest ch.peer reply (requestValue request fake))
    have pre : step.Ssh.on_channel_request bi wi ai s id reply request =
        (do
          let b ← step.Ssh.sendable bi wi ai s
            (types.Msg.ChannelRequest ch.peer reply (requestValue request fake))
          if b then
            let (_, r) ← ring.Ring.push s.ready
              (types.Msg.ChannelRequest ch.peer reply (requestValue request fake))
            match request with
            | .X11Req _ protocol real _ =>
              let i ← s.random_index + 1#u64
              let (_, r1) ← ring.Ring.push s.notices (types.Notice.X11Cookie id protocol fake real)
              ok (step.Observation.None, { s with random_index := i, ready := r, notices := r1 })
            | _ => ok (step.Observation.None, { s with ready := r })
          else ok (step.Observation.Refused, s)) := by
      have clone := laws.cloneBytes
      have hN : SshSpec.isNotice (chanReq m request) = true → reply = false := fun h => by
        cases reply <;> simp_all
      have hP : Ssh.isProgramReq (chanReq m request) = true → reply = true := fun h => by
        cases reply <;> simp_all
      have hc' : s.closed = false := by simpa using hc
      cases request <;> cases reply <;> (try have hfake := hfake ⟨_, _, _, _, rfl⟩) <;>
        (try simp only [chanReq, SshSpec.isNotice, Ssh.isProgramReq, Bool.false_eq_true,
          Bool.true_eq_false, imp_false, not_true_eq_false, forall_const] at hN hP) <;>
        simp [step.Ssh.on_channel_request, hc', room_eq, room, nroom_eq, nroom, find, peerOf, isN,
          isP, requestValue, chanReq, SshSpec.isNotice, Ssh.isProgramReq, hfake, clone]
    cases hsd : (c.codec.messageSendValid (msg m (types.Msg.ChannelRequest ch.peer reply
        (requestValue request fake))) &&
      c.codec.sendFits (view m c s).sendMaterial
        (msg m (types.Msg.ChannelRequest ch.peer reply (requestValue request fake))))
    case false =>
      rw [hsd] at sd
      exact refused valid r (by
        simp only [step.Ssh.step]; rw [pre, sd]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl) rfl
        (no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun ch' e => by
          cases e; exact Or.inr hsd))))))
    have sdT := sd
    rw [hsd] at sdT
    have fits : (ringList s.ready).length < s.ready.slots.val.length := by
      have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
    obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.ready (ringList s.ready) wf.ready
      (types.Msg.ChannelRequest ch.peer reply (requestValue request fake)) fits
    have chId : (channel m ch).localId = u32 id := by
      have held : s.channels.slots.val[id.val]? = some (some ch) := by
        clear pre no sd sdT value
        unfold slotItem at hs; split at hs <;> simp_all
      have key := wf.channelKeys _ _ held
      apply UInt32.toNat_inj.mp
      simp only [channel, u32_toNat', key]
    have known : SshSpec.channel (view m c s) (channel m ch).localId = some (channel m ch) := by
      rw [chId, chv]; rfl
    obtain ⟨allowed, confirmed⟩ := Bool.and_eq_true_iff.mp hok
    obtain ⟨sendValid, sendFits⟩ := Bool.and_eq_true_iff.mp hsd
    simp only [msg, value] at sendValid sendFits
    have stepped := SshSpec.EngineStep.channelRequest (view m c s) (channel m ch) reply
      (chanReq m request) (by simpa [view] using hc) (by simpa [SshSpec.readyRoom, view] using room)
      (by simpa [SshSpec.noticeRoom, view] using nroom) known allowed confirmed
      (fun n => by cases reply; rfl; exact absurd ⟨n, rfl⟩ nr)
      (fun p => by cases reply; exact absurd ⟨p, rfl⟩ pr; rfl)
      sendValid sendFits
    rw [chId] at stepped
    have target := SshSpec.Transition.step _ _ _ valid stepped
    simp only [SshSpec.observe] at target
    by_cases x11 : IsX11 request
    · have x := x11
      obtain ⟨single, protocol, cookie, screen, rfl⟩ := x
      have hfv := hfv x11
      have nfits : (ringList s.notices).length < s.notices.slots.val.length := by
        have := wf.caps.notices; rw [← ag.noticeLimit] at this; omega
      obtain ⟨r1, hpush1, hheld1, hlen1⟩ := push_spec s.notices (ringList s.notices) wf.notices
        (types.Notice.X11Cookie id protocol fake cookie) nfits
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.random_index) (y := 1#u64)
        (by have : (view m c s).randomIndex + 1 < 2 ^ 64 := draw x11
            simp only [view] at this
            scalar_tac))
      refine taken (s' := { s with random_index := i, ready := r', notices := r1 }) (obs := .None) r
        (by simp only [step.Ssh.step]; rw [pre, sdT]; simp [hpush, hi, hpush1])
        { wf with ready := ringWf_of_holds hheld, notices := ringWf_of_holds hheld1,
                  caps := wf.caps.keep rfl rfl hlen1 rfl hlen rfl rfl rfl } rfl rfl ?_
      have after : view m c { s with random_index := i, ready := r', notices := r1 } =
          SshSpec.localRequest c (view m c s) (channel m ch) reply
            (chanReq m (.X11Req single protocol cookie screen)) := by
        have e : view m c { s with random_index := i, ready := r', notices := r1 } =
            { view m c s with
              randomIndex := i.val
              ready := (ringList r').map (msg m)
              notices := (ringList r1).map (notice m c) } := rfl
        rw [e, ringList_of_holds hheld, ringList_of_holds hheld1]
        simp only [SshSpec.localRequest, List.map_append, List.map_cons, List.map_nil, msg,
          chanReq, notice, chId, hiv]
        simp [view, hfv, requestValue, channel, SshSpec.localRequestValue]
      rw [after]
      simpa [observation] using target
    · have notX : ∀ single protocol cookie screen,
          request ≠ .X11Req single protocol cookie screen := fun a b c d e => x11 ⟨a, b, c, d, e⟩
      refine taken (s' := { s with ready := r' }) (obs := .None) r
        (by cases request <;> first
          | exact absurd rfl (notX _ _ _ _)
          | (simp only [step.Ssh.step]; rw [pre, sdT]; simp [hpush]))
        { wf with ready := ringWf_of_holds hheld,
                  caps := wf.caps.keep rfl rfl rfl rfl hlen rfl rfl rfl } rfl rfl ?_
      have after : view m c { s with ready := r' } =
          SshSpec.localRequest c (view m c s) (channel m ch) reply (chanReq m request) := by
        have e : view m c { s with ready := r' } =
            { view m c s with ready := (ringList r').map (msg m) } := rfl
        rw [e, ringList_of_holds hheld]
        simp only [List.map_append, List.map_cons, List.map_nil, msg, value]
        cases request <;> first
          | exact absurd rfl (notX _ _ _ _)
          | rfl
      rw [after]
      simpa [observation] using target

end SshRefines

#print axioms SshRefines.channelRequest_refines
