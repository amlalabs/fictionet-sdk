import SshRefines.Receive

/-! # The receive step (RFC 4253 sections 6.4, 7.1, 7.3, 11)

`receive_message_spec`: the dispatch of one received message
(`SshSpec.Received.dispatch`): DISCONNECT stops, IGNORE and UNIMPLEMENTED
do nothing, an always-display DEBUG becomes a notice of the world's
filtered text, the three exchange messages go to their handlers, and every
other message waits in the inbox. `receive_spec`: the sequence number
advances (modulo 2^32) and the packet after a wrong guess is skipped.
`receive_refines`, both sides: the Rust takes the input exactly when
`EngineStep.receive` is enabled.

Machine limits (owner decision 1), on the spec state and asked only where
the Rust computes with them (`ReceiveFits`): the draw of a new exchange,
the receive epoch of a taken NEWKEYS, and the answer to a KEXDH_INIT
(`Dh.AnswerFits`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- The message dispatch of `SshSpec.receive` once the sequence number has
advanced and no guessed packet is skipped. -/
def dispatch (c : SshSpec.Config) (s : SshSpec.State) (seq : UInt32) (p : SshSpec.Received) :
    SshSpec.State :=
  match p.message with
  | .disconnect reason _ _ => SshSpec.stop s reason
  | .ignore _ | .unimplemented _ => s
  | .debug always text _ =>
      if always then { s with notices := s.notices ++ [.display (c.codec.filterDisplay text)] }
      else s
  | .kexinit k => SshSpec.receiveKexinit c s k p.payload
  | .kexdhInit e => SshSpec.receiveDh c s e
  | .newkeys => SshSpec.receiveNewkeys s
  | _ => { s with inbox := s.inbox ++ [⟨p, seq, SshSpec.mayReceiveService s⟩] }

theorem receive_dispatch (c : SshSpec.Config) (s : SshSpec.State) (p : SshSpec.Received) :
    SshSpec.receive c s p =
      match s.exchange with
      | some x => if x.skipNext then
          { s with receiveSequence := s.receiveSequence + 1,
                   exchange := some { x with skipNext := false } }
          else dispatch c { s with receiveSequence := s.receiveSequence + 1 } s.receiveSequence p
      | none => dispatch c { s with receiveSequence := s.receiveSequence + 1 } s.receiveSequence p := by
  rfl

theorem may_receive_service_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) :
    engine.Ssh.may_receive_service bi wi ai s = ok (SshSpec.mayReceiveService (view m c s)) := by
  unfold engine.Ssh.may_receive_service SshSpec.mayReceiveService
  cases hm : s.receive_material with
  | none => simp [view, hm, core.option.Option.is_none]
  | some x =>
    cases hx : s.exchange with
    | none => simp [view, hm, hx, core.option.Option.is_none]
    | some y =>
      cases hp : y.peer <;> cases hn : y.received_newkeys <;>
        simp [view, hm, hx, hp, hn, exchange, core.option.Option.is_none]

/-- A message waits in the inbox, with whether service traffic was allowed. -/
theorem queue_inbound_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s)
    (room : (ringList s.inbox).length < s.inbox.slots.val.length)
    (x : types.Msg B N) (payload : B) (seq : Std.U32) :
    ∃ s', engine.Ssh.queue_inbound bi wi ai s x payload seq = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = { view m c s with inbox := (view m c s).inbox ++
        [⟨⟨msg m x, m.bytes payload⟩, u32 seq, SshSpec.mayReceiveService (view m c s)⟩] } := by
  obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.inbox _ wf.inbox
    ({ message := x, payload, sequence := seq,
       service_allowed := SshSpec.mayReceiveService (view m c s) } : engine.Inbound B N) room
  refine ⟨{ s with inbox := r' }, ?_,
    { wf with inbox := ringWf_of_holds hheld,
              caps := wf.caps.keep rfl rfl rfl rfl rfl hlen rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
  · simp [engine.Ssh.queue_inbound, may_receive_service_spec bi wi ai m c s, hpush]
  · simp [view, ringList_of_holds hheld, inbound]

/-- What `receive_message` reads and uses beyond the dispatch: room for a
disconnect, a notice and an inbox entry, and the room and machine limits of
the three exchange handlers. -/
structure DispatchRoom (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (m : Model B N M A) (c : SshSpec.Config) (s : engine.Ssh B W A N M) (x : types.Msg B N) :
    Prop where
  output : (ringList s.output).length + 1 < s.output.slots.val.length
  notices : (ringList s.notices).length < s.notices.slots.val.length
  inbox : (ringList s.inbox).length < s.inbox.slots.val.length
  display : ∀ text lang, x = .Debug true text lang → Fits (c.codec.filterDisplay (m.bytes text))
  fresh : ∀ k, x = .Kexinit k → s.exchange = none → DrawFits (view m c s) ∧
    (ringList s.transport_ready).length < s.transport_ready.slots.val.length
  dhRoom : ∀ e, x = .KexdhInit e → ∀ y n v, Dh.Answers (view m c s) y n v →
    (ringList s.transport_ready).length + 2 ≤ s.transport_ready.slots.val.length
  dhFits : ∀ e, x = .KexdhInit e → Dh.AnswerFits c (view m c s) (m.num e)
  epoch : x = .Newkeys → ∀ y keys, (view m c s).exchange = some y → y.material = some keys →
    y.receivedNewkeys = false → y.replySent = true → (view m c s).receiveEpoch + 1 < 2 ^ 64

/-- One received message, dispatched as `SshSpec.receive` dispatches it. -/
theorem receive_message_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (x : types.Msg B N) (payload : B) (seq : Std.U32) (room : DispatchRoom bi wi ai m c s x) :
    ∃ s', engine.Ssh.receive_message bi wi ai s x payload seq = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = dispatch c (view m c s) (u32 seq) ⟨msg m x, m.bytes payload⟩ := by
  have queue := queue_inbound_spec bi wi ai m c s wf room.inbox x payload seq
  cases x
  case Disconnect reason desc lang =>
    obtain ⟨s', h, w, k, v⟩ := stop_spec bi wi ai m c s wf (by have := room.output; omega)
      room.notices reason
    exact ⟨s', by simpa [engine.Ssh.receive_message] using h, w, k, by rw [v]; rfl⟩
  case Ignore => exact ⟨s, rfl, wf, Keeps.refl s, rfl⟩
  case Unimplemented => exact ⟨s, rfl, wf, Keeps.refl s, rfl⟩
  case Debug always text lang =>
    cases always
    · exact ⟨s, rfl, wf, Keeps.refl s, rfl⟩
    · obtain ⟨t, ht, htv⟩ := laws.filterDisplay text (room.display text lang rfl)
      obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.notices _ wf.notices
        (types.Notice.Display t) room.notices
      refine ⟨{ s with notices := r' }, ?_,
        { wf with notices := ringWf_of_holds hheld,
                  caps := wf.caps.keep rfl rfl hlen rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
      · simp [engine.Ssh.receive_message, ht, hpush]
      · simp [dispatch, view, ringList_of_holds hheld, notice, htv, msg]
  case Kexinit k =>
    obtain ⟨s', h, w, kk, v⟩ := receive_kexinit_spec bi wi ai m c s wf laws room.output
      room.notices (room.fresh k rfl) k payload
    exact ⟨s', h, w, kk, by rw [v]; rfl⟩
  case KexdhInit e =>
    obtain ⟨s', h, w, kk, v⟩ := receive_dh_spec bi wi ai m c s wf laws e room.output
      room.notices (room.dhRoom e rfl) (room.dhFits e rfl)
    exact ⟨s', h, w, kk, by rw [v]; rfl⟩
  case Newkeys =>
    obtain ⟨s', h, w, kk, v⟩ := receive_newkeys_spec bi wi ai m c s wf laws room.output
      room.notices (room.epoch rfl)
    exact ⟨s', h, w, kk, by rw [v]; rfl⟩
  all_goals
    obtain ⟨s', h, w, kk, v⟩ := queue
    exact ⟨s', h, w, kk, by rw [v]; rfl⟩

/-- The state once the receive sequence number advances (modulo 2^32). -/
def bumped (s : engine.Ssh B W A N M) : engine.Ssh B W A N M := { s with receive_sequence := core.num.U32.wrapping_add s.receive_sequence 1#u32 }

/-- The state once the packet after a wrong guess is skipped. -/
def skipped (s : engine.Ssh B W A N M) (y : engine.Exchange B N M) : engine.Ssh B W A N M := { s with receive_sequence := core.num.U32.wrapping_add s.receive_sequence 1#u32, exchange := some { y with skip_next := false } }

theorem view_bumped (m : Model B N M A) (c : SshSpec.Config) (s : engine.Ssh B W A N M) :
    view m c (bumped s) = { view m c s with receiveSequence := (view m c s).receiveSequence + 1 } := by
  simp [bumped, view, u32_succ]

/-- RFC 4253 sections 6.4, 7.1: every packet advances the receive sequence
number; the packet after a wrong guess is skipped, every other one is
dispatched. -/
theorem receive_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (x : types.Msg B N) (payload : B)
    (room : (∀ y, s.exchange = some y → y.skip_next = false) →
      DispatchRoom bi wi ai m c (bumped s) x) :
    ∃ s', engine.Ssh.receive bi wi ai s x payload = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.receive c (view m c s) ⟨msg m x, m.bytes payload⟩ := by
  have wb : Wf (bumped s) := { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
  have lift_eq : lift (core.num.U32.wrapping_add s.receive_sequence 1#u32) =
      ok (core.num.U32.wrapping_add s.receive_sequence 1#u32) := rfl
  rw [receive_dispatch]
  have go : (∀ y, s.exchange = some y → y.skip_next = false) →
      ∃ s', engine.Ssh.receive_message bi wi ai (bumped s) x payload s.receive_sequence = ok s' ∧
        Wf s' ∧ Keeps s s' ∧
        view m c s' = dispatch c { view m c s with receiveSequence := (view m c s).receiveSequence + 1 }
          (view m c s).receiveSequence ⟨msg m x, m.bytes payload⟩ := by
    intro noSkip
    obtain ⟨s', h, w, k, v⟩ := receive_message_spec bi wi ai m c (bumped s) wb laws x payload
      s.receive_sequence (room noSkip)
    refine ⟨s', h, w, (⟨rfl, rfl⟩ : Keeps s (bumped s)).trans k, ?_⟩
    rw [v, view_bumped]
    rfl
  cases hx : s.exchange with
  | none =>
    obtain ⟨s', h, w, k, v⟩ := go (fun y hy => by simp [hx] at hy)
    refine ⟨s', ?_, w, k, ?_⟩
    · simpa [engine.Ssh.receive, lift_eq, bumped, hx] using h
    · rw [v]
      simp [view, hx]
  | some y =>
    have vx : (view m c s).exchange = some (exchange m y) := by simp [view, hx]
    rw [vx]
    cases hs : y.skip_next with
    | true =>
      refine ⟨skipped s y, ?_,
        { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
      · unfold engine.Ssh.receive
        simp [lift_eq, hx, hs, skipped]
      · simp [view, exchange, hs, u32_succ, skipped]
    | false =>
      obtain ⟨s', h, w, k, v⟩ := go (by simp [hx, hs])
      refine ⟨s', ?_, w, k, ?_⟩
      · unfold engine.Ssh.receive
        simp only [lift_eq, bind_ok, hx, hs, Bool.false_eq_true, ↓reduceIte]
        simpa [bumped, hx] using h
      · rw [v]
        simp [vx, exchange, hs]

/-- Machine limits of a received packet (owner decision 1), on the spec
state, each asked only where the Rust computes with it: the draw of an
exchange a KEXINIT starts, the answer to a KEXDH_INIT that is not skipped,
the receive epoch of a NEWKEYS that is taken, and the filtered text of an
always-display DEBUG that is not skipped (RFC 4251 section 9.2: the filter
may lengthen it). -/
structure ReceiveFits (c : SshSpec.Config) (a : SshSpec.State) (p : SshSpec.Received) : Prop where
  display : ∀ text lang, p.message = .debug true text lang →
    (∀ y, a.exchange = some y → y.skipNext = false) → Fits (c.codec.filterDisplay text)
  draw : ∀ k, p.message = .kexinit k → a.exchange = none → DrawFits a
  answer : ∀ e, p.message = .kexdhInit e → (∀ y, a.exchange = some y → y.skipNext = false) →
    Dh.AnswerFits c { a with receiveSequence := a.receiveSequence + 1 } e
  epoch : p.message = .newkeys → ∀ y keys, a.exchange = some y → y.skipNext = false →
    y.material = some keys → y.receivedNewkeys = false → y.replySent = true →
    a.receiveEpoch + 1 < 2 ^ 64


/-- RFC 4253 sections 6.4, 7.1, 7.3, 11: the receive input refines
`EngineStep.receive`, both ways. The Rust takes it exactly when the
connection is live, both identifications are exchanged and there is room
for an inbox entry and a notice (`SshSpec.receiveRoom`). -/
theorem receive_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (x : types.Msg B N) (payload : B)
    (fits : ReceiveFits c a ⟨msg m x, m.bytes payload⟩) :
    StepRefines bi wi ai m c (.Receive x payload) (.receive ⟨msg m x, m.bytes payload⟩) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have nrs := notice_room_spec bi wi ai c s wf ag
  have hlen : s.inbox.len.val = (ringList s.inbox).length := wf.inbox.1
  have refusal : ¬ (s.closed = false ∧ s.peer_identification.isSome = true ∧
      s.identification_sent = true ∧ (ringList s.inbox).length < c.inboxLimit ∧
      (ringList s.notices).length < c.noticeLimit) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.receive ⟨msg m x, m.bytes payload⟩) t := by
    rintro no ⟨t, st⟩
    cases st with
    | receive _ live identified ours room =>
      apply no
      unfold SshSpec.receiveRoom at room
      simp only [view, List.length_map] at live identified ours room
      exact ⟨live, by simpa using identified, ours, room.1, room.2⟩
  by_cases hc : s.closed
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_receive, hc])
      (refusal (fun h => by simp [hc] at h))
  have hcf : s.closed = false := by simpa using hc
  by_cases hp : s.peer_identification.isNone
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_receive, hc, hp,
        core.option.Option.is_none])
      (refusal (fun h => by
        have h2 := h.2.1
        have hq : s.peer_identification = none := by simpa [Option.isNone_iff_eq_none] using hp
        rw [hq] at h2
        simp at h2))
  have hpn : s.peer_identification ≠ none := by simpa [Option.isNone_iff_eq_none] using hp
  by_cases hi : s.identification_sent
  swap
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_receive, hc, hi])
      (refusal (fun h => hi h.2.2.1))
  have inboxCap : s.inbox.slots.val.length = c.inboxLimit := by
    rw [wf.caps.inbox, ag.inboxLimit]
  by_cases hin : (ringList s.inbox).length < c.inboxLimit
  swap
  · refine not_taken ?_ (refusal (fun h => hin h.2.2.2.1))
    have ge : ¬ s.inbox.len.val < s.settings.inbox_limit.val := by
      have := ag.inboxLimit
      omega
    simp [step.Ssh.step, step.Ssh.on_receive, hc, hpn, hi, ring.Ring.impl.len, ge]
  have lt : s.inbox.len.val < s.settings.inbox_limit.val := by
    have := ag.inboxLimit
    omega
  by_cases hn : (ringList s.notices).length < c.noticeLimit
  swap
  · refine not_taken ?_ (refusal (fun h => hn h.2.2.2.2))
    simp [step.Ssh.step, step.Ssh.on_receive, hc, hpn, hi, ring.Ring.impl.len, nrs, hn]
  -- Taken.
  have room0 := r.room hcf
  have answer : (∀ y, s.exchange = some y → y.skip_next = false) →
      DispatchRoom bi wi ai m c (bumped s) x := by
    intro noSkip
    have noSkipA : ∀ y, (view m c s).exchange = some y → y.skipNext = false := by
      intro y hy
      cases hx : s.exchange with
      | none => simp [view, hx] at hy
      | some z =>
        simp only [view, hx, Option.map_some, Option.some.injEq] at hy
        rw [← hy]
        exact noSkip z hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := room0.output; simp only [bumped]; omega
    · exact room0.notices
    · simp only [bumped]; omega
    · intro text lang hx
      subst hx
      exact fits.display (m.bytes text) (m.bytes lang) rfl noSkipA
    · intro k hk idle
      subst hk
      have idleA : (view m c s).exchange = none := by simp [view, bumped] at idle ⊢; exact idle
      refine ⟨?_, r.kexRoom idleA⟩
      rw [view_bumped]
      exact fits.draw (kex m k) rfl idleA
    · intro e he y n v ans
      have hy : (view m c s).exchange = some y := by
        have := ans.1; rw [view_bumped] at this; exact this
      exact r.dhRoom hy ans.2.2.1
    · intro e he
      subst he
      rw [view_bumped]
      exact fits.answer (m.num e) rfl noSkipA
    · intro he y keys hy hm hr hs
      subst he
      rw [view_bumped] at hy ⊢
      exact fits.epoch rfl y keys hy (noSkipA y hy) hm hr hs
  obtain ⟨s', h, w, k, v⟩ := receive_spec bi wi ai m c s wf laws x payload answer
  have step_eq : step.Ssh.step bi wi ai s (.Receive x payload) = ok (some .None, s') := by
    simp [step.Ssh.step, step.Ssh.on_receive, hc, hpn, hi, ring.Ring.impl.len, lt, nrs, hn, h]
  refine taken r step_eq w k.settings k.world ?_
  have st := SshSpec.Transition.step _ (.receive ⟨msg m x, m.bytes payload⟩) _ valid
    (SshSpec.EngineStep.receive (view m c s) ⟨msg m x, m.bytes payload⟩
      (by simpa [view] using hcf)
      (by simpa [view, Option.isSome_iff_ne_none] using hpn)
      (by simpa [view] using hi)
      (by unfold SshSpec.receiveRoom; simp only [view, List.length_map]; exact ⟨hin, hn⟩))
  rw [v]
  simpa [observation, SshSpec.observe] using st

end SshRefines

#print axioms SshRefines.receive_message_spec
#print axioms SshRefines.receive_spec
#print axioms SshRefines.receive_refines
