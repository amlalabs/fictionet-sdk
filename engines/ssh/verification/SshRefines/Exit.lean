import SshRefines.Data

/-! # Reporting a program's exit

`programExit_refines` (RFC 4254 sections 6.10, 6.5): the exit-status or
exit-signal request of a program the peer started joins the service queue
without a reply wanted, once per channel, while the connection is live, the
queue has room, the channel is a session the peer opened, is not closing,
and the request may be sent and fits under the current sending keys.
Otherwise the command is refused. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- RFC 4254 section 6.10: an exit report is exit-status or exit-signal. -/
def exitReport : Ssh.ChanReq → Bool
  | .exitStatus _ => true
  | .exitSignal .. => true
  | _ => false

/-- `exitReport` is the premise of `EngineStep.programExit`. -/
theorem exitReport_iff (r : Ssh.ChanReq) :
    exitReport r = true ↔ (∃ n, r = .exitStatus n) ∨ (∃ n d m l, r = .exitSignal n d m l) := by
  cases r <;> simp [exitReport]

/-- `is_exit` is `exitReport` of the request's view. -/
theorem is_exit_spec (m : Model B N M A) (x : types.ChanReq B) :
    step.is_exit x = ok (exitReport (chanReq m x)) := by
  cases x <;> rfl

/-- A channel kind is a session exactly when its view is. -/
theorem chanType_session (m : Model B N M A) (k : types.ChanType B) :
    chanType m k = .session ↔ k = .Session := by
  cases k <;> simp [chanType]

/-- RFC 4254 section 6.10: `programExit` sends the exit report of a program
the peer started, once. -/
theorem programExit_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (id : Std.U32) (exit : types.ChanReq B) :
    StepRefines bi wi ai m c (.ProgramExit id exit) (.programExit (u32 id) (chanReq m exit)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have chv := channel_view (m := m) (c := c) wf id
  have no : (s.closed = true ∨ ¬ (ringList s.ready).length < c.readyLimit ∨
      exitReport (chanReq m exit) = false ∨
      ∀ ch, slotItem s.channels id.val = some ch →
        ch.closing = true ∨ ¬ ch.kind = .Session ∨ ch.local_session = true ∨
        ch.exit_reported = true ∨
        (c.codec.messageSendValid (.channelRequest (u32 ch.peer) false (chanReq m exit)) &&
          c.codec.sendFits (view m c s).sendMaterial
            (.channelRequest (u32 ch.peer) false (chanReq m exit))) = false) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.programExit (u32 id) (chanReq m exit)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.programExit (u32 id) (chanReq m exit) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case programExit ch req live room known execution notClosing once kind sendValid fits =>
      simp only [SshSpec.Input.programExit.injEq] at hi
      obtain ⟨hid, hreq⟩ := hi
      subst hreq
      rw [← hid, chv] at known
      obtain ⟨ch0, held, rfl⟩ := Option.map_eq_some_iff.mp known
      simp only [view] at live
      simp only [SshSpec.readyRoom, view, List.length_map] at room
      obtain ⟨session, local_⟩ := execution
      simp only [channel] at session local_ notClosing once sendValid fits
      rw [chanType_session] at session
      rcases h with h | h | h | h
      · simp_all
      · exact h room
      · rw [(exitReport_iff _).mpr kind] at h; cases h
      · rcases h ch0 held with h | h | h | h | h
        · simp_all
        · exact h session
        · simp_all
        · simp_all
        · simp [sendValid, fits] at h
  have room_eq := ready_room_spec bi wi ai c s wf ag
  have opn := open_channel_spec bi wi ai s id
  have ex := is_exit_spec m exit
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_program_exit, hc]) rfl
      (no (Or.inl hc))
  by_cases room : (ringList s.ready).length < c.readyLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_program_exit, hc, room_eq, room])
      rfl (no (Or.inr (Or.inl room)))
  cases report : exitReport (chanReq m exit)
  case false =>
    exact refused valid r
      (by simp [step.Ssh.step, step.Ssh.on_program_exit, hc, room_eq, room, ex, report])
      rfl (no (Or.inr (Or.inr (Or.inl report))))
  generalize hs : slotItem s.channels id.val = item at opn no chv
  cases item with
  | none =>
    simp only at opn
    exact refused valid r
      (by simp [step.Ssh.step, step.Ssh.on_program_exit, hc, room_eq, room, ex, report, opn])
      rfl (no (Or.inr (Or.inr (Or.inr fun _ e => by cases e))))
  | some ch =>
    simp only at opn
    have get := SlabProofs.get_spec s.channels (UScalar.cast .Usize id)
    rw [cast_usize_val, hs] at get
    cases hclosing : ch.closing
    case true =>
      simp only [hclosing, ↓reduceIte] at opn
      exact refused valid r
        (by simp [step.Ssh.step, step.Ssh.on_program_exit, hc, room_eq, room, ex, report, opn])
        rfl (no (Or.inr (Or.inr (Or.inr fun ch' e => by cases e; exact Or.inl hclosing))))
    simp only [hclosing, Bool.false_eq_true, ↓reduceIte] at opn
    by_cases session : ch.kind = .Session
    case neg =>
      exact refused valid r
        (by cases hkind : ch.kind <;> first
              | exact absurd hkind session
              | simp [step.Ssh.step, step.Ssh.on_program_exit, hc, room_eq, room, ex, report, opn,
                  get, hkind])
        rfl (no (Or.inr (Or.inr (Or.inr fun ch' e => by cases e; exact Or.inr (Or.inl session)))))
    have hkind : ch.kind = .Session := session
    cases hlocal : ch.local_session
    case true =>
      exact refused valid r
        (by simp [step.Ssh.step, step.Ssh.on_program_exit, hc, room_eq, room, ex, report, opn, get,
          hkind, hlocal])
        rfl (no (Or.inr (Or.inr (Or.inr fun ch' e => by
          cases e; exact Or.inr (Or.inr (Or.inl hlocal))))))
    cases hrep : ch.exit_reported
    case true =>
      exact refused valid r
        (by simp [step.Ssh.step, step.Ssh.on_program_exit, hc, room_eq, room, ex, report, opn, get,
          hkind, hlocal, hrep])
        rfl (no (Or.inr (Or.inr (Or.inr fun ch' e => by
          cases e; exact Or.inr (Or.inr (Or.inr (Or.inl hrep)))))))
    have sd := sendable_spec bi wi ai m c s laws (types.Msg.ChannelRequest ch.peer false exit)
    simp only [msg] at sd
    cases hsd : (c.codec.messageSendValid (.channelRequest (u32 ch.peer) false (chanReq m exit)) &&
        c.codec.sendFits (view m c s).sendMaterial
          (.channelRequest (u32 ch.peer) false (chanReq m exit)))
    · rw [hsd] at sd
      exact refused valid r
        (by simp [step.Ssh.step, step.Ssh.on_program_exit, hc, room_eq, room, ex, report, opn, get,
          hkind, hlocal, hrep, sd])
        rfl (no (Or.inr (Or.inr (Or.inr fun ch' e => by
          cases e; exact Or.inr (Or.inr (Or.inr (Or.inr hsd)))))))
    rw [hsd] at sd
    have held : s.channels.slots.val[id.val]? = some (some ch) := by
      unfold slotItem at hs; split at hs <;> simp_all
    obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels (UScalar.cast .Usize id)
    rw [cast_usize_val, hs] at hget
    let ch' : engine.Channel B := { ch with exit_reported := true }
    obtain ⟨bslots, border, blen⟩ := hback ch (by rw [cast_usize_val]; exact hs) ch'
    rw [cast_usize_val] at bslots
    have w : Written s.channels (back (some ch')) id.val ch' := ⟨bslots, border, blen⟩
    have fits : (ringList s.ready).length < s.ready.slots.val.length := by
      have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
    obtain ⟨r', hpush, hheld, hlen'⟩ := push_spec s.ready (ringList s.ready) wf.ready
      (types.Msg.ChannelRequest ch.peer false exit) fits
    have wfw := Wf.written (ch' := ch') wf held rfl rfl rfl rfl w
    refine taken (s' := { s with ready := r', channels := back (some ch') }) (obs := .None) r
      (by simp [step.Ssh.step, step.Ssh.on_program_exit, hc, room_eq, room, ex, report, opn, get,
        hkind, hlocal, hrep, sd, hget, hpush, ch'])
      { wfw with ready := ringWf_of_holds hheld,
                 caps := wf.caps.keep rfl rfl rfl rfl hlen' rfl rfl rfl } rfl rfl ?_
    have put := put_channel_view (m := m) (c := c) (ch' := ch') wf held rfl rfl rfl w
    have after : view m c { s with ready := r', channels := back (some ch') } =
        SshSpec.reportExit (view m c s) (channel m ch) (chanReq m exit) := by
      have e : view m c { s with ready := r', channels := back (some ch') } =
          { view m c { s with channels := back (some ch') } with
            ready := (ringList r').map (msg m) } := rfl
      rw [e, put, ringList_of_holds hheld]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rfl
    have chId : (channel m ch).localId = u32 id := by
      have key := wf.channelKeys _ _ held
      apply UInt32.toNat_inj.mp
      simp only [channel, u32_toNat', key]
    have known : SshSpec.channel (view m c s) (channel m ch).localId = some (channel m ch) := by
      rw [chId, chv]; rfl
    obtain ⟨sendValid, sendFits⟩ := Bool.and_eq_true_iff.mp hsd
    have st := SshSpec.Transition.step _ (.programExit (channel m ch).localId (chanReq m exit)) _
      valid
      (SshSpec.EngineStep.programExit (view m c s) (channel m ch) (chanReq m exit)
        (by simpa [view] using hc) (by simpa [SshSpec.readyRoom, view] using room) known
        ⟨(chanType_session m ch.kind).mpr hkind, hlocal⟩ hclosing hrep ((exitReport_iff _).mp report) sendValid sendFits)
    rw [after]
    simp only [SshSpec.observe] at st
    exact chId ▸ st

end SshRefines

#print axioms SshRefines.programExit_refines
