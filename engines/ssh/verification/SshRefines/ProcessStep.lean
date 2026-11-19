import SshRefines.ProcessGuards

/-! # The process step (RFC 4253 sections 10-11, RFC 4252 sections 5-6, RFC 4254 sections 4-8)

`process_refines`: from every related state, `Input.Process` refines the
spec's `process`, both ways. When the five guards of `EngineStep.process`
hold the engine processes the oldest packet (`process_spec`); otherwise,
when the oldest packet is data past its channel's window, it takes
`EngineStep.excessError`; otherwise it waits, and the spec has no step.

The only hypothesis beyond `valid`, `Rel` and `Laws` is `ProcessFits`
(owner decision 1): the machine limits of the oldest packet, on the spec
state, each asked only where the Rust uses it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- Machine limits (owner decision 1) of the packet a process step takes,
on the spec state. `remote`: a global reply that allocates a remote
forwarding (`ReplyGrows`) still fits in memory. `auth`: an authenticated
USERAUTH_REQUEST meets `AuthFits` (`MaterialsFit` among them, which the
closing step discharges from the run, SSH-H2). -/
structure ProcessFits (c : SshSpec.Config) (a : SshSpec.State) : Prop where
  remote : ∀ p tail data, a.inbox = p :: tail → p.serviceAllowed = true →
    SshSpec.connectionActive a = true → p.packet.message = .requestSuccess data →
    ReplyGrows c a true data → RemoteFits a
  auth : ∀ p tail user service method, a.inbox = p :: tail →
    p.packet.message = .userauthRequest user service method → p.serviceAllowed = true →
    a.service = some (SshSpec.«name» "ssh-userauth") →
    PlansFit c user service ∧ a.auth.completed.length < Usize.max ∧ MaterialsFit a ∧
      Fits c.changePrompt ∧ (c.serviceAvailable service = true → Fits (c.normalizeUser user)) ∧
      (∀ pw, method = .password pw → Fits (c.normalizePassword pw)) ∧
      (∀ old new, method = .passwordChange old new →
        Fits (c.normalizePassword old) ∧ Fits (c.normalizePassword new))

/-- The five guards of `EngineStep.process` beyond liveness and
`processEnabled`. -/
def ProcessGuards (c : SshSpec.Config) (a : SshSpec.State) : Prop :=
  SshSpec.transportRoom c a ∧ SshSpec.readyBatchRoom c a ∧ SshSpec.noticeRoom c a ∧
    SshSpec.bufferFull c a = false ∧ SshSpec.requestFull c a = false

/-- The guards of a process step give `ProcessRoom` for the oldest packet:
output and notice room from `Rel` and `noticeRoom`, the ready batch and the
transport entry from the guards, segment room from `bufferFull = false`,
and the machine limits from `ProcessFits`. -/
theorem process_room {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    {a : SshSpec.State} (r : Rel m c s a) (live : s.closed = false)
    (g : ProcessGuards c (view m c s)) (fits : ProcessFits c (view m c s)) :
    ∀ p tail, ringList s.inbox = p :: tail → ProcessRoom m c s p := by
  intro p tail hq
  have wf := r.wf
  have ag := r.agrees
  have room := r.room live
  obtain ⟨tr, batch, nr, bf, _⟩ := g
  have iv : (view m c s).inbox = inbound m p :: tail.map (inbound m) := by
    change (ringList s.inbox).map (inbound m) = _
    rw [hq]; rfl
  refine ⟨by have := room.output; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold SshSpec.noticeRoom at nr
    simp only [view, List.length_map] at nr
    have := wf.caps.notices
    have := ag.noticeLimit
    omega
  · unfold SshSpec.readyBatchRoom at batch
    simpa [view] using batch
  · intro ha hca key ch d x held hx hid cf ne nc len take
    unfold SshSpec.bufferFull at bf
    rw [iv] at bf
    simp only [inbound, ha, hca, Bool.true_and] at bf
    have hs : slotItem s.channels key = some ch := by unfold slotItem; rw [held]
    have mem : ch ∈ slabList s.channels := by
      obtain ⟨ks, h⟩ := wf.channels
      obtain ⟨k, hk, hk', e, y⟩ := slotItem_some h hs
      rw [slabList_of_holds h]
      exact y ▸ List.getElem_mem hk
    obtain ⟨_, _, _, lb, _⟩ := wf.channelRings ch mem
    have key : ch.id.val = key := wf.channelKeys _ _ held
    have chv : SshSpec.channel (view m c s) (u32 d) = some (channel m ch) := by
      rw [channel_view wf d, ← hid, key, hs]; rfl
    have app : SshSpec.appendsData (channel m ch) (m.bytes x) = true := by
      unfold SshSpec.appendsData
      simp only [channel, cf, ne, nc, u32_toNat', Bool.not_false, Bool.true_and,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨len, by simpa [List.isEmpty_iff] using take⟩
    have below : (ringList ch.buffered).length < c.bufferLimit := by
      cases hm : p.message <;> simp [dataTo, hm] at hx
      · obtain ⟨rfl, rfl⟩ := hx
        simp only [hm, msg, chv, app, Bool.true_and, decide_eq_false_iff_not, not_le] at bf
        simpa [channel] using bf
      · obtain ⟨rfl, rfl⟩ := hx
        simp only [hm, msg, chv, app, Bool.true_and, decide_eq_false_iff_not, not_le] at bf
        simpa [channel] using bf
    rw [lb, ← ag.bufferLimit]
    exact below
  · intro ha hca d hx grows
    exact fits.remote (inbound m p) (tail.map (inbound m)) (m.bytes d) iv ha hca
      (by simp [inbound, hx, msg]) grows
  · unfold SshSpec.transportRoom at tr
    simp only [view, List.length_map] at tr
    have := wf.caps.transportReady
    have := ag.transportLimit
    omega
  · intro rq hx ha hsv
    obtain ⟨plans, grow, materials, prompt, user, password, change⟩ :=
      fits.auth (inbound m p) (tail.map (inbound m)) (m.bytes rq.user) (m.bytes rq.service)
        (authMethod m rq.method) iv (by simp [inbound, hx, msg]) ha hsv
    refine ⟨plans, grow, materials, prompt, user, ?_, ?_⟩
    · intro pw hm
      exact password (m.bytes pw) (by rw [hm]; rfl)
    · intro old new hm
      exact change (m.bytes old) (m.bytes new) (by rw [hm]; rfl)

/-- RFC 4253 sections 10-11, RFC 4252 sections 5-6, RFC 4254 sections 4-8:
`Input.Process` refines `SshSpec.Input.process` from every related state. -/
theorem process_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (fits : ProcessFits c a) :
    StepRefines bi wi ai m c .Process .process s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have lt := (settingsValid_of_valid ag valid).2.2.2.2.1
  have trs := transport_room_spec bi wi ai c s wf ag
  have rbs := ready_batch_room_spec bi wi ai c s wf ag lt
  have nrs := notice_room_spec bi wi ai c s wf ag
  have bfs := buffer_full_spec bi wi ai m c s wf ag laws
  have rfs := request_full_spec bi wi ai m c s wf ag laws
  have ehs := excess_head_spec bi wi ai m c s wf laws
  have emp := is_empty_spec s.inbox _ wf.inbox
  have iv : (view m c s).inbox = (ringList s.inbox).map (inbound m) := rfl
  -- The spec has no process step when the guards fail and the head is not
  -- data past its window.
  have none_step : ¬ ProcessGuards c (view m c s) → excessHead (view m c s) = false →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) .process t := by
    rintro ng ne ⟨t, st⟩
    cases st with
    | process live enabled room serviceRoom notices buffers requests =>
      exact ng ⟨room, serviceRoom, notices, buffers, requests⟩
    | excessError p tail ch bytes kind live enabled head service allowed known message excess =>
      have := (excessHead_iff (view m c s)).mpr
        ⟨p, tail, ch, bytes, kind, head, service, allowed, known, message, excess⟩
      rw [ne] at this
      exact Bool.false_ne_true this
  have disabled : (s.closed = true ∨ ringList s.inbox = [] ∨ s.auth.busy = true) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) .process t := by
    rintro h ⟨t, st⟩
    cases st with
    | process live enabled =>
      unfold SshSpec.processEnabled at enabled
      simp only [view, authentication, List.isEmpty_map, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at live enabled
      rcases h with h | h | h <;> simp_all
    | excessError p tail ch bytes kind live enabled head =>
      unfold SshSpec.processEnabled at enabled
      simp only [view, authentication, List.isEmpty_map, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at live enabled
      rcases h with h | h | h <;> simp_all
  by_cases hc : s.closed
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_process, hc]) (disabled (.inl hc))
  have hcf : s.closed = false := by simpa using hc
  by_cases he : ringList s.inbox = []
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_process, hc, emp, he])
      (disabled (.inr (.inl he)))
  by_cases hb : s.auth.busy
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_process, hc, emp, he, hb])
      (disabled (.inr (.inr hb)))
  have hbf : s.auth.busy = false := by simpa using hb
  have enabled : SshSpec.processEnabled (view m c s) = true := by
    unfold SshSpec.processEnabled
    simp [view, authentication, he, hbf]
  by_cases g : ProcessGuards c (view m c s)
  · -- The guards hold: the oldest packet is processed.
    have g' := g
    obtain ⟨tr, batch, nr, bf, rf⟩ := g'
    have trB : decide ((ringList s.transport_ready).length < c.transportLimit) = true := by
      unfold SshSpec.transportRoom at tr; simpa [view] using tr
    have batchB : decide ((ringList s.ready).length + (c.requestLimit + 1) ≤ c.readyLimit) =
        true := by
      unfold SshSpec.readyBatchRoom at batch; simpa [view] using batch
    have nrB : decide ((ringList s.notices).length < c.noticeLimit) = true := by
      unfold SshSpec.noticeRoom at nr; simpa [view] using nr
    obtain ⟨s', h, w, k, v⟩ := process_spec bi wi ai m c s wf ag r.limits laws
      (process_room r hcf g (by simpa using fits))
    have step_eq : step.Ssh.step bi wi ai s .Process = ok (some .None, s') := by
      simp [step.Ssh.step, step.Ssh.on_process, hc, emp, he, hbf, trs, rbs, nrs, bfs, rfs, bf, rf,
        trB, batchB, nrB, h]
    refine taken r step_eq w k.settings k.world ?_
    have st := SshSpec.Transition.step _ .process _ valid
      (SshSpec.EngineStep.process (view m c s) (by simpa [view] using hcf) enabled tr batch nr bf rf)
    rw [v]
    simpa [observation, SshSpec.observe] using st
  · have ng : ¬ ((ringList s.transport_ready).length < c.transportLimit ∧
        (ringList s.ready).length + (c.requestLimit + 1) ≤ c.readyLimit ∧
        (ringList s.notices).length < c.noticeLimit ∧
        SshSpec.bufferFull c (view m c s) = false ∧ SshSpec.requestFull c (view m c s) = false) :=
      fun h => g ⟨by unfold SshSpec.transportRoom; simpa [view] using h.1,
        by unfold SshSpec.readyBatchRoom; simpa [view] using h.2.1,
        by unfold SshSpec.noticeRoom; simpa [view] using h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    by_cases ex : excessHead (view m c s) = true
    · -- Data past the receive window: a protocol error (RFC 4254 section 5.2).
      obtain ⟨p, tail, ch, bytes, kind, head, service, allowed, known, message, excess⟩ :=
        (excessHead_iff _).mp ex
      obtain ⟨q, hpop, hq, hql⟩ := pop_spec s.inbox _ wf.inbox
      cases hlist : ringList s.inbox with
      | nil => exact absurd hlist he
      | cons p0 tail0 =>
      rw [hlist] at hpop hq
      simp only [List.head?_cons, List.tail_cons] at hpop hq
      let s1 : engine.Ssh B W A N M := { s with inbox := q }
      have wf1 : Wf s1 :=
        { wf with inbox := ringWf_of_holds hq, caps := wf.caps.keep rfl rfl rfl rfl rfl hql rfl rfl }
      have v1 : view m c s1 = { view m c s with inbox := tail0.map (inbound m) } := by
        change { view m c s with inbox := (ringList q).map (inbound m) } = _
        rw [ringList_of_holds hq]
      have room := r.room hcf
      obtain ⟨dis, hdis, wdis, kdis, vdis⟩ := disconnect_spec bi wi ai m c s1 wf1 laws
        (by have := room.output; show (ringList s.output).length + 1 < s.output.slots.val.length; omega)
        (by have := room.notices; exact this) engine.PROTOCOL_ERROR
      rw [protocol_error, v1] at vdis
      have tailEq : tail = tail0.map (inbound m) := by
        rw [iv, hlist] at head
        simp only [List.map_cons, List.cons.injEq] at head
        exact head.2.symm
      have hdis2 : engine.Ssh.disconnect bi wi ai { s with inbox := q } engine.PROTOCOL_ERROR =
          ok dis := hdis
      simp only [hcf] at hdis2
      have step_eq : step.Ssh.step bi wi ai s .Process = ok (some .None, dis) := by
        simp [step.Ssh.step, step.Ssh.on_process, hc, emp, he, hbf, trs, rbs, nrs, bfs, rfs, ehs,
          ex, hpop, ng, hdis2]
      refine taken r step_eq wdis kdis.settings kdis.world ?_
      have st := SshSpec.Transition.step _ .process _ valid
        (SshSpec.EngineStep.excessError (view m c s) p tail ch bytes kind
          (by simpa [view] using hcf) enabled head service allowed known message excess)
      rw [vdis, ← tailEq]
      simpa [observation, SshSpec.observe] using st
    · -- Neither: the engine waits and the spec has no step.
      have exF : excessHead (view m c s) = false := by simpa using ex
      exact not_taken
        (by simp [step.Ssh.step, step.Ssh.on_process, hc, emp, he, hbf, trs, rbs, nrs, bfs, rfs, ehs,
          exF, ng])
        (none_step g exF)


end SshRefines

#print axioms SshRefines.process_refines
