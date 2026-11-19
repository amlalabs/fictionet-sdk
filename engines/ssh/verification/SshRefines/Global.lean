import SshRefines.Sending
import SshRefines.Returns

/-! # Global requests from the application

`globalRequest_refines` (RFC 4254 section 4): SSH_MSG_GLOBAL_REQUEST joins
the service queue while the connection is live, the queue has room, the
connection service runs, fewer global calls than `globalLimit` wait (queued
in either outgoing queue or sent and awaiting a reply), and the message may
be sent and fits under the current sending keys. Otherwise the command is
refused.

`pending_global_replies_spec`: the two counting loops of
`pending_global_replies` compute `SshSpec.pendingGlobalReplies` of the
view. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- A queued global call. -/
def isGlobal : types.Msg B N → Bool
  | .GlobalRequest _ _ => true
  | _ => false

theorem globalRequests_map (m : Model B N M A) (xs : List (types.Msg B N)) :
    (SshSpec.globalRequests (xs.map (msg m))).length = xs.countP isGlobal := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.countP_cons, ← ih]
    cases x <;> simp [SshSpec.globalRequests, msg, isGlobal]

/-- The first counting loop of `pending_global_replies` (the service
queue) adds the global calls from place `k` on to `count`. -/
theorem global_loop0_spec (r : ring.Ring (types.Msg B N)) (xs : List (types.Msg B N))
    (h : Holds r xs) :
    ∀ (n : Nat) (count k : Usize), xs.length - k.val = n →
      count.val + (xs.length - k.val) ≤ Usize.max →
      ∃ v : Usize, step.Ssh.pending_global_replies_loop0 r count k = ok v ∧
        v.val = count.val + (xs.drop k.val).countP isGlobal := by
  have hlen : r.len.val = xs.length := h.1
  intro n
  induction n with
  | zero =>
    intro count k hn bound
    rw [step.Ssh.pending_global_replies_loop0]
    have stop : ¬ k < r.len := by scalar_tac
    have empty : xs.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨count, ?_, by simp [empty]⟩
    simp only [ring.Ring.impl.len, bind_ok, stop, ↓reduceIte]
  | succ n ih =>
    intro count k hn bound
    rw [step.Ssh.pending_global_replies_loop0]
    have hk : k.val < xs.length := by omega
    have go : k < r.len := by scalar_tac
    have split : xs.drop k.val = xs[k.val] :: xs.drop (k.val + 1) := List.drop_eq_getElem_cons hk
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
      (by have := r.slots.property; have := h.2.1; scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hk1v
    have rest : ∀ c1 : Usize, c1.val = count.val + (if isGlobal xs[k.val] then 1 else 0) →
        ∃ v, step.Ssh.pending_global_replies_loop0 r c1 k1 = ok v ∧
          v.val = count.val + (xs.drop k.val).countP isGlobal := by
      intro c1 hc1
      obtain ⟨v, hv, hvv⟩ := ih c1 k1 (by omega) (by split at hc1 <;> omega)
      refine ⟨v, hv, ?_⟩
      rw [hvv, hc1, split, List.countP_cons, hk1v]
      split <;> simp_all
      omega
    simp only [ring.Ring.impl.len, bind_ok, go, ↓reduceIte, get_spec r xs h k hk]
    cases hx : xs[k.val]
    case GlobalRequest want req =>
      obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := count) (y := 1#usize)
        (by scalar_tac))
      rw [one] at hc1v
      simp only [hc1, bind_ok, hk1]
      exact rest c1 (by rw [hx]; simp [isGlobal, hc1v])
    all_goals (simp only [bind_ok, hk1]; exact rest count (by rw [hx]; simp [isGlobal]))

/-- The second counting loop (the transport queue): the same count. -/
theorem global_loop1_spec (r : ring.Ring (types.Msg B N)) (xs : List (types.Msg B N))
    (h : Holds r xs) :
    ∀ (n : Nat) (count k : Usize), xs.length - k.val = n →
      count.val + (xs.length - k.val) ≤ Usize.max →
      ∃ v : Usize, step.Ssh.pending_global_replies_loop1 r count k = ok v ∧
        v.val = count.val + (xs.drop k.val).countP isGlobal := by
  have hlen : r.len.val = xs.length := h.1
  intro n
  induction n with
  | zero =>
    intro count k hn bound
    rw [step.Ssh.pending_global_replies_loop1]
    have stop : ¬ k < r.len := by scalar_tac
    have empty : xs.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨count, ?_, by simp [empty]⟩
    simp only [ring.Ring.impl.len, bind_ok, stop, ↓reduceIte]
  | succ n ih =>
    intro count k hn bound
    rw [step.Ssh.pending_global_replies_loop1]
    have hk : k.val < xs.length := by omega
    have go : k < r.len := by scalar_tac
    have split : xs.drop k.val = xs[k.val] :: xs.drop (k.val + 1) := List.drop_eq_getElem_cons hk
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
      (by have := r.slots.property; have := h.2.1; scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hk1v
    have rest : ∀ c1 : Usize, c1.val = count.val + (if isGlobal xs[k.val] then 1 else 0) →
        ∃ v, step.Ssh.pending_global_replies_loop1 r c1 k1 = ok v ∧
          v.val = count.val + (xs.drop k.val).countP isGlobal := by
      intro c1 hc1
      obtain ⟨v, hv, hvv⟩ := ih c1 k1 (by omega) (by split at hc1 <;> omega)
      refine ⟨v, hv, ?_⟩
      rw [hvv, hc1, split, List.countP_cons, hk1v]
      split <;> simp_all
      omega
    simp only [ring.Ring.impl.len, bind_ok, go, ↓reduceIte, get_spec r xs h k hk]
    cases hx : xs[k.val]
    case GlobalRequest want req =>
      obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := count) (y := 1#usize)
        (by scalar_tac))
      rw [one] at hc1v
      simp only [hc1, bind_ok, hk1]
      exact rest c1 (by rw [hx]; simp [isGlobal, hc1v])
    all_goals (simp only [bind_ok, hk1]; exact rest count (by rw [hx]; simp [isGlobal]))

/-- `pending_global_replies` is `SshSpec.pendingGlobalReplies`: the calls
sent and awaiting a reply plus the global calls in both outgoing queues. -/
theorem pending_global_replies_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (lim : Limits s.settings) :
    ∃ v : Usize, step.Ssh.pending_global_replies bi wi ai s = ok v ∧
      v.val = SshSpec.pendingGlobalReplies (view m c s) := by
  have gout := wf.globalOut.1
  have gcap := wf.globalOut.2.1
  have rcap := wf.ready.2.1
  have tcap := wf.transportReady.2.1
  have c1 := wf.caps.globalOut
  have c2 := wf.caps.ready
  have c3 := wf.caps.transportReady
  have l1 := lim.global
  have l2 := lim.ready
  have l3 := lim.transport
  have z : (0#usize : Usize).val = 0 := rfl
  obtain ⟨v0, h0, hv0⟩ := global_loop0_spec s.ready (ringList s.ready) wf.ready _ s.global_out.len
    0#usize rfl (by simp only [z, Nat.sub_zero]; scalar_tac)
  obtain ⟨v1, h1, hv1⟩ := global_loop1_spec s.transport_ready (ringList s.transport_ready)
    wf.transportReady _ v0 0#usize rfl
    (by simp only [z, Nat.sub_zero, List.drop_zero] at hv0 ⊢
        have := List.countP_le_length (p := isGlobal) (l := ringList s.ready)
        scalar_tac)
  refine ⟨v1, ?_, ?_⟩
  · simp only [step.Ssh.pending_global_replies, ring.Ring.impl.len, bind_ok, h0, h1]
  · simp only [z, List.drop_zero] at hv0 hv1
    rw [hv1, hv0, SshSpec.pendingGlobalReplies]
    simp only [view, List.length_map, globalRequests_map]
    rw [gout]

/-- RFC 4254 section 4: `globalRequest` queues SSH_MSG_GLOBAL_REQUEST for
the peer. -/
theorem globalRequest_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (reply : Bool) (request : types.GlobalReq B) :
    StepRefines bi wi ai m c (.GlobalRequest reply request)
      (.globalRequest reply (globalReq m request)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  let x : types.Msg B N := .GlobalRequest reply request
  have hx : msg m x = .globalRequest reply (globalReq m request) := rfl
  have no : (s.closed = true ∨ ¬ (ringList s.ready).length < c.readyLimit ∨
      SshSpec.connectionActive (view m c s) = false ∨
      c.globalLimit ≤ SshSpec.pendingGlobalReplies (view m c s) ∨
      (c.codec.messageSendValid (msg m x) &&
        c.codec.sendFits (view m c s).sendMaterial (msg m x)) = false) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.globalRequest reply (globalReq m request)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.globalRequest reply (globalReq m request) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case globalRequest reply' request' live room service replyRoom sendValid fits =>
      simp only [SshSpec.Input.globalRequest.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      simp only [view] at live
      simp only [SshSpec.readyRoom, view, List.length_map] at room
      rw [hx] at h
      rcases h with h | h | h | h | h
      · simp_all
      · exact h room
      · simp_all
      · omega
      · simp_all
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_global_request, hc]) rfl
      (no (Or.inl hc))
  have room_eq := ready_room_spec bi wi ai c s wf ag
  by_cases room : (ringList s.ready).length < c.readyLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_global_request, hc, room_eq, room])
      rfl (no (Or.inr (Or.inl room)))
  have act := connection_active_spec bi wi ai m c s laws
  cases hact : SshSpec.connectionActive (view m c s)
  case false =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_global_request, hc, room_eq, room,
      act, hact]) rfl (no (Or.inr (Or.inr (Or.inl hact))))
  obtain ⟨p, hp, hpv⟩ := pending_global_replies_spec bi wi ai m c s wf r.limits
  by_cases full : c.globalLimit ≤ SshSpec.pendingGlobalReplies (view m c s)
  · have fullv : s.settings.global_limit.val ≤ p.val := by rw [hpv, ← ag.globalLimit]; exact full
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_global_request, hc, room_eq, room,
      act, hact, hp, fullv]) rfl (no (Or.inr (Or.inr (Or.inr (Or.inl full)))))
  have notFull : ¬ s.settings.global_limit.val ≤ p.val := by
    rw [hpv, ← ag.globalLimit]; exact full
  have sd := sendable_spec bi wi ai m c s laws x
  cases hsd : (c.codec.messageSendValid (msg m x) &&
      c.codec.sendFits (view m c s).sendMaterial (msg m x))
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_global_request, hc, room_eq, room,
      act, hact, hp, x, sd, hsd]) rfl (no (Or.inr (Or.inr (Or.inr (Or.inr hsd)))))
  have fits : (ringList s.ready).length < s.ready.slots.val.length := by
    have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
  obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.ready (ringList s.ready) wf.ready x fits
  refine taken (s' := { s with ready := r' }) (obs := .None) r
    (by simp [step.Ssh.step, step.Ssh.on_global_request, hc, room_eq, room, act, hact, hp, notFull,
      x, sd, hsd, hpush])
    { wf with ready := ringWf_of_holds hheld,
              caps := wf.caps.keep rfl rfl rfl rfl hlen rfl rfl rfl } rfl rfl ?_
  obtain ⟨sendValid, sendFits⟩ := Bool.and_eq_true_iff.mp hsd
  have st := SshSpec.Transition.step _ (.globalRequest reply (globalReq m request)) _ valid
    (SshSpec.EngineStep.globalRequest (view m c s) reply (globalReq m request)
      (by simpa [view] using hc) (by simpa [SshSpec.readyRoom, view] using room) hact
      (by omega) (by rw [← hx]; exact sendValid) (by rw [← hx]; exact sendFits))
  have after : view m c { s with ready := r' } =
      { view m c s with ready := (view m c s).ready ++
          [.globalRequest reply (globalReq m request)] } := by
    simp [view, ringList_of_holds hheld, x, msg]
  rw [after]
  simpa [observation, SshSpec.observe] using st

end SshRefines

#print axioms SshRefines.globalRequest_refines
#print axioms SshRefines.pending_global_replies_spec
