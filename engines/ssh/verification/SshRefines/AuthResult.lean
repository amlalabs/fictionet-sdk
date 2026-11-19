import SshRefines.Continue
import SshRefines.Transport

/-! # Authentication replies (RFC 4252 sections 5, 5.1, 7-9)

`auth_reply_spec`: `auth_reply` is `SshSpec.authReply` of the view: one
reply queued in `ready`, the exchange busy until it is sent.
`auth_result_spec`: `auth_result` is `SshSpec.authResult` of the view: a
successful method still needed is recorded, then SUCCESS when a plan is
complete and otherwise FAILURE with the methods that can continue and
whether this method succeeded.

Machine limits (owner decision 1), on the spec state: the plans of the
user and service fit in memory (`PlansFit`), and for a success the list of
completed methods can grow by one (`grow`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- RFC 4252 sections 5, 5.1: `auth_reply` queues the reply and marks the
request answered (`SshSpec.authReply`). -/
theorem auth_reply_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s)
    (room : (ringList s.ready).length < s.ready.slots.val.length)
    (x : types.Msg B N) (continuation : Bool) :
    ∃ s', auth.Ssh.auth_reply bi wi ai s x continuation = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      s'.auth.user = s.auth.user ∧ s'.auth.service = s.auth.service ∧
      view m c s' = SshSpec.authReply (view m c s) (msg m x) continuation := by
  obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.ready _ wf.ready x room
  refine ⟨{ s with ready := r', auth := { s.auth with busy := true, continuation } }, ?_,
    { wf with ready := ringWf_of_holds hheld,
              caps := wf.caps.keep rfl rfl rfl rfl hlen rfl rfl rfl }, ⟨rfl, rfl⟩, rfl, rfl, ?_⟩
  · simp [auth.Ssh.auth_reply, hpush]
  · simp [view, ringList_of_holds hheld, SshSpec.authReply, authentication]

/-- RFC 4252 sections 5.1, 7-9: `auth_result` is `SshSpec.authResult` of
the view. `tried` is the spec's name of the method tried; a success names
the method the Rust records. -/
theorem auth_result_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (fits : PlansFit c (m.bytes s.auth.user) (m.bytes s.auth.service))
    (room : (ringList s.ready).length < s.ready.slots.val.length)
    (method : Option types.Method) (success : Bool) (tried : Ssh.Bytes)
    (named : success = true → method.map View.method = some tried)
    (grow : success = true → (authentication m s.auth).completed.length < Usize.max) :
    ∃ s', auth.Ssh.auth_result bi wi ai s method success = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.authResult c (view m c s) tried success := by
  have va : (view m c s).auth = authentication m s.auth := rfl
  cases success
  · obtain ⟨ms, hms, _, hmsv⟩ := can_continue_spec bi wi ai m c s laws fits
    obtain ⟨s', h, w, k, _, _, v⟩ := auth_reply_spec bi wi ai m c s wf room
      (.UserauthFailureMethods ms false) false
    refine ⟨s', ?_, w, k, ?_⟩
    · simp [auth.Ssh.auth_result, hms, h]
    · rw [v]
      simp [SshSpec.authResult, msg, hmsv, va]
  · obtain ⟨km, rfl, rfl⟩ : ∃ km, method = some km ∧ View.method km = tried := by
      have := named rfl
      cases method with
      | none => simp at this
      | some km => exact ⟨km, rfl, by simpa using this⟩
    have needed := method_needed_spec bi wi ai m c s laws fits km
    -- The state once a needed method is recorded.
    have record : ∃ s1, (do
          let b ← auth.Ssh.method_needed bi wi ai s km
          if b then
            let v ← alloc.vec.Vec.push s.auth.completed km
            ok { s with auth := { s.auth with completed := v } }
          else ok s) = ok s1 ∧ Wf s1 ∧ Keeps s s1 ∧ s1.ready = s.ready ∧
          s1.auth.user = s.auth.user ∧ s1.auth.service = s.auth.service ∧
          view m c s1 = (if SshSpec.methodNeeded c (view m c s).auth (View.method km) then
            { view m c s with auth := { (view m c s).auth with
                completed := (view m c s).auth.completed ++ [View.method km] } }
            else view m c s) := by
      rw [needed, bind_ok, va]
      cases hb : SshSpec.methodNeeded c (authentication m s.auth) (View.method km)
      · exact ⟨s, rfl, wf, Keeps.refl s, rfl, rfl, rfl, by simp⟩
      · have lt : s.auth.completed.val.length < Usize.max := by
          simpa [authentication] using grow rfl
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (alloc.vec.Vec.push_spec s.auth.completed km lt)
        refine ⟨{ s with auth := { s.auth with completed := v } }, ?_,
          { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩, rfl,
          rfl, rfl, ?_⟩
        · simp [hv]
        · simp [view, authentication, hvv]
    obtain ⟨s1, h1, wf1, k1, ready1, user1, service1, v1⟩ := record
    have fits1 : PlansFit c (m.bytes s1.auth.user) (m.bytes s1.auth.service) := by
      rw [user1, service1]; exact fits
    have room1 : (ringList s1.ready).length < s1.ready.slots.val.length := by
      rw [ready1]; exact room
    have laws1 : Laws bi wi ai m c s1.world := by rw [k1.world]; exact laws
    have va1 : (view m c s1).auth = authentication m s1.auth := rfl
    have complete := auth_complete_spec bi wi ai m c s1 laws1 fits1
    unfold SshSpec.authResult
    simp only [Bool.true_and]
    rw [← v1]
    have pre : auth.Ssh.auth_result bi wi ai s (some km) true =
        (do
          let b ← auth.Ssh.auth_complete bi wi ai s1
          if b then auth.Ssh.auth_reply bi wi ai s1 types.Msg.UserauthSuccess false
          else
            let methods ← auth.Ssh.can_continue bi wi ai s1
            auth.Ssh.auth_reply bi wi ai s1 (types.Msg.UserauthFailureMethods methods true)
              false) := by
      unfold auth.Ssh.auth_result
      simp only [↓reduceIte]
      rw [h1, bind_ok]
    rw [pre, complete, bind_ok, va1]
    cases hc : SshSpec.authComplete c (authentication m s1.auth)
    · obtain ⟨ms, hms, _, hmsv⟩ := can_continue_spec bi wi ai m c s1 laws1 fits1
      obtain ⟨s', h, w, k, _, _, v⟩ := auth_reply_spec bi wi ai m c s1 wf1 room1
        (.UserauthFailureMethods ms true) false
      refine ⟨s', ?_, w, k1.trans k, ?_⟩
      · simp [hms, h]
      · rw [v]
        simp [msg, hmsv]
    · obtain ⟨s', h, w, k, _, _, v⟩ := auth_reply_spec bi wi ai m c s1 wf1 room1
        .UserauthSuccess false
      refine ⟨s', ?_, w, k1.trans k, ?_⟩
      · simp [h]
      · rw [v]
        simp [msg]

end SshRefines

#print axioms SshRefines.auth_reply_spec
#print axioms SshRefines.auth_result_spec
