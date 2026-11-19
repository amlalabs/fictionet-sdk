import SshRefines.Service
import SshRefines.FlushService

/-! # A received global request (RFC 4254 section 4)

`queue_global_spec`: `queue_global` is `SshSpec.queueGlobal` of the view.
With no room configured a request is refused at once (a failure when a
reply is wanted); otherwise it waits for the application with a notice,
and a request that finds the queue full is left (`process` waits before
such a request, `requestFull`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- RFC 4254 section 4: `queue_global` is `SshSpec.queueGlobal` of the view. -/
theorem queue_global_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c)
    (laws : Laws bi wi ai m c s.world)
    (ready : (ringList s.ready).length < s.ready.slots.val.length)
    (notices : (ringList s.notices).length < s.notices.slots.val.length)
    (reply : Bool) (request : types.GlobalReq B) :
    ∃ s', connection.Ssh.queue_global bi wi ai s reply request = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.queueGlobal c (view m c s) reply (globalReq m request) := by
  have hlen : s.global_in.len.val = (ringList s.global_in).length := wf.globalIn.1
  have cap : s.global_in.slots.val.length = s.settings.global_limit.val := wf.caps.globalIn
  unfold connection.Ssh.queue_global SshSpec.queueGlobal
  by_cases hz : s.settings.global_limit = 0#usize
  · have cz : c.globalLimit = 0 := by rw [ag.globalLimit, hz]; rfl
    simp only [hz, ↓reduceIte, cz]
    cases reply
    · exact ⟨s, by simp, wf, Keeps.refl s, by simp⟩
    · obtain ⟨r1, hp1, hh1, hl1⟩ := push_spec s.ready _ wf.ready types.Msg.RequestFailure ready
      refine ⟨{ s with ready := r1 }, by simp [hp1],
        { wf with ready := ringWf_of_holds hh1,
                  caps := wf.caps.keep rfl rfl rfl rfl hl1 rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
      simp [view, ringList_of_holds hh1, msg]
  · have cz : c.globalLimit ≠ 0 := by
      rw [ag.globalLimit]
      intro h
      exact hz (UScalar.eq_of_val_eq (by simpa using h))
    simp only [hz, ↓reduceIte, cz, ring.Ring.impl.len, bind_ok]
    by_cases full : s.global_in.len ≥ s.settings.global_limit
    · have no : ¬ (view m c s).globalIn.length < c.globalLimit := by
        simp only [view, List.length_map, ag.globalLimit]
        scalar_tac
      simp only [full, ↓reduceIte, no]
      exact ⟨s, rfl, wf, Keeps.refl s, rfl⟩
    · have yes : (view m c s).globalIn.length < c.globalLimit := by
        simp only [view, List.length_map, ag.globalLimit]
        scalar_tac
      have room : (ringList s.global_in).length < s.global_in.slots.val.length := by
        rw [cap]; scalar_tac
      obtain ⟨r1, hp1, hh1, hl1⟩ := push_spec s.global_in _ wf.globalIn
        ({ want_reply := reply, request } : engine.PendingGlobal B) room
      obtain ⟨r2, hp2, hh2, hl2⟩ := push_spec s.notices _ wf.notices
        (types.Notice.Global request) notices
      simp only [full, ↓reduceIte, yes, globalReq_clone laws, bind_ok, hp1, hp2]
      refine ⟨_, rfl,
        { wf with notices := ringWf_of_holds hh2, globalIn := ringWf_of_holds hh1,
                  caps := wf.caps.keep rfl rfl hl2 rfl rfl rfl hl1 rfl }, ⟨rfl, rfl⟩, ?_⟩
      simp [view, ringList_of_holds hh1, ringList_of_holds hh2, pendingGlobal, notice]

end SshRefines

#print axioms SshRefines.queue_global_spec
