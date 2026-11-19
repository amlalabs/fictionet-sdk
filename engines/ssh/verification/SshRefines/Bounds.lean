import SshRefines.Steps
import SshNoticeCapacity

/-! # A related state's queues have room for what one step adds

A related spec state is reachable, so the spec's reachable bounds hold
(`SshSpec.Memory`). The engine's queues are built with those bounds
(`Caps`), so each push a step makes succeeds:

* `Rel.room`: in a live state the wire output is within its limit and the
  notices within theirs plus one, so the output has room for a farewell
  and a close, and the notices for one more;
* `Rel.kexRoom`: with no exchange running the transport queue holds no
  exchange packet, so it is within its limit and has room for a KEXINIT. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open View

variable {B N M A W : Type}

/-- Room for what a live step adds to the wire output and the notices. -/
structure Room (s : engine.Ssh B W A N M) : Prop where
  output : (ringList s.output).length + 2 ≤ s.output.slots.val.length
  notices : (ringList s.notices).length < s.notices.slots.val.length

theorem Rel.room {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    {a : SshSpec.State} (r : Rel m c s a) (live : s.closed = false) : Room s := by
  have out := SshSpec.Memory.reachable_output_bound r.reach
  have nts := SshSpec.Memory.reachable_notice_bound r.reach
  have hv := r.view
  subst hv
  unfold SshSpec.Memory.OutputBounded at out
  unfold SshSpec.Memory.NoticeBounded at nts
  have closed : (View.view m c s).closed = false := live
  rw [closed] at out nts
  simp only [View.view, List.length_map, Bool.false_eq_true, ↓reduceIte] at out nts
  have co := r.wf.caps.output
  have cn := r.wf.caps.notices
  have ao := r.agrees.outputLimit
  have an := r.agrees.noticeLimit
  exact ⟨by omega, by omega⟩

/-- With no exchange running, the transport queue has room for a KEXINIT. -/
theorem Rel.kexRoom {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    {a : SshSpec.State} (r : Rel m c s a) (idle : a.exchange = none) :
    (ringList s.transport_ready).length < s.transport_ready.slots.val.length := by
  obtain ⟨hk, hr, hn, _, _⟩ := SshSpec.Memory.reachable_kex r.reach
  have ordinary := SshSpec.Memory.reachable_transport_bound r.reach
  unfold SshSpec.Memory.TransportBounded at ordinary
  rw [idle] at hk hr hn
  simp only [SshSpec.Memory.owedKexinit, SshSpec.Memory.owedReply,
    SshSpec.Memory.owedNewkeys, Nat.le_zero] at hk hr hn
  have kex := SshSpec.Memory.count_kex a.transportReady
  have split := List.length_eq_countP_add_countP SshSpec.Memory.isKex (l := a.transportReady)
  have nonKex : a.transportReady.countP (fun x => ¬ SshSpec.Memory.isKex x) =
      a.transportReady.countP SshSpec.Memory.nonKex := by
    congr 1
  have hv := r.view
  subst hv
  simp only [View.view, List.length_map] at kex split nonKex ordinary hk hr hn ⊢
  have ct := r.wf.caps.transportReady
  have at' := r.agrees.transportLimit
  omega

end SshRefines
