import SshRefines.Steps
import SshNoticeCapacity

/-! # Queue lengths of a related state fit in memory

A related spec state is reachable, so the spec's reachable bounds hold
(`SshSpec.Memory`): wire output within its limit plus two, notices within
theirs plus two, the transport queue within its limit plus three. With the
trusted settings' `Limits`, every such queue has room below the largest
`usize` for the entries one step adds. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open View

variable {B N M A W : Type}

/-- Room in the queues for what one step can add: the machine-integer
bridge for pushes. -/
structure Fits (a : SshSpec.State) : Prop where
  output : a.output.length + 2 < Usize.max
  notices : a.notices.length + 2 < Usize.max

theorem Rel.fits {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    {a : SshSpec.State} (r : Rel m c s a) : Fits a := by
  have out := SshSpec.Memory.reachable_output_bound r.reach
  have nts := SshSpec.Memory.reachable_notice_bound r.reach
  unfold SshSpec.Memory.OutputBounded at out
  unfold SshSpec.Memory.NoticeBounded at nts
  have lo := r.limits.output
  have ln := r.limits.notices
  rw [← r.agrees.outputLimit] at lo
  rw [← r.agrees.noticeLimit] at ln
  constructor
  · split at out <;> omega
  · split at nts <;> omega

theorem Rel.transportFits {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    {a : SshSpec.State} (r : Rel m c s a) : a.transportReady.length < Usize.max := by
  have len := SshSpec.Memory.reachable_transport_length r.reach
  have lt := r.limits.transport
  rw [← r.agrees.transportLimit] at lt
  omega

end SshRefines
