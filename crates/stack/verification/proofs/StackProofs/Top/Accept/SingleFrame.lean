import StackProofs.Acceptance.PublicProfile
import StackProofs.Top.Glue.PollPublicIngressSingleRun

/-! # The frame that `poll_ingress_single` reads is what the device lends -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile}

/-- The one frame that `poll_ingress_single` reads is what the device lends. -/
theorem single_frame_unique {before after after' : p.State} {timestamp eff eff' : fictionet_core.Time}
    {timed cfg timed' cfg' : p.Iface} {acquiring active acquiring' active' : Bool} {ready ready' : p.State}
    {frame frame' : Option (Slice U8)} {answer answer' : iface.PollIngressSingleResult}
    (one : IngressSingleRun p.driver p.tcp p.udp timestamp before eff timed cfg acquiring active ready frame answer after)
    (two : IngressSingleRun p.driver p.tcp p.udp timestamp before eff' timed' cfg' acquiring' active' ready' frame' answer'
        after') :
    frame = frame' := by
  have lends {acquiring active} {ready : p.State} {frame answer out}
      (receive : IngressSingleReceive p.driver p.tcp p.udp acquiring active eff ready frame answer out) :
      ∃ dev, p.driver.receive ready.dev eff = ok (frame, dev) := by
    cases receive with | empty receive | frame receive => exact ⟨_, receive⟩
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (one.advance.symm.trans two.advance)
  obtain ⟨_, first⟩ := lends one.receive
  obtain ⟨_, second⟩ := lends two.receive
  rw [one.device] at first
  rw [two.device] at second
  exact (Library.ok_pair_inj (first.symm.trans second)).1

end StackAccept
