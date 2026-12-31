import IpLayer.Top.RingSize
import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Control.AnyStart

/-! # A stack that keeps four ICMP messages, whatever the program asked for

The program asked for sixteen, so IP was given twenty places. A stack that is full with four messages owed leaves the
next Echo Request alone, and the text allows that to no record of such a network. -/

open Aeneas Aeneas.Std Result
open IpLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {state : p.State} {o : Offsets} {start : PublicNetStart p state} {s : Settings}
  {log : List IpNativeRoutedEv}

/-- IP keeps as many places as the program asked for, whatever happens. -/
theorem ControlRun.ring {st : IpEvolvedState} (run : ControlRun s.ip (ipStart s) log st) : st.q.ring = s.messages := by
  obtain ⟨_, start, same⟩ := routedRuns_ring run.runs
  obtain ⟨-, -, -, -, -, -, -, -, made⟩ := start
  exact same.trans made

theorem keepsFour_refuted (made : MadeAsAsked o start s)
    (given : (_root_.Link.Calls.placesOf p.ip.messagesRef start.ipArenas.messages).length = 20)
    (owes : ∀ st, ControlRun s.ip (ipStart s) log st → st.q.messages ≤ 4) (packet : FictionetSpec.Ip.Host.Whole.Below) :
    ¬ IpBusy s.ip (ipStart s) log packet := by
  rintro ⟨st, run, full, -⟩
  have := run.ring
  have := made.messages
  have := owes st run
  omega

end StackAccept
