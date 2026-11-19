import TcpEngineSpec.Scoreboard
import TcpEngineSpec.AllowanceWord

/-!
# The definitions of TS2's send facts

`Tcb.SendOut` (moved here unchanged from SendShort.lean) and `Tcb.SendFacts`,
with no import of the shell, so that `Tcb.Carried` can carry them. The
facts are proved in SendShort.lean, SacksSep.lean, AllowanceWord.lean and
SendFacts.lean.
-/

namespace TcpSpec

set_option autoImplicit false


/-- RFC 9293 section 3.7.1: the send MSS and the peer's MSS fit the
16-bit MSS option. -/
def Tcb.MssWord (t : Tcb) : Prop :=
  t.congestion.mss ≤ 65535 ∧ ∀ m, t.peerMss = some m → m ≤ 65535

/-- Every queue entry and every deferred segment carries at most 65535
octets of text. -/
def Tcb.TextShort (t : Tcb) : Prop :=
  (∀ s ∈ t.outstanding, s.data.length ≤ 65535) ∧
    ∀ p ∈ t.deferredSegments, p.data.length ≤ 65535

/-- While the connection holds sequence space, or has anything outstanding
or deferred, SND.NXT is at least `2^32`. -/
def Tcb.SendHigh (t : Tcb) : Prop :=
  (holdsSequence t.state = true ∨ t.outstanding ≠ [] ∨ t.deferredSegments ≠ []) →
    2 ^ 32 ≤ t.sndNext

/-- The three facts together. -/
def Tcb.SendOut (t : Tcb) : Prop := t.MssWord ∧ t.TextShort ∧ t.SendHigh


/-- TS2's three send facts together: `Tcb.SendOut`, the separated SACK
scoreboard (`Tcb.SacksSep`) and `Tcb.AllowanceWord`. -/
def Tcb.SendFacts (t : Tcb) : Prop :=
  t.SendOut ∧ Scoreboard.Sep t.peerSacks ∧ t.AllowanceWord

end TcpSpec
