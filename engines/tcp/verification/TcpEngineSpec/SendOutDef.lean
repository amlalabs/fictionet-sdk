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


/-- RFC 6298 section 3 (Karn's count): no entry of the retransmission queue
was sent more often than one before it, and each was sent at least once,
so the head after an acknowledgment was sent at most as often as the head
before (T0 07:44, ruling 1). -/
def Tcb.SentOrder (t : Tcb) : Prop :=
  t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions) ∧
    ∀ s ∈ t.outstanding, 1 ≤ s.transmissions

/-- RFC 9293 sections 3.8.5 and 3.10.2: in the five states before
ESTABLISHED (CLOSED, PENDING, LISTEN, SYN-SENT, SYN-RECEIVED) a send urgent
pointer lies in the queued text, between SND.NXT and its end. SEND data
queued before the connection is ESTABLISHED keeps its urgent mark, and the
SYN moves the pointer with it (`startSyn`). T0 07:44, ruling 2. -/
def Tcb.UpQueued (t : Tcb) : Prop :=
  beforeEstablished t.state = true → ∀ u, t.sndUp = some u →
    t.sndNext ≤ u ∧ u ≤ t.sndNext + t.unsent.length

/-- The send facts together: `Tcb.SendOut`, the separated SACK scoreboard
(`Tcb.SacksSep`), `Tcb.AllowanceWord`, the queue's order of counts
(`Tcb.SentOrder`) and the send urgent pointer before ESTABLISHED
(`Tcb.UpQueued`). -/
def Tcb.SendFacts (t : Tcb) : Prop :=
  t.SendOut ∧ Scoreboard.Sep t.peerSacks ∧ t.AllowanceWord ∧ t.SentOrder ∧ t.UpQueued

theorem Tcb.SendFacts.allowance {t : Tcb} (h : t.SendFacts) : t.AllowanceWord := h.2.2.1

theorem Tcb.SendFacts.sentOrder {t : Tcb} (h : t.SendFacts) : t.SentOrder := h.2.2.2.1

theorem Tcb.SendFacts.upQueued {t : Tcb} (h : t.SendFacts) : t.UpQueued := h.2.2.2.2

end TcpSpec
