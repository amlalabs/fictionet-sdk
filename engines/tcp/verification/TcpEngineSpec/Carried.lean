import TcpEngineSpec.SegmentCount
import TcpEngineSpec.IssRange
import TcpEngineSpec.SackFrame
import TcpEngineSpec.CarriedMore
import TcpEngineSpec.ScaleWord
import TcpEngineSpec.SynText
import TcpEngineSpec.PendingSyn
import TcpEngineSpec.SendOutDef

/-!
The machine carries its protocol invariants in `Mid` beside its
well-formedness. Each is kept by every step whose ISS lies in the engine's
cycle, so a core reads them through `Ready` with no premise of its own.
-/

namespace TcpSpec

/-- The invariants `Mid` carries for the cores: the peer's FIN only in a
state past it, the octets counted for the delayed ACK at most RCV.NXT,
the local MSS a 16-bit value, at most two unacknowledged full segments,
the sending ISS below SND.UNA, safe SACK history, and deferred output that
carries an ACK and is neither a reset nor a bare ACK, a bounded send scale,
text-free handshake queues, a bare retained SYN in PENDING, and word-sized MTUs. -/
def Tcb.Carried (t : Tcb) : Prop :=
  t.Opened ∧ t.Unacked ∧ t.localMss ≤ 65535 ∧ t.unackedSegments ≤ 2 ∧
    t.IssBelow ∧ t.SackSafe ∧ t.DeferredMore ∧ t.ScaleWord ∧ t.SynText ∧ t.PendingSyn ∧
    t.pathMtu < 2 ^ 32 ∧ (∀ s ∈ t.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32) ∧
    t.SendFacts

theorem Tcb.Carried.scaleWord {t : Tcb} (h : t.Carried) : t.ScaleWord :=
  h.2.2.2.2.2.2.2.1

theorem Tcb.Carried.synText {t : Tcb} (h : t.Carried) : t.SynText :=
  h.2.2.2.2.2.2.2.2.1

theorem Tcb.Carried.pendingSyn {t : Tcb} (h : t.Carried) : t.PendingSyn :=
  h.2.2.2.2.2.2.2.2.2.1

theorem Tcb.Carried.more {t : Tcb} (h : t.Carried) : t.More :=
  ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem Tcb.Carried.sendFacts {t : Tcb} (h : t.Carried) : t.SendFacts :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

/-- Moving the clock keeps them. -/
theorem advance_carried (t : Tcb) (time : Tick) (h : t.Carried) : (advance t time).Carried := h

end TcpSpec
