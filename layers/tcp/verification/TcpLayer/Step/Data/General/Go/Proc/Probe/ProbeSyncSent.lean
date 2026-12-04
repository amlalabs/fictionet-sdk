import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Probe.ZwpOfProbeSync
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoProcAlive

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoProcProbe

theorem effProbeSent_snoc_nonSent (a : Agreed) (p : List Event) (e : Event)
    (he : ∀ x, e ≠ .sent x) : effProbeSent a (p ++ [e]) = effProbeSent a p := by
  unfold effProbeSent
  rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.any_append]
  cases e with
  | sent x => exact absurd rfl (he x)
  | _ => simp [isEffProbeEv]

theorem effProbeSent_proc (a : Agreed) (p ws : List Event) (x : Rx) (hws : CwndOnly ws) :
    effProbeSent a (p ++ [.received x] ++ ws) = effProbeSent a p := by
  rw [of_cwnd (effProbeSent a)
    (fun p t => effProbeSent_snoc_nonSent a p (.cwndReduced t) (fun _ h => by cases h)) _ ws hws]
  exact effProbeSent_snoc_nonSent a p (.received x) (fun _ h => by cases h)

variable {Bf Rn : Type}

/-- **`ProbeSync` of a processed ACK arrival's row.** `c` is the row before
the arrival with its record against `inc`; `c'` the row after the run, `es`
the reaction entries. The run keeps `probe_seen` (`hseen`) and either keeps
`probe_answered` or marks it answered on a row that had seen a probe
(`hans`, `zwp_acked`). -/
theorem probeSync_proc {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hold : ProbeSync c inc) (hft : HasFourTuple c.state)
    (hws : CwndOnly (proj es))
    (hseen : c'.retrans.probe_seen = c.retrans.probe_seen)
    (hans : c'.probe_answered = c.probe_answered ∨
      (c'.probe_answered = .Yes ∧ c.retrans.probe_seen = true)) :
    ProbeSync c' (procInc inc (Entry.received x m :: es)) := by
  intro _
  obtain ⟨iff0, ans0⟩ := hold hft
  have hproto := proto_procInc inc x m es
  have hagreed : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  rw [hproto, hagreed, effProbeSent_proc _ _ _ x hws, hseen]
  refine ⟨iff0, fun hy => ?_⟩
  rcases hans with same | ⟨_, seen⟩
  · exact ans0 (same ▸ hy)
  · exact seen

#print axioms probeSync_proc

/-! ## Producers for the other steps -/

/-- A row without a four-tuple carries the record. -/
theorem probeSync_of_not_four {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple c.state) : ProbeSync c inc := fun four => absurd four h

/-- A fresh incarnation (`start_sending` clears `probe_seen`, `start_idle`
clears `probe_answered`) whose log has no effective probe. -/
theorem probeSync_fresh {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hseen : c.retrans.probe_seen = false) (hans : c.probe_answered = .No)
    (hlog : effProbeSent inc.agreed inc.proto = false) : ProbeSync c inc := by
  intro _
  rw [hseen, hlog, hans]
  exact ⟨Iff.rfl, fun h => by cases h⟩

/-- A step that keeps both marks, the state's four-tuple and the log's
probes keeps the record. -/
theorem probeSync_of_same {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hold : ProbeSync c inc) (hstate : HasFourTuple c'.state → HasFourTuple c.state)
    (hseen : c'.retrans.probe_seen = c.retrans.probe_seen)
    (hans : c'.probe_answered = c.probe_answered)
    (hlog : effProbeSent inc'.agreed inc'.proto = effProbeSent inc.agreed inc.proto) :
    ProbeSync c' inc' := by
  intro four
  rw [hseen, hans, hlog]
  exact hold (hstate four)

/-- A send appends one effective probe exactly when its segment is one. -/
theorem effProbeSent_snoc_sent (a : Agreed) (p : List Event) (x : Tx) :
    effProbeSent a (p ++ [.sent x]) = (effProbeSent a p || isEffProbe a p x.seg) := by
  unfold effProbeSent
  rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.any_append]
  simp [isEffProbeEv]

/-- **The send producer.** A send that marks `probe_seen` exactly when its
segment is an effective probe (`hseen`, with `z` the native test: text sent
while the window is zero), clears the answer when it marks (`hans`), and
appends that segment to the log (`hlog`). -/
theorem probeSync_sent {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {z : Bool}
    (hold : ProbeSync c inc) (hstate : HasFourTuple c'.state → HasFourTuple c.state)
    (hseen : c'.retrans.probe_seen = (c.retrans.probe_seen || z))
    (hans : c'.probe_answered = .Yes → c.probe_answered = .Yes)
    (hlog : effProbeSent inc'.agreed inc'.proto = (effProbeSent inc.agreed inc.proto || z)) :
    ProbeSync c' inc' := by
  intro four
  obtain ⟨iff0, ans0⟩ := hold (hstate four)
  rw [hseen, hlog, Bool.or_eq_true, Bool.or_eq_true]
  refine ⟨⟨fun h => h.elim (fun s => Or.inl (iff0.mp s)) Or.inr,
    fun h => h.elim (fun s => Or.inl (iff0.mpr s)) Or.inr⟩, fun hy => Or.inl (ans0 (hans hy))⟩

#print axioms probeSync_sent

end TcpLayerTopDataGeneralGoProcProbe
