import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocExistingConn

/-! # TcpLayerTopCloseArriveTwRfc: HostReads after a received entry on a connection -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwRfc

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

/-! ## Section 4: `HostReads` and `AckDeadlinesOkCalls` for `TIME-WAIT` arrivals -/

open TcpLayerTopRecoverable TcpProtoSpec.Lookup in
/-- Append a single `.received x m` event (`xTag`) onto the active incarnation of record `nm`
(staying in `csSnoc`, whether `ended` stays `false` or flips to `true` via `.reset`). The
event meets the host's arrival rules after `L` (`hevok`), and the extended log meets the
connection's rules with the host's observations after the event (`hok`). -/
theorem hostReads_snoc_conn_received {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} (x : Tagged Message)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hxt : x.ev.time = some t)
    (hpair : TagOk c.pair x) (hnopen : x.ev.isOpen = false) (hcall : x.ev.openCall = none)
    (hevok : EvOk cs L (HostEv.conn nm x) (cfgOf secret).dropListenSynFin)
    (hnext : ended (TcpLayerTopRecoverable.extendLast c x.ev).toConn.proto = true →
      nextStart (TcpLayerTopRecoverable.extendLast c x.ev).toConn = .fresh)
    (htcb : ∀ p, p ∈ (stateOf (pre ++ [TcpLayerTopRecoverable.extendLast c x.ev])
        (TcpLayerTopRecoverable.total pre + c.own.length + 1) (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (TcpLayerTopRecoverable.total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ u, x.ev ≠ .entry (.wire (.closed u .handOff)))
    (issChange : TcpLayerTopRecoverable.HandoffIssChange L cs nm c
      (TcpLayerTopRecoverable.extendLast c x.ev))
    (hok : (TcpLayerTopRecoverable.extendLast c x.ev).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer (L ++ [HostEv.conn nm x]) (TcpLayerTopRecoverable.csSnoc cs nm pre c x.ev) nm
        (TcpLayerTopRecoverable.extendLast c x.ev))
      (hostHandedOff (L ++ [HostEv.conn nm x]) (TcpLayerTopRecoverable.csSnoc cs nm pre c x.ev) nm
        (TcpLayerTopRecoverable.extendLast c x.ev)))
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [TcpLayerTopRecoverable.extendLast c x.ev]))
    (notRebuilt : ∀ en, x.ev ≠ .rebuilt en := by
      intro _ h; first | cases h | simp (config := { zetaDelta := true }) at h) :
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm x])
      (TcpLayerTopRecoverable.csSnoc cs nm pre c x.ev) cookies := by
  have hlen : (subLog nm L).length = total pre + c.own.length := by
    have flattened := congrArg List.length (hR.1 nm hnm).ownEvents
    rw [hcs] at flattened
    simpa [total] using flattened
  have rules := hR.2
  obtain ⟨_, _, huniq, _, _, _, _⟩ := rules
  -- the record holds no TCB after the event that it did not hold before, and the
  -- records hold distinct TCBs before it
  have unique : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf (pre ++ [extendLast c x.ev]) ((subLog nm L).length + 1)
        (awaitsAt nm (L ++ [HostEv.conn nm x]))).tcbs →
      p ∉ (recordAt cs L nm').tcbs := by
    intro nm' p other heldAfter
    rw [awaitsAt_snoc nm nm x L hnopen, hlen] at heldAfter
    have old := htcb p heldAfter
    have atEnd := huniq L.length nm nm' p (Ne.symm other)
    rw [List.take_length] at atEnd
    apply atEnd
    unfold recordAt
    rw [hcs, hlen]
    exact old
  exact TcpLayerTopHandshakeHostLog.hostReads_snoc_existing_conn hR nm x pre c hnm hcs hnext hre
    hpair complete (fun u closes => (ordinary u closes).elim) issChange hok hevok
    (fun t0 la same => by rw [same] at hcall; simp [Ev.openCall] at hcall)
    (fun a member ta tb hta htb => by rw [hxt] at htb; cases htb; exact ht a member ta hta)
    unique
    (fun t0 l b r p same _ => by rw [same] at hcall; simp [Ev.openCall] at hcall) notRebuilt

#print axioms hostReads_snoc_conn_received

end TcpLayerTopCloseArriveTwRfc
