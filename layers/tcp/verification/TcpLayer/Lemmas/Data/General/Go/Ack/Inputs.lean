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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The old log's ACK deadlines for the Go inputs (`TcpLayerTopDataGeneralGoAckInputs`)

`TcpLayerTopDataGeneralGoAdvReact.goStep_adv` (ESTABLISHED, its `hfresh`),
`TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs` (CLOSING, LAST-ACK, its
third conjunct) and `TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs`
(SYN-RECEIVED, "the ACK deadlines of the old log") all name the ACK deadlines
of the selected row's last log before the arrival. RFC 9293 section 3.8.6.3
(MUST-40): "the delay MUST be less than 0.5 seconds"; RFC 1122 section
4.2.3.2 is the same rule.

* `old_ack_deadlines`: from `Recoverable` before the call, every owed ACK of
  the selected row's last log whose deadline has passed at the call's clock
  was sent before its deadline, or the layer below deferred the record inside
  the ACK's window (`AckDeferredBelow`, RFC 1122 section 2.3.2.2: the ACK
  stays owed and `FinishedAckOkCalls` still requires it).

This is the input as the three users take it (each allows the deferral). The
strict form without the deferral is false for the code: a row whose ACK the
link layer held (`Sending::Later`, `Tcp::deferred_chosen`) keeps processing
arrivals (`arrive` keeps `COLD_DEFERRED`), and an arrival 500 ms after the
owed segment finds no ACK sent before the deadline while the log is still
`Recoverable`. The users carry the deferral across the step
(`TcpLayerTopDataGeneralGo.ackDeadlines_snoc_rx_at_t`,
`TcpLayerTopDataGeneralGoReact.ackDeadlines_append_burst_at_t`) into
`ProcOut.acks`, which `TcpLayerTopDataGeneralProcHost`'s `hack'` passes to
`TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step`'s `hmod_live`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoAckInputs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **The old log's ACK deadlines** (RFC 9293 section 3.8.6.3 MUST-40, RFC
1122 section 4.2.3.2), for a live row: from `Recoverable` at the call's clock,
every arrival of the row's last log that owes an ACK whose 500 ms deadline
has passed at the call's clock was acknowledged by a send before the
deadline, or the layer below deferred the record inside the ACK's window
(`AckDeferredBelow`). -/
theorem old_ack_deadlines {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c) (hcl : c.state ≠ .Closed)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r := by
  intro hrec idx r hi hn hle
  have ht : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  obtain ⟨-, -, hlive⟩ := TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
    hrel.clock_inv hR hRows ht hrec
  have hact : ActiveRowInc deviceMtu mem laws s cs l at_ c inc :=
    ⟨hslot, hcl, by rw [hcs_nm]; simp, hmatch0⟩
  rcases hlive at_ c inc hact idx r hi hn with ⟨k, tx, hik, hk, htx, hacks⟩ | hlt | hdef
  · rcases htx with htx | hdef
    · exact Or.inl ⟨k, tx, hik, (List.getElem?_eq_some_iff.mp hk).1, hk, htx, hacks⟩
    · exact Or.inr hdef
  · omega
  · exact Or.inr hdef

#print axioms old_ack_deadlines

end TcpLayerTopDataGeneralGoAckInputs
