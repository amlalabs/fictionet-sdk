import LayerTcpAcceptance.CallAnswers

/-! # When PAWS refuses a segment

The form lets a reading of the log say that the connection does not use PAWS
(`Agreed.pawsEnabled := false`, `unused_paws_takes_it`); an old segment is then taken.
`PawsAndRetry` is the release theorem's statement with these rules, on every connection log of every
reading:

* RFC 7323 5.3, R1: a segment whose TSval is older than TS.Recent is refused, whatever the reading
  (`PawsExact`), unless TS.Recent is out of date (5.5): it must count for 24 days from its last
  recording, and may not once the connection was idle for more. That a connection with Timestamps
  always uses PAWS is our rule: the RFC says what to do "If the PAWS algorithm is used";
* the refused segment is answered by an ACK (5.3 R1) in less than 500 ms. The 500 ms are ours, an upper
  limit: this TCP answers at once, as Linux does (`a_refused_segment_is_answered_without_the_delay`).
  The pace of such answers may hold it back (`rfc/tcp/DEVIATIONS.md`, "Answers to unacceptable
  segments are paced per connection"), and the 500 ms do not count when the layer below did (`AckDeferredBelow`;
  that this lifts the limit is a departure, `rfc/tcp/DEVIATIONS.md`, "An ACK the layer below puts off has no
  0.5-second limit"). An old <SYN> in TIME-WAIT gets no answer: "Otherwise, silently drop the incoming SYN
  segment" (RFC 6191 2, `OldSynDropped`).

Why octets go again is not a clause of its own here. The form asks `RetransmitTimingOkFor`, with the late retry
for a smaller path that this host uses, of every connection of every reading, and `MeetsRfc` asks that a
reading exists: a host that sends octets again without a cause has none. `PawsAndRetryMutants` has such hosts.

To prove: `PawsAndRetry tcpTakes Tcp.settle Tcp.refit`. How many segments go before an ACK is not in it: the RFC
says "should", and this TCP sends more than one. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

section Rules

variable {Message : Type}

/-- After the log `p`, whose timestamp state is `c`, the arrival `x` has a TSval older than TS.Recent. -/
def OldStamp (a : Agreed) (p : List Event) (x : Rx) (c : TsConn) : Prop :=
  (peerSyn p).isSome = true ∧ tsOkNow a p = true ∧ tsState a p = some c ∧
    c.st.tsRecentValid = true ∧ x.seg.header.flags.rst = false ∧
    ∃ v, x.d.tsVal = some v ∧ lt32 v c.st.tsRecent = true

/-- PAWS refuses exactly the segments with an old TSval, while TS.Recent counts. -/
def PawsExact (a : Agreed) (tr : List Event) : Prop :=
  ∀ i x, tr[i]? = some (.received x) →
    (∀ c, OldStamp a (tr.take i) x c → x.t ≤ c.lastRecordMs + tsIdleLimitMs →
      x.d.verdict = .rejectSendAck ∧ x.d.action ≠ .process) ∧
    (x.d.verdict = .rejectSendAck →
      ∃ c, OldStamp a (tr.take i) x c ∧ x.t ≤ c.lastSegmentMs + tsIdleLimitMs)

/-- RFC 6191 2 drops the first <SYN> `x` that came in TIME-WAIT after `p`: it opens no new connection. -/
def OldSynDropped (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  timeWait a p = true ∧ x.seg.isInitialSyn = true ∧ rfc6191Honor x.d.timestampOffer a p x.seg = false

/-- The answer to `x` after `p` counts for the pace: a <SYN> on a synchronized connection outside
TIME-WAIT, or a segment without text, <SYN> or <FIN>. -/
def Paceable (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  ((x.seg.header.flags.syn && phase a p == .synchronized && !timeWait a p) ||
    (x.seg.data.isEmpty && !x.seg.header.flags.syn && !x.seg.header.flags.fin)) = true

/-- Every segment PAWS refused got an ACK of all octets received in order in less than 500 ms, or the
connection ended before that or by the segment itself (a SYN that opens it again). -/
def RefusalAnswered (cfg : LocalConfig) (log : List (CallsEv Message)) (nm : Nat) (a : Agreed)
    (tr : List Event) : Prop :=
  ∀ i x, tr[i]? = some (.received x) → x.d.verdict = .rejectSendAck →
    let soon (t : Nat) : Prop := t < x.t + ackDelayMs ∨ AckDeferredBelow log nm x
    (x.d.action = .dropSilent ∧
      ((Paceable a (tr.take i) x ∧ invalidAckPaced cfg a (tr.take i) x.t = true) ∨
        OldSynDropped a (tr.take i) x)) ∨
    (∃ k t, i < k ∧ tr[k]? = some (.sent t) ∧ soon t.t ∧ t.seg.header.flags.ack = true ∧
      t.seg.header.flags.rst = false ∧ le32 x.d.rcvNxt t.seg.header.ack = true) ∨
    ∃ k e, i ≤ k ∧ tr[k]? = some e ∧ soon e.time ∧ ended (tr.take (k + 1)) = true

end Rules

/-- `settleForm` with a finished log in which every segment PAWS refused was answered. -/
noncomputable def pawsForm {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (c : TcpInit M Bf Rn Rw Ow) :=
  let base := settleForm (c.host mem) c.key c.cookieKey c.deviceMtu.val
  { base with
    Finished := fun l => base.Finished l ∧ ∀ cs, Reads mem c l cs →
      ∀ nm ∈ names (toHostLog (project l)), ∀ i ∈ cs nm,
        RefusalAnswered (tcpLocalConfigOf (((c.host mem).after l).receive_bytes nm) c.deviceMtu.val c.key) (project l) nm
          i.agreed (proj (entries i.log)) }

/-- The layer `takes` with the settlements `settle` and `refit` meets RFC 9293, PAWS refuses what RFC 7323 says on
every reading, and answers it. -/
def PawsAndRetry
    (takes : ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
      fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr Unit)
    (settle : Settle) (refit : Refit) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (_ : TcpStorageLaws mem)
    (_ : Counts mem),
    ∃ Rel : TcpInit M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop,
      Starts (startTcp mem) Rel ∧
      ∀ memoryOf c, MeetsRfc (takes mem) (settlesBy mem memoryOf c.deviceMtu.val settle refit)
          (pawsForm mem c) tcpReadingWithSettle
          TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (Rel c)
          (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val)) ∧
        ∀ s l h, Rel c s l h → ∀ cs, Reads mem c l cs →
          ∀ nm ∈ names (toHostLog (project l)), ∀ i ∈ cs nm,
            PawsExact i.agreed (proj (entries i.log))

end TcpLayerAcceptance
