import TcpLayer.Lemmas.Data.EcnRefused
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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard

/-! # The log observers `RowReads` reads (`TcpLayerTopRowReadsLog`)

The clauses of `RowReads` read the record's log through a few groups of observers, `RObs`;
`RObs.Kept o inc inc'` says a step from log `inc` to `inc'` keeps group `o` (the observers
are unchanged, or what the clauses read of them stays true). `TcpLayerTopRowReadsFrame`
names the groups each clause reads (`Clause.logReads`). The lemmas here give the kept groups
for the common steps: the same log, a log whose events are kept, a quiet event appended.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowReads

/-- A group of log observers read by clauses of `RowReads`. -/
inductive RObs where
  | owed | bytes | syns | ts | ecnMark | ecnRefused | challenge | probes | ourSyn | peerIrs | crossingAck
  | awaitedLog | ect | synHead | reduction | lost | created
  deriving DecidableEq, Repr

/-- The step from the log `inc` to the log `inc'` keeps group `o`: the
observers are unchanged, or (for the monotone ones) what the clauses read of
them stays true. -/
def RObs.Kept (deviceMtu : Aeneas.Std.U32) (inc inc' : Inc Msg) : RObs → Prop
  | .owed => owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto
  | .bytes => ∀ t, bytesSent inc'.proto t = bytesSent inc.proto t
  | .syns =>
    ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
      passiveOpen inc'.proto = passiveOpen inc.proto
  | .ts => tsState inc'.agreed inc'.proto = tsState inc.agreed inc.proto
  | .ecnMark => TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true
  | .ecnRefused =>
    TcpProtoSpec.ecnRefused inc.proto = false → TcpProtoSpec.ecnRefused inc'.proto = false
  | .challenge =>
    ∀ (rb : Usize) (key : Std.Array U8 32#usize) (w : Nat),
      TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc.agreed
          (entries inc.log) w ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc'.agreed
          (entries inc'.log) w
  | .probes => TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc'.agreed inc'.proto = TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto
  | .ourSyn => ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), OurSynIss r inc.proto → OurSynIss r inc'.proto
  | .peerIrs => ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), PeerSynIrs r inc.proto → PeerSynIrs r inc'.proto
  | .crossingAck => crossingAckSeen inc'.proto = crossingAckSeen inc.proto
  | .awaitedLog => AwaitedLogOk inc.proto → AwaitedLogOk inc'.proto
  | .ect => ectEver inc'.proto = ectEver inc.proto
  | .synHead => TcpLayerTopRowSynUnacked.SynAckOwedHead inc → TcpLayerTopRowSynUnacked.SynAckOwedHead inc'
  | .reduction =>
    lastReductionOffset inc.agreed (entries inc.log) = none →
      lastReductionOffset inc'.agreed (entries inc'.log) = none
  | .lost => synLost inc'.proto = synLost inc.proto
  | .created => ∀ e ∈ entries inc.log, e.creates = true → e ∈ entries inc'.log

/-- Every group is kept by a log and itself. -/
theorem RObs.kept_refl (o : RObs) (inc : Inc Msg) : o.Kept deviceMtu inc inc := by
  cases o
  case owed => exact rfl
  case bytes => show ∀ t, bytesSent inc.proto t = bytesSent inc.proto t; exact fun _ => rfl
  case syns => exact ⟨rfl, rfl, rfl⟩
  case ts => exact rfl
  case ecnMark => exact id
  case ecnRefused => exact id
  case challenge =>
    show ∀ (rb : Usize) (key : Std.Array U8 32#usize) (w : Nat), _ ≤ _
    exact fun _ _ _ => Nat.le_refl _
  case probes => exact rfl
  case ourSyn =>
    show ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), OurSynIss r inc.proto → OurSynIss r inc.proto
    exact fun _ _ _ h => h
  case peerIrs =>
    show ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), PeerSynIrs r inc.proto → PeerSynIrs r inc.proto
    exact fun _ _ _ h => h
  case crossingAck => exact rfl
  case awaitedLog => exact id
  case ect => exact rfl
  case synHead => exact id
  case reduction => exact id
  case lost => exact rfl
  case created => exact fun _ there _ => there

/-- A step that leaves the log as it was keeps every group. -/
theorem RObs.kept_of_eq {inc inc' : Inc Msg} (e : inc' = inc) (os : List RObs) :
    ∀ o ∈ os, o.Kept deviceMtu inc inc' := by
  intro o _
  rw [e]
  exact o.kept_refl inc

/-- No group is claimed kept (a step that proves every clause reading the log). -/
theorem RObs.kept_nil {inc inc' : Inc Msg} : ∀ o ∈ ([] : List RObs), o.Kept deviceMtu inc inc' :=
  fun _ h => absurd h List.not_mem_nil

/-- Every group. -/
def RObs.all : List RObs :=
  [.owed, .bytes, .syns, .ts, .ecnMark, .ecnRefused, .challenge, .probes, .ourSyn, .peerIrs,
    .crossingAck, .awaitedLog, .ect, .synHead, .reduction, .lost, .created]

/-- The groups that read only the Agreed and the protocol events. -/
def RObs.protoGroups : List RObs :=
  [.owed, .bytes, .syns, .ts, .ecnMark, .ecnRefused, .probes, .ourSyn, .peerIrs, .crossingAck,
    .awaitedLog, .ect, .synHead, .lost]

/-- A step that keeps the Agreed and the protocol events keeps every group
reading only those. -/
theorem RObs.kept_of_proto {inc inc' : Inc Msg} (hag : inc'.agreed = inc.agreed)
    (hp : inc'.proto = inc.proto) : ∀ o ∈ RObs.protoGroups, o.Kept deviceMtu inc inc' := by
  intro o ho
  cases o
  case owed => show owedReplies inc'.agreed inc'.proto = _; rw [hag, hp]
  case bytes => show ∀ t, bytesSent inc'.proto t = bytesSent inc.proto t; intro t; rw [hp]
  case syns =>
    show ourSyns inc'.proto = _ ∧ peerSyns inc'.proto = _ ∧ passiveOpen inc'.proto = _
    rw [hp]; exact ⟨rfl, rfl, rfl⟩
  case ts => show tsState inc'.agreed inc'.proto = _; rw [hag, hp]
  case ecnMark => show _ → TcpProtoSpec.ecnMayMark inc'.proto = true; rw [hp]; exact id
  case ecnRefused => show _ → TcpProtoSpec.ecnRefused inc'.proto = false; rw [hp]; exact id
  case challenge => exact absurd ho (by decide)
  case probes => show TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc'.agreed inc'.proto = _; rw [hag, hp]
  case ourSyn =>
    show ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), OurSynIss r inc.proto → OurSynIss r inc'.proto
    rw [hp]; exact fun _ _ _ h => h
  case peerIrs =>
    show ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), PeerSynIrs r inc.proto → PeerSynIrs r inc'.proto
    rw [hp]; exact fun _ _ _ h => h
  case crossingAck => show crossingAckSeen inc'.proto = _; rw [hp]
  case awaitedLog => show _ → AwaitedLogOk inc'.proto; rw [hp]; exact id
  case ect => show ectEver inc'.proto = _; rw [hp]
  case synHead =>
    show TcpLayerTopRowSynUnacked.SynAckHeadLog inc.agreed inc.proto →
      TcpLayerTopRowSynUnacked.SynAckHeadLog inc'.agreed inc'.proto
    rw [hag, hp]; exact id
  case reduction => exact absurd ho (by decide)
  case lost => show synLost inc'.proto = _; rw [hp]
  case created => exact absurd ho (by decide)

/-- Appending entries to the log keeps the challenge ACK counts. -/
theorem RObs.challenge_of_append {inc inc' : Inc Msg} (hag : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ es) :
    RObs.challenge.Kept deviceMtu inc inc' := by
  show ∀ (rb : Usize) (key : Std.Array U8 32#usize) (w : Nat), _ ≤ _
  intro rb key w
  rw [hag, hlog]
  exact TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ es _

/-- Appending entries that record no reduction keeps a log with no reduction. -/
theorem RObs.reduction_of_append {inc inc' : Inc Msg} (hag : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, NoRedEntry e) : RObs.reduction.Kept deviceMtu inc inc' := by
  show lastReductionOffset inc.agreed (entries inc.log) = none →
    lastReductionOffset inc'.agreed (entries inc'.log) = none
  intro h
  rw [hag, hlog]
  exact lastReductionOffset_append_noRed _ _ es h quiet

/-- A step that appends entries with no protocol event and no reduction (a
timer or call entry) keeps every group. -/
theorem RObs.kept_of_quiet {inc inc' : Inc Msg} (hag : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ es)
    (hp : inc'.proto = inc.proto) (quiet : ∀ e ∈ es, NoRedEntry e) :
    ∀ o ∈ RObs.all, o.Kept deviceMtu inc inc' := by
  intro o _
  cases o
  case challenge => exact RObs.challenge_of_append hag es hlog
  case reduction => exact RObs.reduction_of_append hag es hlog quiet
  case created => exact created_of_append es hlog
  all_goals exact RObs.kept_of_proto hag hp _ (by decide)

/-- A step that appends one protocol event that sends nothing, receives
nothing and closes nothing (`Quiet`, and not `.closed`, which clears the
owed replies), keeping the Agreed, keeps every group reading only those. -/
theorem RObs.kept_of_quietEv {inc inc' : Inc Msg} (hag : inc'.agreed = inc.agreed) {ev : Event}
    (hp : inc'.proto = inc.proto ++ [ev]) (hq : TcpProtoSpec.Progress.Quiet ev)
    (hnc : ∀ t r, ev ≠ .closed t r) : ∀ o ∈ RObs.protoGroups, o.Kept deviceMtu inc inc' := by
  have hrx : rxs inc'.proto = rxs inc.proto := by
    rw [hp]; exact TcpProtoSpec.Progress.rxs_quiet hq _
  have htx : txs inc'.proto = txs inc.proto := by
    rw [hp]; exact TcpProtoSpec.Progress.txs_quiet hq _
  have hos : ourSyns inc'.proto = ourSyns inc.proto := by
    rw [hp]; exact TcpProtoSpec.Progress.ourSyns_quiet hq _
  have hps : peerSyns inc'.proto = peerSyns inc.proto := by
    rw [hp]; exact TcpProtoSpec.Progress.peerSyns_quiet hq _
  intro o ho
  cases o
  case owed =>
    show owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto
    rw [hag, hp]
    unfold owedReplies
    rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append]
    cases ev
    all_goals first
      | rfl
      | (simp [TcpProtoSpec.Progress.Quiet, TcpProtoSpec.Progress.txOrClose, Event.rx?] at hq; done)
      | exact absurd rfl (hnc _ _)
  case bytes =>
    show ∀ t, bytesSent inc'.proto t = bytesSent inc.proto t
    intro t
    rw [hp, TcpProtoSpec.Progress.bytesSent_quiet hq]
  case syns =>
    show ourSyns inc'.proto = _ ∧ peerSyns inc'.proto = _ ∧ passiveOpen inc'.proto = _
    refine ⟨hos, hps, ?_⟩
    unfold passiveOpen
    rw [hp, TcpProtoSpec.Progress.peerSyn_quiet hq]
  case ts =>
    show tsState inc'.agreed inc'.proto = tsState inc.agreed inc.proto
    rw [hag, hp]
    unfold tsState
    rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append]
    cases ev
    all_goals first
      | rfl
      | (simp [TcpProtoSpec.Progress.Quiet, TcpProtoSpec.Progress.txOrClose, Event.rx?] at hq)
  case ecnMark =>
    show TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true
    rw [hp, TcpLayerEcnRefused.ecnMayMark_quiet hq]
    exact id
  case ecnRefused =>
    show TcpProtoSpec.ecnRefused inc.proto = false → TcpProtoSpec.ecnRefused inc'.proto = false
    rw [hp, TcpLayerEcnRefused.ecnRefused_quiet hq]
    exact id
  case created => exact absurd ho (by decide)
  case challenge => exact absurd ho (by decide)
  case probes =>
    show TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc'.agreed inc'.proto = TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto
    rw [hag, hp]
    cases ev
    all_goals first
      | exact TcpLayerTopDataGeneralGoProcAlive.effProbeSent_snoc_quiet _ _ _ rfl rfl
      | (simp [TcpProtoSpec.Progress.Quiet, TcpProtoSpec.Progress.txOrClose, Event.rx?] at hq)
  case ourSyn =>
    show ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), OurSynIss r inc.proto → OurSynIss r inc'.proto
    exact fun _ _ _ h => ourSynIss_of_same h rfl rfl htx
  case peerIrs =>
    show ∀ (Bf Rn : Type) (r : conn.Conn Bf Rn), PeerSynIrs r inc.proto → PeerSynIrs r inc'.proto
    exact fun _ _ _ h => peerSynIrs_of_same h rfl hrx
  case crossingAck =>
    show crossingAckSeen inc'.proto = _
    rw [hp]
    exact TcpProtoSpec.Progress.crossingAckSeen_quiet hq _
  case awaitedLog => exact awaitedLogOk_of_eq hrx htx
  case ect =>
    show ectEver inc'.proto = _
    unfold ectEver
    rw [htx]
  case synHead =>
    show TcpLayerTopRowSynUnacked.SynAckHeadLog inc.agreed inc.proto →
      TcpLayerTopRowSynUnacked.SynAckHeadLog inc'.agreed inc'.proto
    rw [hag, hp]
    exact TcpLayerTopRowSynUnacked.head_snoc_quiet_event hq
  case reduction => exact absurd ho (by decide)
  case lost =>
    show synLost inc'.proto = _
    exact synLost_congr hos hrx

end TcpLayerTopRowReads

#print axioms TcpLayerTopRowReads.RObs.kept_refl
#print axioms TcpLayerTopRowReads.RObs.kept_of_quietEv
