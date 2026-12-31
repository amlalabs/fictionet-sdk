import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 1 (`Handshake`): the call-layer event of a bad ACK and its queued reset

`CallsEv.connRstOwe t nm p x m tx more` (RFC 9293 §3.10.7.3 / §3.10.7.4: an
unacceptable ACK in SYN-SENT or SYN-RECEIVED is answered with
`<SEQ=SEG.ACK><CTL=RST>`, which the host queues for a later `prepare`):

* `toHostLog_connRst`, `quietOf_connRst`: its two host events, the arrival
  and the reset, both non-OPEN events of record `nm` at the arrival's time;
* `owedState_snoc_connRst`: it puts the reset at the back of the owed replies;
* `pendingReports_snoc_connRst`: it leaves the pending reports alone;
* `kept_snoc_connRst`: the boundary reading (`Kept`) moves past it with the
  arrival's `.below` record.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataGeneralProcEvs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeConnRstHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem toHostLog_connRst (t nm : Nat) (p : Lookup.Pair Address) (x : Rx) (m : RecvMore)
    (tx : Tx) (more : SendMore) :
    toHostLog [(CallsEv.connRstOwe t nm p x m tx more : CallsEv Msg)] =
      [.conn nm ⟨some p, none, .entry (.received x m)⟩,
       .conn nm ⟨some p, none, .entry (.sent tx more)⟩] := rfl

theorem quietOf_connRst {t nm : Nat} {p : Lookup.Pair Address} {x : Rx} {m : RecvMore}
    {tx : Tx} {more : SendMore} (htx : tx.t = x.t) :
    ∀ h0 ∈ toHostLog [(CallsEv.connRstOwe t nm p x m tx more : CallsEv Msg)], QuietOf nm x.t h0 := by
  intro h0 hh0
  rw [toHostLog_connRst, List.mem_cons, List.mem_singleton] at hh0
  rcases hh0 with rfl | rfl
  · exact ⟨⟨some p, none, .entry (.received x m)⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨some p, none, .entry (.sent tx more)⟩, rfl, rfl, by simp [Ev.time, Entry.time, htx]⟩

theorem noHandOff_connRst {t nm : Nat} {p : Lookup.Pair Address} {x : Rx} {m : RecvMore}
    {tx : Tx} {more : SendMore} :
    ∀ n tag u, HostEv.conn n tag ∈ toHostLog [(CallsEv.connRstOwe t nm p x m tx more : CallsEv Msg)] →
      tag.ev ≠ .entry (.wire (.closed u .handOff)) := by
  intro n tag u member
  rw [toHostLog_connRst, List.mem_cons, List.mem_singleton] at member
  rcases member with received | sent
  · obtain rfl := (HostEv.conn.inj received).2
    intro impossible
    cases impossible
  · obtain rfl := (HostEv.conn.inj sent).2
    intro impossible
    cases impossible

/-- A segment that is not processed, answered with a reset. -/
theorem oneWay_connRst {before : List TcpProtoSpec.Event} {t nm : Nat} {p : Lookup.Pair Address} {x : Rx} {m : RecvMore}
    {tx : Tx} {more : SendMore} (reset : tx.seg.header.flags.rst = true)
    (passed : x.d.action ≠ .process) :
    TcpLayerTopInv.HostOneWay before (toHostLog [(CallsEv.connRstOwe t nm p x m tx more : CallsEv Msg)]) := by
  refine .inr ⟨?_, fun _ => ?_⟩ <;> rw [toHostLog_connRst]
  · change (false || (!tx.seg.header.flags.rst || false)) = false
    rw [reset]
    rfl
  · change ((x.seg.isSyn && x.d.action == .process) || (false || false)) = false
    rw [beq_false_of_ne passed, Bool.and_false]
    rfl

theorem owedState_snoc_connRst {L : List (CallsEv Msg)} {ost : OwedState}
    (h : owedState L = some ost) (t nm : Nat) (p : Lookup.Pair Address) (x : Rx) (m : RecvMore)
    (tx : Tx) (more : SendMore) :
    owedState (L ++ [(CallsEv.connRstOwe t nm p x m tx more : CallsEv Msg)]) =
      some { ost with replies := ost.replies ++
        [.conn p.localSocket.address p.remoteSocket.address tx more] } := by
  unfold owedState at h ⊢
  rw [owedFrom_append, h]
  simp [owedFrom, HostCalls.owedStep]

theorem pendingReports_snoc_connRst (L : List (CallsEv Msg)) (t nm : Nat)
    (p : Lookup.Pair Address) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore) :
    pendingReports (L ++ [(CallsEv.connRstOwe t nm p x m tx more : CallsEv Msg)]) = pendingReports L := by
  unfold pendingReports
  rw [pendingReportsFrom_append]
  cases pendingReportsFrom [] L with
  | none => rfl
  | some prs => simp [pendingReportsFrom, reportsStep]

theorem kept_snoc_connRst {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (hk : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (b : Bl) (t nm : Nat) (p : Lookup.Pair Address) (x : Rx) (m : RecvMore)
    (tx : Tx) (more : SendMore)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment p.remoteSocket.address p.localSocket.address (x.input m)))
    (hallowed : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Allowed
      (l ++ [(CallsEv.connRstOwe t nm p x m tx more : CallsEv Msg)])) :
    Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
      (l ++ [(CallsEv.connRstOwe t nm p x m tx more : CallsEv Msg)]) (h ++ [.below b]) := by
  refine kept_step hk hallowed ?_ ?_ ?_ ?_
  · simp [tcpHostForm, HostCalls.form, CallsEv.below, tookBelow, hb]
  · simp [tcpHostForm, HostCalls.form, CallsEv.above, tookAbove]
  · simp only [ups, List.filterMap_cons, List.filterMap_nil, Calls.Ev.asUp,
      tcpHostForm, HostCalls.form, CallsEv.up, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact List.Forall₂.nil
  · simp only [downs, List.filterMap_cons, List.filterMap_nil, Calls.Ev.asDown,
      tcpHostForm, HostCalls.form, CallsEv.down, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact List.Forall₂.nil

end TcpLayerTopHandshakeConnRstHost
