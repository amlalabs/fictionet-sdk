import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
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
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # The row records over IP's size refusal

IP's refusal `.sizeRefusal t n` changes no part of the row and is no protocol
event, no send, no path event and no reduction: the row's records read as
before it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopRecoverable
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerSizeRefusal

/-- The row records over IP's size refusal, logged before its reduction. -/
theorem rowRecords_of_size_input {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (t n : Nat) (h : TcpLayerTopRowsInvPlus.RowRecords deviceMtu lwE row inc)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.sizeRefusal t n])
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    TcpLayerTopRowsInvPlus.RowRecords deviceMtu lwE row inc' := by
  let e : Entry Msg := .sizeRefusal t n
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hlog]
    unfold proj
    rw [List.filterMap_append]
    simp [Entry.event?]
  have quiet : ∀ x ∈ [e], TcpLayerTopRowRecovery.Quiet x := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  have notSent : ∀ z m, e ≠ .sent z m := fun _ _ => nofun
  have notPath : ∀ x ∈ [e], ∀ t n, x ≠ .wire (.pathMtuReduced t n) ∧ x ≠ .wire (.pathMtuConfirmed t n) := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact fun _ _ => ⟨nofun, nofun⟩
  have hrto : (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate =
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate := by
    rw [hag, hlog, TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _ _ rfl
      (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
  exact TcpLayerTopRowsInvPlusSteps.rowRecords_of_append (es := [e])
    (noRed := fun _ _ _ x hx => by
      rw [List.mem_singleton] at hx
      subst hx
      trivial) h rfl rfl rfl rfl
    (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl (Nat.le_refl _) rfl
    (fun st => TcpLayerTopRowReads.synSent_of_same h.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl
      (by rw [hag, hproto]; exact id) rfl rfl (Nat.le_refl _) rfl rfl rfl (by rw [hproto]; exact id)
      rfl rfl (fun o => TcpLayerTopRowReads.ourSynIss_of_same o rfl rfl (by rw [hproto])) rfl rfl
      id id id (fun _ => id) st)
    rfl rfl (by unfold TcpLayerTopRowReads.effProbeAny; rw [hag, hproto])
    (fun old => TcpLayerTopRowReads.crossingTaken_of_same old rfl rfl (by rw [hproto])
      (by rw [hproto]; exact id))
    (fun old => TcpLayerTopRowReads.crossingAwaited_of_same old rfl rfl (by rw [hproto])
      (by rw [hproto]; exact id))
    (fun old => TcpLayerTopRowRecovery.karnUnsampled_snoc (flag := flag) old id rfl rfl rfl rfl hag hlog notSent)
    (fun old => TcpLayerTopRowRecovery.rtoEst_of_same old id rfl hrto)
    rfl rfl hag hlog quiet notPath (fun hm => by rw [hproto]; exact hm)
    rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

end TcpLayerSizeRefusal
