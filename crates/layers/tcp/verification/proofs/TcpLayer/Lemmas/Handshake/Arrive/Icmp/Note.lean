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

/-! # TcpLayerTopHandshakeArriveIcmp: the row records over a matched ICMP note -/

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

namespace TcpLayerTopHandshakeArriveIcmp
open TcpLayerScoreboard (ok_inj)

/-! ## The row records over a matched ICMP note

The selected row of a matched ICMP error that keeps its connection changes only
its `changed` flag, its soft error and its reports, none of which the records
read; its log gains an `.icmp`, `.report`, `.congestion` or `.negativeAdvice` entry,
which is no protocol event. -/

/-- One `.icmp`, `.report`, `.congestion` or `.negativeAdvice` entry keeps the RTO state of the log. -/
theorem rtoAfter_snoc_icmp_note (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    {e : Entry Msg} (he : (∃ t ie, e = .icmp t ie) ∨ (∃ t r, e = .report t r) ∨ (∃ t c, e = .congestion t c) ∨
      ∃ t, e = .negativeAdvice t) :
    rtoAfter p a (tr ++ [e]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append]
  have hproj : proj (tr ++ [e]) = proj tr := by
    unfold proj
    rw [List.filterMap_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Entry.event?]
  rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
    (dsimp only [List.foldl, rtoStep]; simp [hproj])

/-- **The row records over a matched ICMP note.** -/
theorem rowRecords_of_icmp_note {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {e : Entry Msg} (ch : Bool) (se : Option fictionet_interface_datagrams.IcmpMessage)
    (rp : conn.Reports) (h : TcpLayerTopRowsInvPlus.RowRecords deviceMtu lwE row inc)
    (hshape : row' = { row with changed := ch, incarnation.soft_error := se, reports := rp })
    (he : (∃ t ie, e = .icmp t ie) ∨ (∃ t r, e = .report t r) ∨ (∃ t c, e = .congestion t c) ∨
      ∃ t, e = .negativeAdvice t)
    (hag : inc'.agreed = inc.agreed) (hlog : entries inc'.log = entries inc.log ++ [e])
    (hcong : ∀ t c, e = .congestion t c → row.state ≠ .SynSent ∧ row.state ≠ .SynReceived)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    TcpLayerTopRowsInvPlus.RowRecords deviceMtu lwE row' inc' := by
  subst hshape
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hlog]
    unfold proj
    rw [List.filterMap_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Entry.event?]
  have quiet : ∀ x ∈ [e], TcpLayerTopRowRecovery.Quiet x := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  have notSent : ∀ z m, e ≠ .sent z m := by
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact fun _ _ => nofun
  have notPath : ∀ x ∈ [e], ∀ t n, x ≠ .wire (.pathMtuReduced t n) ∧ x ≠ .wire (.pathMtuConfirmed t n) := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact fun _ _ => ⟨nofun, nofun⟩
  have hrto : (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate =
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate := by
    rw [hag, hlog, rtoAfter_snoc_icmp_note _ _ _ he]
  exact TcpLayerTopRowsInvPlusSteps.rowRecords_of_append (es := [e])
    (timerStart := fun o => o.of_append hag hlog
      (TcpLayerTopRowRecovery.noSample_of_all fun x member => by
        rw [List.mem_singleton.mp member]
        rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
      id rfl rfl rfl rfl rfl rfl
      (.of_quiet fun _ _ member => TcpLayerTopRowRecovery.not_received (quiet _ member) _ _ rfl)
      (by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp))
    (holdStart := fun o => by
      rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
        exact (o.log_append hag hlog (by simp) (by simp [Entry.ecnHoldExpiry?])
          (by simp [List.takeWhile, Entry.isReaction, Entry.isRtt])).of_same id rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl)
    (noRed := fun st _ _ x hx => by
      rw [List.mem_singleton] at hx
      subst hx
      rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨t, c, rfl⟩ | ⟨_, rfl⟩
      · trivial
      · trivial
      · obtain ⟨h1, h2⟩ := hcong t c rfl
        rcases st with st | st
        · exact absurd st h1
        · exact absurd st h2
      · trivial) h rfl rfl rfl rfl
    (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl (Nat.le_refl _) rfl
    (fun st => TcpLayerTopRowReads.synSent_of_same h.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl
      (by rw [hag, hproto]; exact id) rfl rfl (Nat.le_refl _) rfl rfl rfl (by rw [hproto]; exact id)
      rfl rfl (fun o => TcpLayerTopRowReads.ourSynIss_of_same o rfl rfl (by rw [hproto])) rfl rfl
      id id id (fun _ => id) st)
    rfl rfl (by rw [hag, hproto])
    (fun old => TcpLayerTopRowReads.crossingTaken_of_same old rfl rfl (by rw [hproto])
      (by rw [hproto]; exact id))
    (fun old => TcpLayerTopRowReads.crossingAwaited_of_same old rfl rfl (by rw [hproto])
      (by rw [hproto]; exact id))
    (fun old => TcpLayerTopRowRecovery.karnUnsampled_snoc (flag := flag) old id rfl rfl rfl rfl hag hlog notSent)
    (fun old => TcpLayerTopRowRecovery.rtoEst_of_same old id rfl hrto)
    rfl rfl hag hlog quiet notPath (fun hm => by rw [hproto]; exact hm)
    rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

end TcpLayerTopHandshakeArriveIcmp
