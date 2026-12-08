import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.AbortSeg
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists

/-! # TcpLayerTopRecoverable: the reclaim, report and sent tags -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

/-! ## Host-level finisher for live records and master `Recoverable` / `OnTime` theorems -/

section FinishRecords

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

/-- Reclaim entry tag (`pair := none, opens := none`). -/
def reclaimTag (t : Nat) : Tagged Msg :=
  { pair := none, opens := none, ev := .entry (.reclaimed t) }

/-- Report entry tag (`pair := none, opens := none`). -/
def reportTag (t : Nat) (r : Report) : Tagged Msg :=
  { pair := none, opens := none, ev := .entry (.report t r) }

/-- Sent segment tag (`pair := some p, opens := none`). -/
def sentTag (p : Pair Address) (tx : Tx) (m : SendMore) : Tagged Msg :=
  { pair := some p, opens := none, ev := .entry (.sent tx m) }

theorem tagOk_reclaim (p : Pair Address) (t : Nat) : TagOk p (reclaimTag t) := by
  unfold TagOk Fits
  refine ⟨fun _ h => by simp [reclaimTag] at h, fun h => by simp [reclaimTag, Ev.addressed] at h,
    fun _ _ _ h => by simp [reclaimTag, Ev.ends] at h, by simp [reclaimTag, Ev.openCall, OpensOk]⟩

theorem tagOk_report (p : Pair Address) (t : Nat) (r : Report) : TagOk p (reportTag t r) := by
  unfold TagOk Fits
  refine ⟨fun _ h => by simp [reportTag] at h, fun h => by simp [reportTag, Ev.addressed] at h,
    fun _ _ _ h => by simp [reportTag, Ev.ends] at h, by simp [reportTag, Ev.openCall, OpensOk]⟩

theorem tagOk_abortRst (net : Network) (cfg : EndpointConfig) (tr : List (Entry Msg))
    (p : Pair Address) (seqNo : UInt32) (t : Nat) :
    TagOk p (sentTag p (abortTx net p seqNo t) (abortMore cfg tr p)) := by
  unfold TagOk Fits
  refine ⟨fun q hq => by simp [sentTag] at hq; exact hq.symm,
    fun _ => rfl,
    fun lp rp la h => by
      simp only [sentTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩,
    by simp [sentTag, Ev.openCall, OpensOk]⟩

/-- Every `Entry` in `entries c.log` of any `c ∈ cs nm` in a `HostReads` has its
timestamp bounded by `t` whenever every host event in `L` has time `≤ t`. -/
end FinishRecords

end TcpLayerTopRecoverable
