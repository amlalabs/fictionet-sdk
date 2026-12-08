import TcpProtoSpec.Progress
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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Recoverable.Entry

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify
open TcpLayerTopDataRfc (getElem?_snoc_lt take_snoc_of_le lt_length_of_getElem?_snoc_ne)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTimeWait

private theorem listens_extendLast_received (inc : Inc Msg) (x : Rx) (m : RecvMore) :
    listens (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))).log = listens inc.log := by
  unfold listens
  rw [entries_extendLast_entry inc (.received x m), lastCall_snoc_received]

private theorem rst_false_of_action_process {net : TcpProtoSpec.Network} {cfg : LocalConfig}
    {a : Agreed} {p : List Event} {x : Rx}
    (hph : phase a p = .synchronized)
    (hrec : RecvOk net cfg a p x)
    (hproc : x.d.action = .process) :
    x.seg.header.flags.rst = false := by
  have hact := hrec.2.2.2.2.2.2.2.1
  by_cases hdisc : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = true
  · simp only [hdisc, ↓reduceIte, hproc] at hact; cases hact
  · simp only [hdisc, Bool.false_eq_true, ↓reduceIte] at hact
    unfold ActionOk at hact
    cases hr : x.seg.header.flags.rst
    · rfl
    · exfalso
      have hsync_f : SyncedActionOk cfg a p x x.d.action → False := by
        intro hs
        simp [SyncedActionOk, ChallengeOk, hph, hr, hproc] at hs
        obtain ⟨-, taken⟩ := hs
        split at taken <;> cases taken
      dsimp only at hact
      rw [hph, hr] at hact
      by_cases hre : (Phase.synchronized != Phase.start && true && !rstEchoAccepted cfg a p x) = true
      · simp only [hre, ↓reduceIte, hproc] at hact; cases hact
      · simp only [hre, Bool.false_eq_true, ↓reduceIte] at hact
        rcases hact with ⟨_, _, hf, _⟩ | hact2
        · cases hf
        · by_cases hv1 : x.d.verdict = PawsVerdict.rejectSendAck
          · simp only [hv1, ↓reduceIte, hproc] at hact2; split_ifs at hact2
          · simp only [hv1, ↓reduceIte] at hact2
            by_cases hv2 : x.d.verdict = PawsVerdict.dropMissingTs
            · simp only [hv2, ↓reduceIte, hproc] at hact2; cases hact2
            · simp only [hv2, true_and, true_or, and_true, ↓reduceIte] at hact2
              by_cases h5961 : cfg.rfc5961Rst = true
              · simp only [h5961, ↓reduceIte] at hact2; exact hsync_f hact2
              · simp only [h5961, Bool.false_eq_true, ↓reduceIte] at hact2
                by_cases hiw : x.d.inWindow = true
                · simp only [hiw, ↓reduceIte] at hact2; exact hsync_f hact2
                · simp only [hiw, Bool.false_eq_true, ↓reduceIte] at hact2
                  split_ifs at hact2
                  · exact hsync_f hact2
                  · rcases hact2 with h1 | ⟨_, hf, _⟩ | ⟨_, _, _, hs⟩
                    · rw [hproc] at h1; cases h1
                    · cases hf
                    · exact hsync_f hs

end TcpLayerTopCloseArriveTimeWait
