import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section RowTickOfferAndPreparePlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem owedReplies_cw_nil (cr : Bool) (t : Nat) (a : Agreed) (p : List Event)
    (h : owedReplies a p = []) :
    owedReplies a (TcpLayerTopTimersTickRtoRmiQuiet.cwOpt cr t p) = [] := by
  cases cr with
  | false => exact h
  | true =>
    show owedReplies a (p ++ [Event.cwndReduced t]) = []
    unfold owedReplies at h ⊢
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil, h]
    rfl

private theorem synAckHeadLog_cw (cr : Bool) (t : Nat) (a : Agreed) (p : List Event)
    (old : TcpLayerTopRowSynUnacked.SynAckHeadLog a p) :
    TcpLayerTopRowSynUnacked.SynAckHeadLog a (TcpLayerTopTimersTickRtoRmiQuiet.cwOpt cr t p) := by
  cases cr with
  | false => exact old
  | true =>
    show TcpLayerTopRowSynUnacked.SynAckHeadLog a (p ++ [Event.cwndReduced t])
    exact TcpLayerTopRowSynUnacked.head_snoc_quiet rfl rfl (fun _ _ => nofun) old

private theorem effProbeAny_cw (cr : Bool) (t : Nat) (a : Agreed) (p : List Event) :
    TcpLayerTopRowReads.effProbeAny a (TcpLayerTopTimersTickRtoRmiQuiet.cwOpt cr t p) =
      TcpLayerTopRowReads.effProbeAny a p := by
  cases cr with
  | false => rfl
  | true =>
    unfold TcpLayerTopRowReads.effProbeAny
    show (withPrefix (p ++ [Event.cwndReduced t])).any _ = _
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append]
    simp

private theorem lt32_ofNat_local {a b : Nat} (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

end RowTickOfferAndPreparePlus
end TcpLayerTopRowsInvPlusPrepare
