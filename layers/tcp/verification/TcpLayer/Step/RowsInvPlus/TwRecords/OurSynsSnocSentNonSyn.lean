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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveTwClassify

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusClose

section PureLogHelpers

theorem closeLt32_ofNat {a b : Nat} (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

theorem closeLt32_ofNat_le {a b : Nat}
    (h : lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true)
    (hd : a - b < 2147483648) (hab : b ≤ a) : False := by
  rw [TcpLayerArrive.lt32_nat] at h
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq] at h
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32] at h
  omega

/-- Appending `.sent tx more` keeps `(lossEpisode a tr).1` unchanged when `none`. -/
theorem lossEpisode_fst_snoc_sent_none (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore)
    (hnone : (lossEpisode a tr).1 = none) :
    (lossEpisode a (tr ++ [.sent tx more])).1 = none := by
  rw [lossEpisode_fst_snoc_sent, hnone]

/-- Appending non-SYN `.sent tx` keeps `ourSyns` unchanged. -/
theorem ourSyns_snoc_sent_nonSyn (p : List Event) (tx : Tx)
    (hsyn : tx.seg.header.flags.syn = false) :
    ourSyns (p ++ [.sent tx]) = ourSyns p := by
  have htx : txs (p ++ [.sent tx]) = txs p ++ [tx] := by
    simp [txs, List.filterMap_append, Event.tx?]
  simp [ourSyns, htx, List.filter_append, Segment.isSyn, hsyn]

end PureLogHelpers
end TcpLayerTopRowsInvPlusClose
