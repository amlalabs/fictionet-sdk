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
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

@[simp] theorem appendOwn_carried (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).carried = inc.carried := rfl

theorem appendOwn_nil (inc : Inc Msg) : Inc.appendOwn inc [] = inc := by
  cases inc; simp [Inc.appendOwn]

/-- A sent segment keeps the deferred origin. -/
theorem deferredRtoOrigin_snoc_sent' (a : Agreed) (tr : List (Entry Msg)) (x : Tx) (m : SendMore) :
    deferredRtoOrigin a (tr ++ [.sent x m]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A user call keeps the deferred origin. -/
theorem deferredRtoOrigin_snoc_user' (a : Agreed) (tr : List (Entry Msg)) (t : Nat) (c : UserCall) :
    deferredRtoOrigin a (tr ++ [.user t c]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A SEND or RECEIVE call, or its refusal, keeps a running R1 stall. -/
theorem sameR1Stall_snoc_dataUser {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    {y : UInt32} {k : Nat} (he : TcpLayerTopDataRfc.IsDataUserEntry e)
    (flight : sameStall a tr y k tr.length → sameStall a (tr ++ [e]) y k (tr ++ [e]).length)
    (stalled : earliestOutstanding a (proj tr) = some y →
      stalledSince a (tr ++ [e]) y = stalledSince a tr y)
    (h : sameR1Stall a tr y k tr.length) :
    sameR1Stall a (tr ++ [e]) y k (tr ++ [e]).length := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    exact sameR1Stall_snoc_of_stall flight (fun _ _ e => nomatch e)
      (by
        unfold earliestOutstanding proj
        rw [List.filterMap_append, show List.filterMap Entry.event? [_] = ([] : List Event) from rfl,
          List.append_nil])
      (by
        unfold deferredRtoOrigin
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil])
      stalled h

/-- An ICMP entry keeps the deferred origin. -/
theorem deferredRtoOrigin_snoc_icmp' (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (err : IcmpError Msg) :
    deferredRtoOrigin a (tr ++ [.icmp t err]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

end TcpLayerTopFrame
