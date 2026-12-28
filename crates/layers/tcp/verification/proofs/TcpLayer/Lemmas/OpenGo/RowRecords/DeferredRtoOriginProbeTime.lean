import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowRecovery

set_option autoImplicit false

namespace TcpLayerTopOpenGoRowRecords

/-- Reaction entries keep the sending state. -/
theorem sndState_append_reaction (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) : sndState a (proj (tr ++ es)) = sndState a (proj tr) :=
  append_reaction_of_snoc (fun tr => sndState a (proj tr))
    (fun tr e r => sndState_snoc_reaction a tr e r) tr es q

/-- Reaction entries keep the deferred origin. -/
theorem deferredRtoOrigin_append_reaction (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) : deferredRtoOrigin a (tr ++ es) = deferredRtoOrigin a tr :=
  append_reaction_of_snoc (fun tr => deferredRtoOrigin a tr)
    (fun tr e r => deferredRtoOrigin_snoc_reaction a tr e r) tr es q

/-- `syn_prefix_sync` across reaction entries: they keep the deferred origin and the
sending state (`deferredRtoOrigin_snoc_reaction`, `sndState_snoc_reaction`). -/
theorem syn_prefix_sync_append_reaction (a : Agreed) (tr es : List (Entry Msg))
    (react : ∀ e ∈ es, Reaction e)
    (h : ∀ pre, pre <+: tr → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked) :
    ∀ pre, pre <+: tr ++ es → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  induction es generalizing tr with
  | nil => simpa only [List.append_nil] using h
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    refine ih (tr ++ [e]) (fun y hy => react y (List.mem_cons_of_mem e hy)) ?_
    intro pre hpre o ho
    rcases prefix_snoc_cases hpre with hp | rfl
    · exact h pre hp o ho
    · have re := react e List.mem_cons_self
      rw [deferredRtoOrigin_snoc_reaction a tr e re] at ho
      rw [sndState_snoc_reaction a tr e re]
      exact h tr (List.prefix_refl _) o ho

end TcpLayerTopOpenGoRowRecords
