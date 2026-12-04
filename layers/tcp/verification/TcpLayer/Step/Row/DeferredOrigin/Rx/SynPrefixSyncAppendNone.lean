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
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowRecovery

set_option autoImplicit false

namespace TcpLayerTopRowDeferredOriginRx

/-! # The deferred first-handoff record across received segments and closes

Log facts for `DeferredOriginRowInv.syn_prefix_sync` (TcpLayerTopRowRecovery) at
the entries that are not quiet: a received segment keeps `synAcked` unless it
moves the oldest outstanding position, which also clears the deferred origin,
and a close clears the deferred origin.
-/

theorem deferredRtoOrigin_snoc_closed (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (c : CloseCause) :
    deferredRtoOrigin a (tr ++ [.wire (.closed t c)]) = none := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem syn_prefix_sync_snoc_closed (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (c : CloseCause)
    (hsync : ∀ pre, pre <+: tr → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked) :
    ∀ pre, pre <+: tr ++ [.wire (.closed t c)] → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  intro pre hpre o ho
  rcases prefix_snoc_cases hpre with hp | rfl
  · exact hsync pre hp o ho
  · rw [deferredRtoOrigin_snoc_closed] at ho; cases ho

/-- `syn_prefix_sync` over a run of quiet entries, received segments and closes. -/
theorem syn_prefix_sync_append_rx (a : Agreed) (es base : List (Entry Msg))
    (hsync : ∀ pre, pre <+: base → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked)
    (hes : ∀ e ∈ es, Quiet e ∨ (∃ rx rm, e = .received rx rm) ∨
      (∃ t c, e = .wire (.closed t c))) :
    ∀ pre, pre <+: base ++ es → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  induction es generalizing base with
  | nil => simpa only [List.append_nil] using hsync
  | cons e tl ih =>
    have hstep : ∀ pre, pre <+: base ++ [e] → ∀ o, deferredRtoOrigin a pre = some o →
        o.syn = !(sndState a (proj pre)).synAcked := by
      rcases hes e List.mem_cons_self with hq | ⟨rx, rm, rfl⟩ | ⟨t, c, rfl⟩
      · exact syn_prefix_sync_append_quiet a base [e]
          (fun e0 he0 => by simp only [List.mem_singleton] at he0; subst he0; exact hq) hsync
      · exact syn_prefix_sync_snoc_received a base rx rm hsync
      · exact syn_prefix_sync_snoc_closed a base t c hsync
    intro pre hpre o ho
    rw [show base ++ e :: tl = (base ++ [e]) ++ tl by simp] at hpre
    exact ih (base ++ [e]) hstep (fun x hx => hes x (List.mem_cons_of_mem e hx)) pre hpre o ho

/-- `syn_prefix_sync` across entries that keep a cleared deferred origin cleared. -/
theorem syn_prefix_sync_append_none (a : Agreed) (base es : List (Entry Msg))
    (hsync : ∀ pre, pre <+: base → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked)
    (hnone : deferredRtoOrigin a base = none)
    (hkeep : ∀ tr e, e ∈ es → deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr) :
    ∀ pre, pre <+: base ++ es → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  induction es generalizing base with
  | nil => simpa only [List.append_nil] using hsync
  | cons e tl ih =>
    have hnone' : deferredRtoOrigin a (base ++ [e]) = none := by
      rw [hkeep base e List.mem_cons_self, hnone]
    rw [show base ++ e :: tl = (base ++ [e]) ++ tl by simp]
    exact ih (base ++ [e]) (syn_prefix_sync_snoc_none a base e hsync hnone') hnone'
      (fun tr e' he' => hkeep tr e' (List.mem_cons_of_mem e he'))

end TcpLayerTopRowDeferredOriginRx

#print axioms TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_append_rx
