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
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # The RTO each last send recorded (`TcpLayerTopCloseArriveLastSend`)

Moved out of `TcpLayerTopCloseArriveClosingGoTiming` (same namespace, same names) so that
`TcpLayerTopCloseArrivePeerFinResidual` can read it without importing the CLOSING timing module.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoTiming

/-! ## The RTO each last send recorded

RFC 6298 sections 2, 5.5 and 5.7: a send records the RTO in force, an RTT sample and the
re-initialisation at the segment that completes the handshake set both the RTO and the
recorded one, a timer expiry only raises the RTO, and nothing else moves it. So on any log
entered with its values (`ShapeOk`) every `lastSend` RTO is at most the RTO now, before the
handshake completes as after it. -/

section LastSend

/-- A protocol event other than a sent or a received segment keeps `established`: the
peer's SYN is read from the received segments, and the send variables move only on sent
and received segments. -/
theorem established_snoc_other (a : Agreed) (p : List Event) (ev : Event)
    (hs : ∀ x, ev ≠ .sent x) (hr : ∀ x, ev ≠ .received x) :
    established a (p ++ [ev]) = established a p := by
  have hps : peerSyn (p ++ [ev]) = peerSyn p := by
    unfold peerSyn rxs
    rw [List.filterMap_append, List.find?_append]
    cases ev <;> first | exact absurd rfl (hr _) | simp [Event.rx?]
  have hsa : (sndState a (p ++ [ev])).synAcked = (sndState a p).synAcked := by
    rw [TcpProtoSpec.ZeroWindow.sndState_append]
    cases ev <;> first | exact absurd rfl (hs _) | exact absurd rfl (hr _) | rfl
  unfold established
  rw [hps, hsa]

#print axioms established_snoc_other

/-- An entry other than a received segment keeps `established` (`ShapeOk`: the entry is
not a `.wire` sent or received segment). -/
theorem established_snoc_entry (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (hshape : ShapeOk [e])
    (hr : ∀ x m, e ≠ .received x m) :
    established a (proj (tr ++ [e])) = established a (proj tr) := by
  rw [TcpProtoSpec.SendStream.proj_append]
  cases hev : e.event? with
  | none =>
    have h0 : proj [e] = [] := by simp [proj, hev]
    rw [h0, List.append_nil]
  | some ev =>
    have h1 : proj [e] = [ev] := by simp [proj, hev]
    rw [h1]
    have hnr : ∀ x, ev ≠ .received x := by
      intro x hx
      subst hx
      cases e with
      | wire ev' =>
        simp only [Entry.event?, Option.some.injEq] at hev
        subst hev
        exact hshape _ List.mem_cons_self
      | received x' m => exact hr x' m rfl
      | user t c => cases c <;> simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
    by_cases hsent : ∃ x, ev = .sent x
    · obtain ⟨x, rfl⟩ := hsent
      exact TcpLayerTopTimersSendRfc.established_snoc_sent a (proj tr) x
    · exact established_snoc_other a (proj tr) ev (fun x h => hsent ⟨x, h⟩) hnr

#print axioms established_snoc_entry

/-- **Every last send's RTO is at most the RTO now** on a log entered with its values
(RFC 6298 sections 2, 5.5 and 5.7): a send records the RTO in force; an RTT sample and the
5.7 re-initialisation (`synRtoReinit`) set the recorded RTO to the new one; a timer expiry
only raises the RTO, which stays at most the 60 s cap
(`TcpLayerTopTimersTickRtoOk.rtoAfter_range`); every other entry leaves it, as
`established` moves only at a received segment (`established_snoc_entry`). -/
theorem lastSend_rto_le (a : Agreed) :
    ∀ tr : List (Entry Msg), ShapeOk tr →
    ∀ y t0 r0, lastSend tcpEndpointConfig.rto a tr y = some (t0, r0) →
      r0 ≤ (rtoAfter tcpEndpointConfig.rto a tr).rto := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil =>
    intro _ y t0 r0 h
    have hnil : lastSend tcpEndpointConfig.rto a ([] : List (Entry Msg)) y = none := rfl
    rw [hnil] at h
    cases h
  | append_singleton pre e ih =>
    intro hshape
    have hpre : ShapeOk pre := fun e' he' => hshape e' (List.mem_append_left _ he')
    have ih' := ih hpre
    intro y t0 r0 h
    have hstep : lastSend tcpEndpointConfig.rto a (pre ++ [e]) y = (match e with
        | .sent x _ =>
          if streamSend a (proj pre) x.seg && occupies x.seg y then
            some (x.t, (rtoAfter tcpEndpointConfig.rto a pre).rto)
          else lastSend tcpEndpointConfig.rto a pre y
        | .rtt _ _ =>
          (lastSend tcpEndpointConfig.rto a pre y).map
            fun (t0, _) => (t0, (rtoAfter tcpEndpointConfig.rto a (pre ++ [e])).rto)
        | .received _ _ =>
          if synRtoReinit tcpEndpointConfig.rto a pre e then
            (lastSend tcpEndpointConfig.rto a pre y).map
              fun (t0, _) => (t0, (rtoAfter tcpEndpointConfig.rto a (pre ++ [e])).rto)
          else lastSend tcpEndpointConfig.rto a pre y
        | _ => lastSend tcpEndpointConfig.rto a pre y) := by
      conv_lhs => unfold lastSend
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases e <;> rfl
    have hrto : rtoAfter tcpEndpointConfig.rto a (pre ++ [e]) =
        rtoStep tcpEndpointConfig.rto a (rtoAfter tcpEndpointConfig.rto a pre) (pre, e) := by
      unfold rtoAfter
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hlo, hhi⟩ := TcpLayerTopTimersTickRtoOk.rtoAfter_range a pre
    -- the RTO does not go down at an entry that is not an RTT sample and does not
    -- re-initialise it
    have hmono : (∀ t r, e ≠ .rtt t r) →
        (∀ x m, e = .received x m → synRtoReinit tcpEndpointConfig.rto a pre e = false) →
        (rtoAfter tcpEndpointConfig.rto a pre).rto ≤
          (rtoAfter tcpEndpointConfig.rto a (pre ++ [e])).rto := by
      intro hnr hre
      rw [hrto]
      by_cases hrx : ∃ x m, e = .received x m
      · obtain ⟨x, m, rfl⟩ := hrx
        have hno := hre x m rfl
        unfold synRtoReinit at hno
        unfold rtoStep
        dsimp only
        rw [hno]
        simp only [Bool.false_eq_true, ↓reduceIte, le_refl]
      · have hnrx : ∀ x m, e ≠ .received x m := fun x m h => hrx ⟨x, m, h⟩
        have hest := established_snoc_entry a pre e
          (fun entry member => hshape entry (List.mem_append_right pre member)) hnrx
        unfold rtoStep
        dsimp only
        rw [hest]
        have hcond : ∀ b : Bool,
            (b && established a (proj pre) && !established a (proj pre)) = false := by
          intro b; cases b <;> cases established a (proj pre) <;> rfl
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases e with
        | rtt t r => exact absurd rfl (hnr t r)
        | rttCleared t => exact le_refl _
        | timerExpired t =>
          dsimp only
          split
          · show (rtoAfter tcpEndpointConfig.rto a pre).rto ≤
              min 60000 (2 * (rtoAfter tcpEndpointConfig.rto a pre).rto)
            exact le_min hhi (by linarith)
          · exact le_refl _
        | sent x n => exact le_refl _
        | received x m => exact absurd rfl (hnrx x m)
        | _ => exact le_refl _
    rw [hstep] at h
    cases e with
    | sent x n =>
      dsimp only at h
      split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact hmono (fun _ _ h' => by cases h') (fun _ _ h' => by cases h')
      · exact (ih' y t0 r0 h).trans
          (hmono (fun _ _ h' => by cases h') (fun _ _ h' => by cases h'))
    | rtt t r =>
      cases hp : lastSend tcpEndpointConfig.rto a pre y with
      | none => rw [hp] at h; cases h
      | some v =>
        obtain ⟨a0, b0⟩ := v
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact le_refl _
    | received x m =>
      dsimp only at h
      split at h
      · cases hp : lastSend tcpEndpointConfig.rto a pre y with
        | none => rw [hp] at h; cases h
        | some v =>
          obtain ⟨a0, b0⟩ := v
          rw [hp] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact le_refl _
      · rename_i hno
        exact (ih' y t0 r0 h).trans
          (hmono (fun _ _ h' => by cases h') (fun _ _ _ => by simpa using hno))
    | _ =>
      exact (ih' y t0 r0 h).trans
        (hmono (fun _ _ h' => by cases h') (fun _ _ h' => by cases h'))

#print axioms lastSend_rto_le

/-- A received segment, the run's own RTT sample and reaction entries keep a log entered
with its values. -/
theorem shapeOk_receive_react (tr : List (Entry Msg)) (x : Rx) (m : RecvMore) (t : Nat)
    (optRtt : Option Nat) (es2 : List (Entry Msg)) (hshape : ShapeOk tr)
    (hes2 : ∀ e ∈ es2, ReactEntry e) :
    ShapeOk (tr ++ Entry.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hshape e h
  · rcases List.mem_cons.mp h with h | h
    · rw [h]; trivial
    · rcases List.mem_append.mp h with h | h
      · cases optRtt with
        | none => cases h
        | some r =>
          rw [show optEntry (some r) (Entry.rtt (Message := Msg) t) = [Entry.rtt t r] from rfl,
            List.mem_singleton] at h
          rw [h]; trivial
      · rcases hes2 e h with ⟨t', r', rfl⟩ | ⟨t', n, rfl⟩ | ⟨t', cv, rfl⟩ | ⟨t', rfl⟩ | ⟨t', y, rfl⟩
        all_goals trivial

#print axioms shapeOk_receive_react

/-- After entries without a send, a position's last send keeps its time (the RTO it
recorded may be reset by an RTT sample or the 5.7 re-initialisation). -/
theorem lastSend_time_keep (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    (y : UInt32) (t0 : Nat) :
    ∀ es : List (Entry Msg), (∀ e ∈ es, ∀ x n, e ≠ .sent x n) → ∀ r0 : Rat,
      lastSend p a (tr ++ es) y = some (t0, r0) → ∃ r1, lastSend p a tr y = some (t0, r1) := by
  intro es
  induction es using List.reverseRecOn with
  | nil => intro _ r0 h; rw [List.append_nil] at h; exact ⟨r0, h⟩
  | append_singleton pre e ih =>
    intro hno r0 h
    have hpre : ∀ e' ∈ pre, ∀ x n, e' ≠ .sent x n :=
      fun e' he' => hno e' (List.mem_append_left _ he')
    have hne : ∀ x n, e ≠ .sent x n := hno e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc] at h
    have hstep : lastSend p a ((tr ++ pre) ++ [e]) y = (match e with
        | .sent x _ =>
          if streamSend a (proj (tr ++ pre)) x.seg && occupies x.seg y then
            some (x.t, (rtoAfter p a (tr ++ pre)).rto)
          else lastSend p a (tr ++ pre) y
        | .rtt _ _ =>
          (lastSend p a (tr ++ pre) y).map
            fun (t0, _) => (t0, (rtoAfter p a ((tr ++ pre) ++ [e])).rto)
        | .received _ _ =>
          if synRtoReinit p a (tr ++ pre) e then
            (lastSend p a (tr ++ pre) y).map
              fun (t0, _) => (t0, (rtoAfter p a ((tr ++ pre) ++ [e])).rto)
          else lastSend p a (tr ++ pre) y
        | _ => lastSend p a (tr ++ pre) y) := by
      conv_lhs => unfold lastSend
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases e <;> rfl
    rw [hstep] at h
    cases e with
    | sent x n => exact absurd rfl (hne x n)
    | rtt t r =>
      cases hp : lastSend p a (tr ++ pre) y with
      | none => rw [hp] at h; cases h
      | some v =>
        obtain ⟨a0, b0⟩ := v
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ih hpre b0 hp
    | received x m =>
      dsimp only at h
      split at h
      · cases hp : lastSend p a (tr ++ pre) y with
        | none => rw [hp] at h; cases h
        | some v =>
          obtain ⟨a0, b0⟩ := v
          rw [hp] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact ih hpre b0 hp
      · exact ih hpre r0 h
    | _ => exact ih hpre r0 h

#print axioms lastSend_time_keep

end LastSend

end TcpLayerTopCloseArriveClosingGoTiming
