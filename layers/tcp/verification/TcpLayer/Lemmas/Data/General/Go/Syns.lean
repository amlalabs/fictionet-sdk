import TcpSerialEquivalence
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived

/-! # The SYN lists of a log after a `.process` burst (`TcpLayerTopDataGeneralGoSyns`)

A segment without <SYN> and events that are not segments (the
`.cwndReduced` of a burst) leave the SYNs each side sent as they were:

* `syns_snoc_quiet`: one such event keeps `ourSyns`, `peerSyns` and
  `crossingSyns`;
* `syns_append_quiet`: so does a list of them;
* `syns_agree_append_quiet`: the window-scale agreement of the SYNs of a log
  (`RowsInv.all_syns_ws`, the `syns` field of `ProcOut`) holds after them.
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoSyns

/-- An event that adds no SYN to either list: not a sent segment, and not a
received segment with <SYN>. -/
def SynQuiet (e : Event) : Prop :=
  e.tx? = none ∧ ∀ r, e.rx? = some r → r.seg.header.flags.syn = false

theorem syns_snoc_quiet (p : List Event) (e : Event) (he : SynQuiet e) :
    ourSyns (p ++ [e]) = ourSyns p ∧ peerSyns (p ++ [e]) = peerSyns p ∧
      crossingSyns (p ++ [e]) = crossingSyns p := by
  obtain ⟨htx, hrx⟩ := he
  have htxs : txs (p ++ [e]) = txs p := by
    unfold txs; rw [List.filterMap_append]; simp [htx]
  have hour : ourSyns (p ++ [e]) = ourSyns p := by unfold ourSyns; rw [htxs]
  -- The received part: a received segment without <SYN> is neither an
  -- initial SYN nor a SYN,ACK.
  have hrxs_find : ∀ (f : Rx → Bool), (∀ r, e.rx? = some r → f r = false) →
      (rxs (p ++ [e])).find? f = (rxs p).find? f := by
    intro f hf
    unfold rxs; rw [List.filterMap_append, List.find?_append]
    cases hfp : (List.filterMap Event.rx? p).find? f with
    | some _ => rfl
    | none =>
      cases hre : e.rx? with
      | none => simp [hre]
      | some r => simp [hre, hf r hre]
  have hrxs_any : ∀ (f : Rx → Bool), (∀ r, e.rx? = some r → f r = false) →
      (rxs (p ++ [e])).any f = (rxs p).any f := by
    intro f hf
    unfold rxs; rw [List.filterMap_append, List.any_append]
    cases hre : e.rx? with
    | none => simp [hre]
    | some r => simp [hre, hf r hre]
  have hsyn_f : ∀ r, e.rx? = some r →
      (r.seg.isInitialSyn && r.d.action == .process) = false := by
    intro r hr; simp [Segment.isInitialSyn, hrx r hr]
  have hpeer : peerSyns (p ++ [e]) = peerSyns p := by
    unfold peerSyns
    rw [hrxs_find _ hsyn_f, TcpLayerTopCloseArriveOpenFinRfc.withPrefix_snoc_of]
    rw [List.findSome?_append]
    cases hfs : (withPrefix p).findSome? (fun pe => match pe.2 with
        | .received r =>
          if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg
          else none
        | _ => none) with
    | some _ => rfl
    | none =>
      simp only [Option.none_or, List.findSome?_cons, List.findSome?_nil]
      cases e with
      | received r =>
        have hs := hrx r rfl
        simp [Segment.isSynAck, hs]
      | _ => rfl
  refine ⟨hour, hpeer, ?_⟩
  unfold crossingSyns
  rw [hour, hrxs_any _ hsyn_f]

theorem syns_append_quiet (p : List Event) :
    ∀ q : List Event, (∀ e ∈ q, SynQuiet e) →
      ourSyns (p ++ q) = ourSyns p ∧ peerSyns (p ++ q) = peerSyns p ∧
        crossingSyns (p ++ q) = crossingSyns p := by
  intro q
  induction q using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton q e ih =>
    intro hq
    obtain ⟨h1, h2, h3⟩ := ih (fun e' he' => hq e' (List.mem_append_left _ he'))
    obtain ⟨g1, g2, g3⟩ := syns_snoc_quiet (p ++ q) e (hq e (List.mem_append_right _ (by simp)))
    rw [← List.append_assoc]
    exact ⟨g1.trans h1, g2.trans h2, g3.trans h3⟩

/-- The window-scale agreement of each side's SYNs, as `RowsInv.all_syns_ws`
and `ProcOut.syns` state it. -/
def SynsAgree (p : List Event) : Prop :=
  crossingSyns p = false →
    (∀ s1 ∈ ourSyns p, ∀ s2 ∈ ourSyns p, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ peerSyns p, ∀ s2 ∈ peerSyns p, s1.wsValues.isEmpty = s2.wsValues.isEmpty)

theorem syns_agree_append_quiet (p q : List Event) (hq : ∀ e ∈ q, SynQuiet e)
    (h : SynsAgree p) : SynsAgree (p ++ q) := by
  obtain ⟨h1, h2, h3⟩ := syns_append_quiet p q hq
  unfold SynsAgree at h ⊢
  rw [h1, h2, h3]
  exact h

end TcpLayerTopDataGeneralGoSyns
