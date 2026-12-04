import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Reopen.EvEndsOfMemOwn
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseReopen

private theorem withPrefix_append_left {xs ys : List Event} {pe : List Event × Event}
    (h : pe ∈ withPrefix xs) : pe ∈ withPrefix (xs ++ ys) := by
  suffices ∀ acc xs ys, ∀ pe ∈ withPrefixAux acc xs, pe ∈ withPrefixAux acc (xs ++ ys) from
    this [] xs ys pe h
  intro acc xs ys
  induction xs generalizing acc with
  | nil => intro _ h0; cases h0
  | cons z zs ih =>
    intro pe hpe
    simp only [List.cons_append, withPrefixAux, List.mem_cons] at hpe ⊢
    rcases hpe with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (ih (acc ++ [z]) pe hrest)

private theorem mem_of_mem_withPrefix_snd {xs : List Event} {q : List Event × Event}
    (h : q ∈ withPrefix xs) : q.2 ∈ xs := by
  suffices ∀ acc xs, ∀ q ∈ withPrefixAux acc xs, q.2 ∈ xs from this [] xs q h
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h0; cases h0
  | cons z zs ih =>
    intro q hq
    simp only [withPrefixAux, List.mem_cons] at hq
    rcases hq with rfl | hrest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih (acc ++ [z]) q hrest)

private theorem no_sent_of_eventOk_phase_start {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a : Agreed} {p : List Event}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe)
    (hph : phase a p = .start)
    (hnorx : ∀ r, Event.received r ∉ p) :
    ∀ x, Event.sent x ∉ p := by
  intro x hx
  obtain ⟨pre, suf, hp⟩ := List.append_of_mem hx
  have hmem_wp : (pre, Event.sent x) ∈ withPrefix p := by
    rw [hp]
    have h1 : (pre, Event.sent x) ∈ withPrefix (pre ++ [Event.sent x]) := by
      rw [withPrefix_snoc]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have h2 := withPrefix_append_left (xs := pre ++ [Event.sent x]) (ys := suf) h1
    simpa [List.append_assoc] using h2
  have hsr := (hEvs (pre, Event.sent x) hmem_wp).2.2.2.2.2.2.2.1
  have hph_pre : phase a pre = .start := by
    have h1 : phase a (pre ++ (Event.sent x :: suf)) = .start := by rwa [← hp]
    exact phase_start_prefix h1
  have hps_hos := peerSyn_none_of_phase_start hph
  have hsyn_false : x.seg.header.flags.syn = false := by
    by_contra hs
    have hst : x.seg.header.flags.syn = true := by cases h0 : x.seg.header.flags.syn <;> simp_all
    have hmem_tx : x ∈ txs p := List.mem_filterMap.mpr ⟨.sent x, hx, rfl⟩
    have hmem_syn : x.seg ∈ ourSyns p :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hmem_tx, rfl⟩, hst⟩
    rw [hps_hos.2] at hmem_syn; cases hmem_syn
  by_cases hrst : x.seg.header.flags.rst = true
  · have howed_nil : owedReplies a pre = [] := by
      have hnorx_pre : ∀ r, Event.received r ∉ pre := fun r hr =>
        hnorx r (by rw [hp]; exact List.mem_append_left _ hr)
      have hfold : ∀ (qs : List (List Event × Event)),
          (∀ q ∈ qs, ∀ r, q.2 ≠ Event.received r) →
          qs.foldl (TcpProtoSpec.owedStep a) [] = [] := by
        intro qs hqs
        induction qs with
        | nil => rfl
        | cons q rest ih =>
          simp only [List.foldl_cons]
          have hq := hqs q (List.mem_cons_self ..)
          have hstep : TcpProtoSpec.owedStep a [] q = [] := by
            cases hq2 : q.2 with
            | received r => exact absurd hq2 (hq r)
            | sent _ => simp [TcpProtoSpec.owedStep, TcpProtoSpec.removeAnsweredRst, hq2]
            | cwndReduced _ => simp [TcpProtoSpec.owedStep, hq2]
            | pathMtuReduced _ _ => simp [TcpProtoSpec.owedStep, hq2]
            | pathMtuConfirmed _ _ => simp [TcpProtoSpec.owedStep, hq2]
            | pathProbeRequested _ _ _ => simp [TcpProtoSpec.owedStep, hq2]
            | closeRequested _ => simp [TcpProtoSpec.owedStep, hq2]
            | closed _ _ => simp [TcpProtoSpec.owedStep, hq2]
          rw [hstep]
          exact ih (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq'))
      unfold owedReplies
      apply hfold
      intro q hq r hr
      have hmem_pre := mem_of_mem_withPrefix_snd hq
      rw [hr] at hmem_pre
      exact hnorx_pre r hmem_pre
    have hab := hsr.2.2.1
    rw [howed_nil] at hab
    have habMay := (hab hrst).1
    unfold abortMayRst synced at habMay
    rw [hph_pre] at habMay
    simp at habMay
  · have hrst_false : x.seg.header.flags.rst = false := by
      cases h0 : x.seg.header.flags.rst <;> simp_all
    have hsync := (hsr.2.2.2.2.2.2.1 hsyn_false hrst_false).1
    unfold synced at hsync; rw [hph_pre] at hsync; cases hsync

private theorem subLog_locate {M : Type} (nm : Nat) :
    ∀ (L : List (HostEv M)) (mIdx : Nat), mIdx < (subLog nm L).length →
      ∃ j < L.length, ∃ x, L[j]? = some (HostEv.conn nm x) ∧
        (subLog nm (L.take j)).length = mIdx ∧ (subLog nm L)[mIdx]? = some x := by
  intro L
  induction L with
  | nil => intro _ hM; simp [subLog] at hM
  | cons e rest ih =>
    intro mIdx hM
    cases e with
    | conn n x =>
      by_cases hn : n = nm
      · subst hn
        cases mIdx with
        | zero => exact ⟨0, by simp, x, rfl, rfl, by simp [subLog]⟩
        | succ m =>
          simp only [subLog, ↓reduceIte, List.length_cons] at hM
          obtain ⟨j, hj, y, hLy, hsub_j, hsub_m⟩ := ih m (by omega)
          exact ⟨j + 1, by simp; omega, y, hLy, by simp [subLog, hsub_j], by simp [subLog, hsub_m]⟩
      · simp only [subLog, hn, ↓reduceIte] at hM ⊢
        obtain ⟨j, hj, y, hLy, hsub_j, hsub_m⟩ := ih mIdx hM
        exact ⟨j + 1, by simp; omega, y, hLy, by simp [subLog, hn, hsub_j], hsub_m⟩
    | _ =>
      simp only [subLog] at hM ⊢
      obtain ⟨j, hj, y, hLy, hsub_j, hsub_m⟩ := ih mIdx hM
      exact ⟨j + 1, by simp; omega, y, hLy, by simp [subLog, hsub_j], hsub_m⟩

end TcpLayerTopCloseReopen
