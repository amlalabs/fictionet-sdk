import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUserHelpers

/-! # Shared helpers for Phase 2 `call_send` and `call_receive`

Pure `TcpProtoSpec`, `Ring`, `SlotSome`, and `TcpTopInv` preservation helpers
shared by `TcpLayerTopDataSend` and `TcpLayerTopDataRecv`:
* `sentBefore_false_of_ge_max`: proves `sentBefore a p (UInt32.ofNat y) = false`
  for any `ValidTraceUntimed` trace `p` and any `y` in `[max, una + 2^31)`.
* `IsDataUserEntry` preservation of `sendStream`, `written`, `receivedStream`,
  `sentNew`, `lastCall`, `nagleOn`, `reportsOn`, `diffservNow`, `ttlNow`,
  `openedPassively`, `listening`, `listens`, `connectionLive`, `closeCall`,
  `abortCall`, and `receiveState` / `peerFinSeq` / `rcvdData`.
* `ringByteAt` / `ringBytes` / `tcpOcts` / `recv_early_bytes` index helpers.
* Shared `SlotSome`, `ClockInv`, `HostQueueInv`, `NotBeforeInv`, `DueInv`, and
  `tcpTopRel_snoc_hostRefused` preservation lemmas for single-slot `host_send` /
  `host_receive` transitions.
-/

/-! ## The outstanding span and `sentBefore_false_of_ge_max`

The outstanding-span induction is `TcpProtoSpec.SendStream`'s
(`sndFlight_le_window_max_of_eventOk`, `sentOctets_held_of_eventOk`); the
theorems here use it. -/

theorem sndState_snoc (a : Agreed) (p : List Event) (e : Event) :
    sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) :=
  TcpProtoSpec.ZeroWindow.sndState_append a p e

/-- The outstanding sequence space fits the largest scaled peer window,
with one sequence position for an initial SYN or a probe and one for FIN. -/
theorem sndFlight_le_window_max_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (selected : (sndState a p).iss.isSome = true) :
    ((sndState a p).nxt - (sndState a p).una).toNat ≤
      1073725441 + (if (ourFinSeq p).isSome then 1 else 0) :=
  TcpProtoSpec.SendStream.sndFlight_le_window_max_of_eventOk events selected

/-- For any `ValidTraceUntimed` trace `p` whose `sndState` matches `(una, max)`
with `max - una ≤ 1073741826`, every byte `y ∈ [max, una + 2^31)` satisfies
`sentBefore a p (UInt32.ofNat y) = false`. -/
theorem sentBefore_false_of_ge_max {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a p)
    {una max y : Nat}
    (hiss_or : (sndState a p).iss = none ∨
      ((sndState a p).una = UInt32.ofNat una ∧ (sndState a p).nxt = UInt32.ofNat max ∧
       una ≤ max ∧ max - una ≤ 1073741826))
    (hge : max ≤ y) (hlt : y < una + 2147483648) :
    sentBefore a p (UInt32.ofNat y) = false := by
  have events := hv.2.2.2.2.2.2.2.2.2.2
  rcases hiss_or with hnone | ⟨huna, hnxt, hle_um, hdiff⟩
  · unfold sentBefore
    rw [TcpProtoSpec.SendStream.sentOctets_nil_of_iss_none events hnone]; rfl
  · cases hiss : (sndState a p).iss with
    | none =>
      unfold sentBefore; rw [TcpProtoSpec.SendStream.sentOctets_nil_of_iss_none events hiss]; rfl
    | some iss =>
      have hiss_some : (sndState a p).iss.isSome = true := by rw [hiss]; rfl
      have hheld := TcpProtoSpec.SendStream.sentOctets_held_of_eventOk events hiss_some
      unfold sentBefore
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨h, hh, hseq⟩ := List.any_eq_true.mp hany
      have hseq_eq : h.seq = UInt32.ofNat y := beq_iff_eq.mp hseq
      obtain ⟨b1, b2, b3, b4⟩ := hheld h hh
      have hy_sub : (h.seq - (sndState a p).una).toNat = y - una := by
        rw [hseq_eq, huna]
        exact TcpProtoSpec.SendStream.u32_ofNat_sub_ofNat (by omega) (by omega)
      have hnxt_sub : ((sndState a p).nxt - (sndState a p).una).toNat = max - una := by
        rw [hnxt, huna]
        exact TcpProtoSpec.SendStream.u32_ofNat_sub_ofNat hle_um (by omega)
      have hsp := TcpProtoSpec.SendStream.u32_sub_add_split (sndState a p).una h.seq h.keepUntil
      omega

/-! ## `IsDataUserEntry` snoc preservation of streams, settings, and state -/

theorem sendStream_snoc_send {Message : Type} (tr : List (Entry Message))
    (t : Nat) (d : Bytes) (u p : Bool) :
    sendStream (tr ++ [.user t (.send d u p)]) = sendStream tr ++ d := by
  unfold sendStream
  rw [List.filterMap_append, List.flatten_append]
  simp

theorem sendStream_snoc_nonSend {Message : Type} (tr : List (Entry Message)) {e : Entry Message}
    (hne : ∀ t d u p, e ≠ .user t (.send d u p)) :
    sendStream (tr ++ [e]) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append, List.flatten_append]
  cases e with
  | user t c =>
    cases c with
    | send d u p => exact absurd rfl (hne t d u p)
    | _ => simp
  | _ => simp

theorem written_snoc_send {Message : Type} (tr : List (Entry Message))
    (t : Nat) (d : Bytes) (u p : Bool) :
    written (tr ++ [.user t (.send d u p)]) = written tr + d.length := by
  unfold written
  rw [sendStream_snoc_send, List.length_append]

theorem written_snoc_nonSend {Message : Type} (tr : List (Entry Message)) {e : Entry Message}
    (hne : ∀ t d u p, e ≠ .user t (.send d u p)) :
    written (tr ++ [e]) = written tr := by
  unfold written
  rw [sendStream_snoc_nonSend tr hne]

theorem receivedStream_snoc_receive {Message : Type} (tr : List (Entry Message))
    (t : Nat) (d : Bytes) :
    receivedStream (tr ++ [.user t (.receive d)]) = receivedStream tr ++ d := by
  unfold receivedStream
  rw [List.filterMap_append, List.flatten_append]
  simp

theorem receivedStream_snoc_nonReceive {Message : Type} (tr : List (Entry Message)) {e : Entry Message}
    (hne : ∀ t d, e ≠ .user t (.receive d)) :
    receivedStream (tr ++ [e]) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append, List.flatten_append]
  cases e with
  | user t c =>
    cases c with
    | receive d => exact absurd rfl (hne t d)
    | _ => simp
  | _ => simp

theorem sentNew_snoc_dataUser {Message : Type} (a : Agreed) (tr : List (Entry Message))
    {e : Entry Message} (he : IsDataUserEntry e) :
    sentNew a (tr ++ [e]) = sentNew a tr := by
  unfold sentNew
  rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp

theorem lastCall_snoc_dataUser {Message α : Type} (tr : List (Entry Message))
    {e : Entry Message} (he : IsDataUserEntry e) (f : UserCall → Option α)
    (hsend : ∀ d u p, f (.send d u p) = none) (hrecv : ∀ d, f (.receive d) = none) :
    lastCall (tr ++ [e]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
  rcases he with ⟨_, d, u, p, rfl⟩ | ⟨_, d, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · simp [hsend]
  · simp [hrecv]
  · simp
  · simp

theorem proj_snoc_dataUser {Message : Type} (tr : List (Entry Message))
    {e : Entry Message} (he : IsDataUserEntry e) :
    proj (tr ++ [e]) = proj tr := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    exact proj_snoc_none _ _ rfl

theorem settings_read_snoc_dataUser {Message : Type} (defaults : Settings)
    (tr : List (Entry Message)) {e : Entry Message} (he : IsDataUserEntry e) :
    defaults.read (tr ++ [e]) = defaults.read tr := by
  rw [Settings.read_append]
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, rfl⟩ <;> rfl

private theorem settingsNow_snoc_dataUser {Message : Type} (cfg : EndpointConfig)
    (tr : List (Entry Message)) {e : Entry Message} (he : IsDataUserEntry e) :
    settingsNow cfg (tr ++ [e]) = settingsNow cfg tr :=
  settings_read_snoc_dataUser _ tr he

theorem dataUser_preserves_meta {Message : Type} (cfg : EndpointConfig) (a : Agreed)
    (l : List (Ev Message)) (reopened : Bool) {e : Entry Message} (he : IsDataUserEntry e) :
    let tr := entries l
    let tr' := entries (l ++ [.entry e])
    proj tr' = proj tr ∧
    nagleOn cfg tr' = nagleOn cfg tr ∧
    reportsOn cfg tr' = reportsOn cfg tr ∧
    diffservNow cfg tr' = diffservNow cfg tr ∧
    ttlNow cfg tr' = ttlNow cfg tr ∧
    openedPassively tr' = openedPassively tr ∧
    listening tr' = listening tr ∧
    listens (l ++ [.entry e]) = listens l ∧
    connectionLive a tr' reopened = connectionLive a tr reopened ∧
    tr'.any Entry.closeCall = tr.any Entry.closeCall ∧
    tr'.any Entry.abortCall = tr.any Entry.abortCall := by
  intro tr tr'
  have htr' : tr' = tr ++ [e] := entries_snoc_entry l e
  have hpr : proj tr' = proj tr := by rw [htr']; exact proj_snoc_dataUser tr he
  have hcl_f : Entry.closeCall e = false := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hab_f : Entry.abortCall e = false := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hop_f : Entry.openCall e = false := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  refine ⟨hpr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nagleOn; rw [htr', settingsNow_snoc_dataUser cfg tr he]
  · unfold reportsOn; rw [htr', settingsNow_snoc_dataUser cfg tr he]
  · unfold diffservNow; rw [htr', settingsNow_snoc_dataUser cfg tr he]
  · unfold ttlNow; rw [htr', settingsNow_snoc_dataUser cfg tr he]
  · unfold openedPassively; rw [htr', lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold listening; rw [hpr, htr', lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold listens; rw [entries_snoc_entry, lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold connectionLive; rw [hpr, htr', List.any_append]; simp [hop_f]
  · rw [htr', List.any_append]; simp [hcl_f]
  · rw [htr', List.any_append]; simp [hab_f]

theorem dataUser_ne_sent {Message : Type} {e : Entry Message} (he : IsDataUserEntry e)
    (s : Tx) (n : SendMore) : e ≠ .sent s n := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    intro h <;> cases h

theorem dataUser_preserves_extra {Message : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) {e : Entry Message} (he : IsDataUserEntry e) :
    cubicOn (tr ++ [e]) = cubicOn tr ∧
    r2Now cfg (tr ++ [e]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [e]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [e]) = keepAliveNow cfg tr ∧
    congestionNow (tr ++ [e]) = congestionNow tr ∧
    dupAcks a (tr ++ [e]) = dupAcks a tr ∧
    inRecovery a (tr ++ [e]) = inRecovery a tr ∧
    lossEpisode a (tr ++ [e]) = lossEpisode a tr ∧
    reducedThisWindow a (tr ++ [e]) = reducedThisWindow a tr := by
  have hcn : congestionNow (tr ++ [e]) = congestionNow tr := by
    unfold congestionNow
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hda : dupAcks a (tr ++ [e]) = dupAcks a tr := by
    unfold dupAcks; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hir : inRecovery a (tr ++ [e]) = inRecovery a tr := by
    unfold inRecovery; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hle : lossEpisode a (tr ++ [e]) = lossEpisode a tr := by
    unfold lossEpisode; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hlro : lastReductionOffset a (tr ++ [e]) = lastReductionOffset a tr := by
    unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  refine ⟨?_, ?_, ?_, ?_, hcn, hda, hir, hle, ?_⟩
  · unfold cubicOn; rw [settings_read_snoc_dataUser _ tr he]
  · unfold r2Now; rw [settingsNow_snoc_dataUser cfg tr he]
  · unfold userTimeoutNow; rw [settings_read_snoc_dataUser _ tr he]
  · unfold keepAliveNow; rw [settingsNow_snoc_dataUser cfg tr he]
  · unfold reducedThisWindow; rw [hlro, proj_snoc_dataUser tr he, sentNew_snoc_dataUser a tr he]

theorem lastReductionOffset_snoc_dataUser {Message : Type} (a : Agreed)
    (tr : List (Entry Message)) {e : Entry Message} (he : IsDataUserEntry e) :
    lastReductionOffset a (tr ++ [e]) = lastReductionOffset a tr := by
  unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

theorem listenCarried_snoc_nonSetting {Message : Type} {a : Agreed}
    {l : List (Ev Message)} {e : Entry Message}
    (hph_snoc : phase a (proj (entries (l ++ [Ev.entry e]))) ≠ .start)
    (hns : ∀ t c, e = .user t c → isListenerSetting c = false) :
    listenCarried a (l ++ [Ev.entry e]) = listenCarried a l := by
  have hpre : startPrefix a (l ++ [Ev.entry e]) = startPrefix a l := by
    unfold startPrefix
    have hlen : (l ++ [Ev.entry e]).length + 1 = (l.length + 1) + 1 := by simp
    rw [hlen, List.range_succ, List.filter_append]
    have hlast_f : (phase a (proj (entries ((l ++ [Ev.entry e]).take (l.length + 1)))) == .start) = false := by
      rw [show (l ++ [Ev.entry e]).take (l.length + 1) = l ++ [Ev.entry e] from
        List.take_of_length_le (by simp)]
      exact beq_false_of_ne hph_snoc
    simp only [List.filter_cons, List.filter_nil, hlast_f, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    have hflt : (List.range (l.length + 1)).filter
        (fun n => phase a (proj (entries ((l ++ [Ev.entry e]).take n))) == .start) =
        (List.range (l.length + 1)).filter
        (fun n => phase a (proj (entries (l.take n))) == .start) := by
      apply List.filter_congr
      intro n hn
      rw [List.mem_range] at hn
      rw [List.take_append_of_le_length (by omega)]
    rw [hflt]
    set idx := ((List.range (l.length + 1)).filter
      (fun n => phase a (proj (entries (l.take n))) == .start)).getLast?.getD 0
    have hidx_le : idx ≤ l.length := by
      dsimp only [idx]
      cases hgl : ((List.range (l.length + 1)).filter
          (fun n => phase a (proj (entries (l.take n))) == .start)).getLast? with
      | none => exact Nat.zero_le _
      | some k =>
        have hmem := List.mem_filter.mp (List.mem_of_getLast? hgl)
        have hlt := List.mem_range.mp hmem.1
        exact Nat.le_of_lt_succ hlt
    exact List.take_append_of_le_length hidx_le
  unfold listenCarried
  dsimp only
  rw [hpre]
  congr 1
  have hpre_le : (startPrefix a l).length ≤ l.length := by
    unfold startPrefix; simp
  rw [List.drop_append_of_le_length hpre_le, List.filter_append]
  cases e with
  | user t c => simp [hns t c rfl]
  | _ => simp

private theorem takeWhile_append_of_false {α : Type} (p : α → Bool) (xs : List α) (e : α)
    (hf : p e = false) :
    (xs ++ [e]).takeWhile p = xs.takeWhile p := by
  induction xs with
  | nil => simp [List.takeWhile, hf]
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile]
    cases hpa : p a <;> simp [hpa, ih]

private theorem takeWhile_length_le {α : Type} (p : α → Bool) (xs : List α) :
    (xs.takeWhile p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.takeWhile, List.length_cons]
    cases p a
    · simp
    · simp; omega

theorem rtoAtReaction_snoc_nonReact {Message : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (e : Entry Message) (i : Nat)
    (hi : i < tr.length) (hnr : e.isReaction = false) :
    rtoAtReaction p a (tr ++ [e]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction reactionEnd
  dsimp only
  rw [List.drop_append_of_le_length (by omega),
      takeWhile_append_of_false Entry.isReaction _ e hnr]
  have hle : i + 1 + ((tr.drop (i + 1)).takeWhile Entry.isReaction).length ≤ tr.length := by
    have h1 := takeWhile_length_le Entry.isReaction (tr.drop (i + 1))
    simp only [List.length_drop] at h1
    omega
  rw [List.take_append_of_le_length hle]

theorem connectionLive_of_listening {Message : Type} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool}
    (hlis : listening tr = true) :
    connectionLive a tr reopened = true := by
  unfold listening at hlis
  simp only [Bool.and_eq_true, beq_iff_eq] at hlis
  obtain ⟨⟨⟨hlc, hne⟩, _⟩, _⟩ := hlis
  have hop : tr.any Entry.openCall = true := by
    unfold lastCall at hlc
    have hmem := List.mem_of_head? hlc
    obtain ⟨e, he, hfm⟩ := List.mem_filterMap.mp hmem
    refine List.any_eq_true.mpr ⟨e, List.mem_reverse.mp he, ?_⟩
    cases e with
    | user _ c =>
      cases c with
      | openPassive _ => rfl
      | openActive _ _ _ => rfl
      | _ => simp at hfm
    | _ => simp at hfm
  unfold connectionLive
  simp [hop, hne]

theorem peerFinSeq_none_of_peerSyn_none {net : Network} {cfg : LocalConfig} (a : Agreed) (p : List Event)
    (hevs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (hps : peerSyn p = none) :
    peerFinSeq a p = none := by
  have hrs : receiveState a p = none := by
    have haux : ∀ p0, (∀ pe ∈ withPrefix p0, EventOk net cfg a pe) →
        peerSyn p0 = none → receiveState a p0 = none := by
      intro p0
      induction p0 using List.reverseRecOn with
      | nil => intro _ _; rfl
      | append_singleton pre ev ih =>
        intro hevs' hps'
        have hpre_evs : ∀ pe ∈ withPrefix pre, EventOk net cfg a pe := fun pe hpe =>
          hevs' pe (by rw [TcpProtoSpec.Progress.withPrefix_append]; exact List.mem_append_left _ hpe)
        have hev_ok : EventOk net cfg a (pre, ev) :=
          hevs' (pre, ev) (by rw [TcpProtoSpec.Progress.withPrefix_append]; exact List.mem_append_right _ (List.mem_singleton_self _))
        have hps_pre : peerSyn pre = none := by
          unfold peerSyn rxs at hps' ⊢
          rw [List.filterMap_append, List.find?_append] at hps'
          cases h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) with
          | none => rfl
          | some _ => rw [h0] at hps'; simp at hps'
        have hpre_none := ih hpre_evs hps_pre
        unfold receiveState
        rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append]
        change receiveStep a (receiveState a pre) (pre, ev) = none
        rw [hpre_none]
        cases ev with
        | received r =>
          unfold receiveStep
          have hnot : (r.d.action == .process && r.seg.isSyn) = false := by
            unfold peerSyn rxs at hps'
            rw [List.filterMap_append, List.find?_append] at hps'
            have h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) = none := hps_pre
            rw [h0] at hps'
            simp only [Option.none_or, List.filterMap_cons, Event.rx?, List.filterMap_nil,
              List.find?_cons] at hps'
            cases h1 : (r.seg.isSyn && r.d.action == .process) with
            | true => rw [h1] at hps'; cases hps'
            | false => rw [Bool.and_comm]; exact h1
          have hnot_proc : r.d.action ≠ .process := by
            intro hact
            have hsyn := TcpProtoSpec.SendStream.isSyn_of_process_of_peerSyn_none hev_ok (by rw [hps_pre]; simp) hact
            simp [hact, hsyn] at hnot
          have hntaken : r.taken = false := by
            unfold Rx.taken
            cases h2 : (r.d.action == .process) with
            | false => simp
            | true => exact False.elim (hnot_proc (beq_iff_eq.mp h2))
          unfold receiveArrival
          simp [hntaken]
        | _ => rfl
    exact haux p hevs hps
  unfold peerFinSeq; rw [hrs]; rfl

theorem receivedStream_le_rcvdData_of_trace {Message : Type} {a : Agreed}
    {tr : List (Entry Message)} (hrd : ReceiveDataOk a tr) :
    (receivedStream tr).length ≤ rcvdData a (proj tr) := by
  have hrcvd_mono : ∀ p1 p2, rcvdData a p1 ≤ rcvdData a (p1 ++ p2) := by
    intro p1 p2
    unfold rcvdData
    have haux : ∀ acc xs ys, withPrefixAux acc (xs ++ ys) =
        withPrefixAux acc xs ++ withPrefixAux (acc ++ xs) ys := by
      intro acc xs ys
      induction xs generalizing acc with
      | nil => simp [withPrefixAux]
      | cons a t ih => simp [withPrefixAux, ih (acc ++ [a]), List.append_assoc]
    have hwp : withPrefix (p1 ++ p2) = withPrefix p1 ++ withPrefixAux p1 p2 := by
      unfold withPrefix; simpa using haux [] p1 p2
    rw [hwp, List.map_append, List.sum_append]; omega
  induction tr using List.reverseRecOn with
  | nil => simp [receivedStream]
  | append_singleton pre e ih =>
    have hpre : ReceiveDataOk a pre := fun pe hpe =>
      hrd pe (by rw [TcpLayerUser.prefixes_snoc]; exact List.mem_append_left _ hpe)
    have he := hrd (pre, e) (by rw [TcpLayerUser.prefixes_snoc]; exact List.mem_append_right _ List.mem_cons_self)
    cases e with
    | user t c =>
      cases c with
      | receive d =>
        rw [receivedStream_snoc_receive, List.length_append, proj_snoc_none _ _ rfl]
        exact he.1
      | close =>
        rw [receivedStream_snoc_nonReceive _ (fun _ _ h => by cases h), proj_append]
        exact Nat.le_trans (ih hpre) (hrcvd_mono _ _)
      | _ =>
        rw [receivedStream_snoc_nonReceive _ (fun _ _ h => by cases h), proj_snoc_none _ _ rfl]
        exact ih hpre
    | _ =>
      rw [receivedStream_snoc_nonReceive _ (fun _ _ h => by cases h), proj_append]
      exact Nat.le_trans (ih hpre) (hrcvd_mono _ _)

/-! ## `ringByteAt`, `ringBytes`, `tcpOcts`, and `recv_early_bytes` helpers -/

theorem tcpOcts_length (xs : List U8) : (tcpOcts xs).length = xs.length :=
  List.length_map _

theorem tcpOcts_getD (xs : List U8) (i : Nat) (hi : i < xs.length) :
    (tcpOcts xs).getD i 0 = UInt8.ofNat (xs.getD i 0#u8).val := by
  have hi' : i < (tcpOcts xs).length := by rw [tcpOcts_length]; exact hi
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
  simp [tcpOcts]

theorem ringByteAt_eq_of_ringBytes_getElem? {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (hwf : RingWf lw r)
    {k : Nat} (hk : k < r.len.val) :
    (ringBytes lw r)[k]? = some ((lw.view r.storage).val.getD ((r.start.val + k) % (lw.view r.storage).length) 0#u8) ∧
    (tcpOcts (ringBytes lw r)).getD k 0 = ringByteAt lw r k := by
  have hcap_pos : 0 < (lw.view r.storage).length := by have := hwf.2.1; omega
  have hcap_ne : (lw.view r.storage).length ≠ 0 := by omega
  have hlen : (ringBytes lw r).length = r.len.val := ringSlice_length _ _ _ hcap_pos
  have hmod : (r.start.val + k) % (lw.view r.storage).length < (lw.view r.storage).length :=
    Nat.mod_lt _ hcap_pos
  have hget : (ringBytes lw r)[k]? = some ((lw.view r.storage).val.getD ((r.start.val + k) % (lw.view r.storage).length) 0#u8) := by
    unfold ringBytes
    rw [ringSlice_getElem? hcap_pos hk, List.getD_eq_getElem _ _ hmod, List.getElem?_eq_getElem hmod]
  refine ⟨hget, ?_⟩
  rw [tcpOcts_getD _ _ (by rw [hlen]; exact hk)]
  unfold ringByteAt
  simp only [hcap_ne, ↓reduceIte]
  have hgd : (ringBytes lw r).getD k 0#u8 =
      (lw.view r.storage).val.getD ((r.start.val + k) % (lw.view r.storage).length) 0#u8 := by
    rw [List.getD_eq_getElem?_getD, hget]; rfl
  rw [hgd]

theorem ringByteAt_consume_early {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r r' : ring.Ring B) (n d : Nat)
    (hcap_pos : 0 < (lw.view r.storage).length)
    (hn_le : n ≤ r.len.val)
    (hst : r'.storage = r.storage)
    (hstart : r'.start.val = (r.start.val + n) % (lw.view r.storage).length)
    (hlen : r'.len.val = r.len.val - n) :
    ringByteAt lw r' (r'.len.val + d) = ringByteAt lw r (r.len.val + d) := by
  unfold ringByteAt
  rw [hst]
  have hne : (lw.view r.storage).length ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  congr 1; congr 1; congr 1
  rw [hstart, hlen]
  set cap := (lw.view r.storage).length
  have h1 : ((r.start.val + n) % cap + (r.len.val - n + d)) % cap =
      ((r.start.val + n) + (r.len.val - n + d)) % cap := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  congr 1; omega

/-! ## `SlotSome` & host-step invariant helpers (`ClockInv`, `HostQueueInv`, `NotBeforeInv`, `DueInv`, `hostRefused`) -/

variable {M Bf Rn Rw Ow : Type}

theorem slotSome_of_row_some
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    (hcnt_ex : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row)) :
    SlotSome mem s i row := by
  obtain ⟨n, hcnt⟩ := hcnt_ex
  refine ⟨n, hcnt, ?_, hrow⟩
  by_contra hnot
  have hnone := laws.rows.2.2.1 s.rows n i hcnt (by omega)
  rw [hrow] at hnone
  cases TcpLayerArrive.ok_inj hnone

theorem slotSome_update_iff
    {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {i0 : Usize} {row0' : conn.Conn Bf Rn}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hother : ∀ i, i ≠ i0 →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i)
    (hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i0 = ok (some row0'))
    (i : Usize) (row : conn.Conn Bf Rn) :
    SlotSome mem s' i row ↔
      (i = i0 ∧ row = row0' ∧ ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧ i0.val < n.val) ∨
      (i ≠ i0 ∧ SlotSome mem s i row) := by
  constructor
  · rintro ⟨n, hc, hlt, hr⟩
    rw [hcnt] at hc
    by_cases heq : i = i0
    · subst heq
      rw [hat] at hr
      obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr)
      exact Or.inl ⟨rfl, rfl, n, hc, hlt⟩
    · rw [hother i heq] at hr
      exact Or.inr ⟨heq, n, hc, hlt, hr⟩
  · rintro (⟨rfl, rfl, n, hc, hlt⟩ | ⟨hne, n, hc, hlt, hr⟩)
    · exact ⟨n, by rw [hcnt]; exact hc, hlt, hat⟩
    · exact ⟨n, by rw [hcnt]; exact hc, hlt, by rw [hother i hne]; exact hr⟩

theorem outstanding_una_true (st : SndState) (u m : Nat)
    (hiss : st.iss.isSome = true) (huna : st.una = UInt32.ofNat u) (hnxt : st.nxt = UInt32.ofNat m)
    (hlt : u < m) (hdiff : m - u ≤ 1073741826) :
    outstanding st (UInt32.ofNat u) = true := by
  unfold outstanding
  rw [hiss, Bool.true_and, TcpProtoSpec.SendStream.inRange32_toNat, huna, hnxt]
  have hzero : (UInt32.ofNat u - UInt32.ofNat u).toNat = 0 := by
    change ((UInt32.ofNat u).toBitVec - (UInt32.ofNat u).toBitVec).toNat = 0; simp
  have hsub : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u := by
    rw [UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
    have h1 : m % 4294967296 = (u + (m - u)) % 4294967296 := by congr 1; omega
    omega
  rw [hzero, hsub]; simp [hlt]

theorem retrans_rto_snoc_dataUser {Message : Type}
    (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) {e : Entry Message}
    (he : IsDataUserEntry e) :
    (∀ y, outstanding (sndState a (proj tr)) y = true →
      stalledSince a (tr ++ [e]) y = stalledSince a tr y) ∧
    (∀ y, outstanding (sndState a (proj tr)) y = true →
      rtoProbeSince a (tr ++ [e]) y = rtoProbeSince a tr y) ∧
    (∀ y k, outstanding (sndState a (proj tr)) y = true →
      sameStall a tr y k tr.length → sameStall a (tr ++ [e]) y k (tr ++ [e]).length) ∧
    rtoAfter p a (tr ++ [e]) = rtoAfter p a tr ∧
    (∀ y, lastSend p a (tr ++ [e]) y = lastSend p a tr y) := by
  have hproj : proj (tr ++ [e]) = proj tr := proj_snoc_dataUser tr he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hout
    unfold stalledSince
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj, hout]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
  · intro y hout
    refine TcpLayerTopInv.rtoProbeSince_snoc_keep a tr e y ?_ ?_ ?_ ?_
    · rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        intro _ _ h <;> cases h
    · rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        intro _ _ _ h <;> cases h
    · rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        intro _ _ h <;> cases h
    unfold probeTransmissions
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj, hout]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
  · intro y k hout ⟨hk, hmid, hrx⟩
    have hlen : (tr ++ [e]).length = tr.length + 1 := by simp
    refine ⟨by omega, fun l hl1 hl2 => ?_, fun l r m hl1 hl2 hl => ?_⟩
    · have htake_end : proj ((tr ++ [e]).take (tr ++ [e]).length) = proj tr := by
        rw [List.take_length, hproj]
      rw [htake_end]
      rcases Nat.lt_or_eq_of_le (show l ≤ tr.length + 1 by omega) with hlt | heq
      · have hle : l ≤ tr.length := by omega
        rw [List.take_append_of_le_length hle]
        have := hmid l hl1 hle
        rw [List.take_length] at this; exact this
      · rw [heq, ← hlen, List.take_length, hproj]
        exact ⟨hout, rfl⟩
    · have hlt : l < tr.length := by
        by_contra hge
        have heq : l = tr.length := by omega
        subst heq; simp at hl
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hl
      rw [List.getElem?_append_left hlt] at hl
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.take_append_of_le_length (by omega)]
      exact hrx l r m hl1 hlt hl
  · unfold rtoAfter
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      (simp only [rtoStep, hproj]; cases established a (proj tr) <;> simp)
  · intro y
    unfold lastSend
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

theorem urgentEndOffset_snoc_refused {Message : Type} (tr : List (Entry Message))
    (t : Nat) (c : UserCall) (w : CallError) :
    urgentEndOffset (tr ++ [.refused t c w]) = urgentEndOffset tr := by
  unfold urgentEndOffset
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

#print axioms sentBefore_false_of_ge_max
#print axioms sndFlight_le_window_max_of_eventOk
#print axioms dataUser_preserves_meta
#print axioms outstanding_una_true
#print axioms retrans_rto_snoc_dataUser
#print axioms urgentEndOffset_snoc_refused

end TcpLayerTopDataUserHelpers
