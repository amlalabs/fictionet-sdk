import TcpLayerTopDataUser
import TcpLayerTopDataRelOnTime
import TcpLayerTopDataArriveText
import TcpLayerTopTimersTickSlot
import TcpProtoSpec.SendStream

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRfc
open TcpLayerTopDataKept TcpLayerTopDataRelOnTime

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUserHelpers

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

theorem sndFlight_lt_half_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (selected : (sndState a p).iss.isSome = true) :
    ((sndState a p).nxt - (sndState a p).una).toNat < 2147483648 :=
  TcpProtoSpec.SendStream.sndFlight_lt_half_of_eventOk events selected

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

private theorem settings_read_snoc_dataUser {Message : Type} (defaults : Settings)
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

private theorem dataUser_ne_sent {Message : Type} {e : Entry Message} (he : IsDataUserEntry e)
    (s : Tx) (n : SendMore) : e ≠ .sent s n := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    intro h <;> cases h

private theorem dataUser_ne_cong {Message : Type} {e : Entry Message} (he : IsDataUserEntry e)
    (t : Nat) (c : CongestionVars) : e ≠ .congestion t c := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    intro h <;> cases h

private theorem dataUser_preserves_extra {Message : Type} (cfg : EndpointConfig) (a : Agreed)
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

theorem dataUser_preserves_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {last : Inc Msg}
    {e : Entry Msg} (he : IsDataUserEntry e)
    (hm : RowMatchesInc lwB lwE l nm row last)
    (hst : row'.state = row.state) (hends : row'.ends = row.ends)
    (hag : row'.agreed = row.agreed) (hcong : row'.congestion = row.congestion)
    (hsettings : row'.settings = row.settings) (hecn : row'.ecn = row.ecn)
    (hkarn : row'.karn = row.karn) (htim : row'.timers = row.timers)
    (huna : row'.send.una = row.send.una) (hmax : row'.send.max = row.send.max)
    (hiss : row'.send.iss = row.send.iss)
    (hfin : row'.send.fin = row.send.fin)
    (hnag : row'.nagle = row.nagle) (_hret : row'.retrans = row.retrans)
    (hut : row'.user_timeout_ms = row.user_timeout_ms) (hka : row'.keep_alive_ms = row.keep_alive_ms)
    (_hrep : row'.reports = row.reports) (htos : row'.tos = row.tos)
    (hhop : row'.hop_limit = row.hop_limit) (hop : row'.opened = row.opened)
    (hloss_fl : row'.send_cold.loss_flight = row.send_cold.loss_flight)
    (hep_bud : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget)
    (hep_sent : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent)
    (hep_last : row'.send_cold.ep_last_seq = row.send_cold.ep_last_seq)
    (hep_at : row'.send_cold.ep_last_at = row.send_cold.ep_last_at)
    (hprev_st : row'.send_cold.prev_loss_start = row.send_cold.prev_loss_start)
    (hprev_end : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (hhas_rxw : row'.has_rx_ack_window = row.has_rx_ack_window)
    (hlast_rxw : row'.last_rx_ack_window = row.last_rx_ack_window) :
    let last' : Inc Msg := { last with own := last.own ++ [.entry e] }
    let tr' := entries last'.log
    (nagleOn tcpEndpointConfig tr' = (match row'.nagle with | .On => true | .Off => false) ∧
     cubicOn tr' = (match row'.settings.algorithm with | .Cubic => true | .Reno => false) ∧
     r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr') =
       (if row'.settings.r2_ms = seq.FAR then none else some (.timeoutsAndElapsed 4 row'.settings.r2_ms.val)) ∧
     userTimeoutNow tr' = (if row'.user_timeout_ms = seq.FAR then none else some row'.user_timeout_ms.val) ∧
     (keepAliveNow tcpEndpointConfig tr').1 = (row'.keep_alive_ms != seq.FAR) ∧
     (row'.keep_alive_ms ≠ seq.FAR → (keepAliveNow tcpEndpointConfig tr').2 = row'.keep_alive_ms.val) ∧
     reportsOn tcpEndpointConfig tr' = (match row'.settings.reports with | .On => true | .Off => false) ∧
     diffservNow tcpEndpointConfig tr' = row'.tos.val / 4 ∧
     ttlNow tcpEndpointConfig tr' = (match row'.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
     openedPassively tr' = (match row'.opened with | .Passive => true | .Active => false)) ∧
    (HasFourTuple row'.state → established last'.agreed last'.proto = true →
      (∃ c, congestionNow tr' = some c ∧
        c.cwnd = row'.congestion.cwnd.val ∧ c.ssthresh = row'.congestion.ssthresh.val ∧ c.smss = row'.congestion.mss.val) ∧
      row'.agreed.send_mss.val ≤ row'.congestion.mss.val ∧
      row'.congestion.mss.val ≤
        min last'.agreed.sendMss (match row'.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
          (match row'.agreed.stamps with | .On => 12 | .Off => 0) ∧
      (row'.congestion.duplicate_acks.val ≥ 3 ↔ dupAcks last'.agreed tr' ≥ 3) ∧
      (row'.congestion.duplicate_acks.val < 3 → row'.congestion.duplicate_acks.val = dupAcks last'.agreed tr') ∧
      (row'.congestion.recovery = .Fast ↔
        (inRecovery last'.agreed tr' = true ∨ (lossEpisode last'.agreed tr').1.isSome = true)) ∧
      (inRecovery last'.agreed tr' = true → (lossEpisode last'.agreed tr').1.isSome = true) ∧
      (∀ ep, (lossEpisode last'.agreed tr').1 = some ep →
        ep.recover = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        ep.flight = row'.send_cold.loss_flight.val ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val ∧
        row'.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
        (row'.send_cold.ep_seg_sent.val > 0 → row'.send_cold.ep_last_seq.val < row'.send.max.val ∧
          RoundLast last'.agreed tr' row'.send_cold.ep_last_seq.val row'.send_cold.ep_last_at.val) ∧
        RoundSync last'.agreed tr' ep row'.send.una.val row'.send.max.val
          row'.send_cold.ep_seg_sent.val row'.send_cold.ep_seg_budget.val) ∧
      ((rtoRecoveryPoint last'.agreed tr' ≠ none →
          row'.send.una.val ≤ row'.congestion.recover.val + 1) ∧
        (∀ rp, rtoRecoveryPoint last'.agreed tr' = some rp →
          rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
          row'.congestion.recover.val + 1 ≤ row'.send.max.val)) ∧
      (row'.has_rx_ack_window = true ↔
        ((rxs last'.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).isEmpty = false) ∧
      (∀ r, ((rxs last'.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast? = some r →
        row'.last_rx_ack_window.val = r.seg.header.window.toNat) ∧
      (match (lossEpisode last'.agreed tr').2 with
       | none => row'.send_cold.prev_loss_end = 0#u64
       | some w =>
           row'.send_cold.prev_loss_end ≠ 0#u64 ∧
           UInt32.ofNat row'.send_cold.prev_loss_start.val = w.start ∧
           UInt32.ofNat row'.send_cold.prev_loss_end.val = w.windowEnd ∧
           row'.send_cold.prev_loss_start.val < row'.send_cold.prev_loss_end.val ∧
           ((lossEpisode last'.agreed tr').1 = none →
             row'.send.una.val < row'.send_cold.prev_loss_end.val) ∧
           row'.send_cold.prev_loss_end.val - row'.send_cold.prev_loss_start.val < 2147483648 ∧
           row'.send_cold.prev_loss_start.val - row'.send.una.val < 2147483648 ∧
           row'.send_cold.prev_loss_end.val - row'.send.una.val < 2147483648) ∧
      (∀ i s n, i < tr'.length → tr'[i]? = some (.sent s n) →
          streamSend last'.agreed (proj (tr'.take i)) s.seg = true →
          ∀ y : Nat, row'.send.una.val ≤ y → y < row'.send.max.val →
            occupies s.seg (UInt32.ofNat y) = true →
            (∀ k, i < k → k ≤ tr'.length →
              outstanding (sndState last'.agreed (proj (tr'.take k))) (UInt32.ofNat y) = true) →
            let caSum := (((List.range tr'.length).filter (fun k => i < k ∧ k ≤ tr'.length - 1)).map
              fun k => match tr'[k]?, congestionNow (tr'.take k) with
                | some (.congestion _ c), some pc =>
                  if cubicOn (tr'.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                     caGrowth last'.agreed (tr'.take k) = true
                  then c.cwnd - pc.cwnd else 0
                | _, _ => 0).sum
            (row'.congestion.round_end.val ≤ y → caSum = 0) ∧
            (y < row'.congestion.round_end.val → caSum ≤ maxSmssInRange tr' i (tr'.length - 1))) ∧
      rowRepairHistory row' last') ∧
    (HasFourTuple row'.state →
      (ectEver last'.proto = true → row'.agreed.ecn = .On) ∧
      (ecnMayMark last'.proto = true → row'.agreed.ecn = .On) ∧
      (ecnRequired last'.proto = true → (peerSyn last'.proto).isSome = true → row'.agreed.ecn = .On) ∧
      (eceOn last'.proto = true ↔ row'.ecn.ece_owed = true) ∧
      (cwrPending last'.agreed last'.proto = true → row'.ecn.cwr_owed = true) ∧
      (row'.ecn.cwr_owed = true → ectEver last'.proto = true →
        cwrPending last'.agreed last'.proto = true) ∧
      ((row'.send.una.val < row'.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val) →
        reducedThisWindow last'.agreed tr' = true) ∧
      (row'.state ≠ .TimeWait →
        ∀ i x m, tr'[i]? = some (.received x m) → x.d.action = .process →
          x.seg.header.flags.ece = true → ecnMayMark (proj (tr'.take i)) = true →
          reducedThisWindow last'.agreed (tr'.take i) = false →
          ∀ c, congestionNow (tr'.take i) = some c → c.cwnd ≤ c.smss →
          (∀ j, i < j → j < tr'.length → ∀ e', tr'[j]? = some e' →
            e'.ecnHoldExpiry? = none) →
          row'.ecn.timer_hold = true ∧
          min ((x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto last'.agreed tr' i)
            (seq.FAR.val : Rat) ≤ (row'.timers.retransmit.val : Rat)) ∧
      ((row'.send.una.val < row'.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val) →
        ∃ off, lastReductionOffset last'.agreed tr' = some off ∧
          (row'.send.una.val < row'.ecn.reduced_until.val →
            sentNew last'.agreed tr' ≤ off ∨
            ackedStreamOffset last'.agreed last'.proto +
              (row'.ecn.reduced_until.val - row'.send.una.val) ≤ off) ∧
          ((TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val →
            sentNew last'.agreed tr' ≤ off)) ∧
      row'.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row'.send ∧
      MarkerCovers (row'.agreed.ecn = .On ∨ row'.state = .SynSent) last'.agreed tr'
        (TcpLayerTier1.eceDataEnd row'.send).val row'.send.iss.val row'.ecn.reduced_until.val) ∧
    (HasFourTuple row'.state →
      (row'.karn.active = true →
        row'.send.una.val < row'.karn.seq.val ∧ row'.karn.seq.val ≤ row'.send.max.val ∧
        ∃ i s n, i < tr'.length ∧ tr'[i]? = some (.sent s n) ∧
          s.t = row'.karn.sent_at.val ∧
          streamSend last'.agreed (proj (tr'.take i)) s.seg = true ∧
          sentOnce last'.agreed tr' i s ∧
          occupies s.seg (UInt32.ofNat (row'.karn.seq.val - 1)) = true) ∧
      (row'.agreed.stamps = .Off → row'.karn.active = false →
        ∀ i s n, i < tr'.length → tr'[i]? = some (.sent s n) →
          streamSend last'.agreed (proj (tr'.take i)) s.seg = true →
          sentOnce last'.agreed tr' i s →
          ∀ y : Nat, row'.send.una.val ≤ y → y < row'.send.max.val →
            occupies s.seg (UInt32.ofNat y) = true →
            (∃ k t r, i < k ∧ k < tr'.length ∧ tr'[k]? = some (.rtt t r)) ∨
            (∃ k e0, i < k ∧ k < tr'.length ∧ tr'[k]? = some e0 ∧
              match e0 with
              | .lossDetected _ _ | .timerExpired _ => True
              | .sent z _ => ∃ y', retransmits last'.agreed (proj (tr'.take k)) z.seg y' = true
              | _ => False)) ∧
      (row'.karn.active = true → row'.agreed.stamps = .Off)) := by
  intro last' tr'
  set tr := entries last.log
  have hlog' : last'.log = last.log ++ [.entry e] := by unfold Conn.log; simp [last', List.append_assoc]
  have htr' : tr' = tr ++ [e] := by dsimp only [tr', tr]; rw [hlog', entries_snoc_entry]
  have hproto' : last'.proto = last.proto := by
    unfold Conn.proto; rw [hlog', entries_snoc_entry]; exact proj_snoc_dataUser _ he
  have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed last.log last.start.isReopened he
  have hex := dataUser_preserves_extra tcpEndpointConfig last.agreed tr he
  have hrto_rec : rtoRecoveryPoint last.agreed (tr ++ [e]) = rtoRecoveryPoint last.agreed tr := by
    unfold rtoRecoveryPoint; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hsentOnce_iff : ∀ i s, i < tr.length → (sentOnce last.agreed (tr ++ [e]) i s ↔ sentOnce last.agreed tr i s) := by
    intro i s hlti
    constructor
    · intro h j hltj hne z m hj hss y hocc hout
      exact h j (by simp; omega) hne z m (by rw [List.getElem?_append_left hltj]; exact hj)
        (by rw [List.take_append_of_le_length (Nat.le_of_lt hltj)]; exact hss) y hocc
        (fun l hl1 hl2 => by rw [List.take_append_of_le_length (by omega)]; exact hout l hl1 hl2)
    · intro h j hltj hne z m hj hss y hocc hout
      have hltj' : j < tr.length := by
        by_contra hge
        have heq : j = tr.length := by simp at hltj; omega
        subst heq; simp at hj; exact dataUser_ne_sent he z m hj
      rw [List.getElem?_append_left hltj'] at hj
      rw [List.take_append_of_le_length (Nat.le_of_lt hltj')] at hss
      exact h j hltj' hne z m hj hss y hocc
        (fun l hl1 hl2 => by
          have := hout l hl1 hl2
          rwa [List.take_append_of_le_length (by omega)] at this)
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := hm.settings_sync
    simp only [htr', hnag, hsettings, hut, hka, htos, hhop, hop]
    have htr_l : tr ++ [e] = entries (last.log ++ [.entry e]) := (entries_snoc_entry last.log e).symm
    refine ⟨by rw [htr_l, hmeta.2.1]; exact s1,
      by rw [hex.1]; exact s2,
      by rw [hex.2.1]; exact s3,
      by rw [hex.2.2.1]; exact s4,
      by rw [hex.2.2.2.1]; exact s5,
      by rw [hex.2.2.2.1]; exact s6,
      by rw [htr_l, hmeta.2.2.1]; exact s7,
      by rw [htr_l, hmeta.2.2.2.1]; exact s8,
      by rw [htr_l, hmeta.2.2.2.2.1]; exact s9,
      by rw [htr_l, hmeta.2.2.2.2.2.1]; exact s10⟩
  · intro hft hest
    have hft0 : HasFourTuple row.state := hst ▸ hft
    have hest0 : established last.agreed last.proto = true := hproto' ▸ hest
    have before := hm.cong_sync hft0 hest0
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at before
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := before
    have hrepair : rowRepairHistory row' last' := by
      refine rowRepairHistory_append [e] c14 htr' rfl (le_of_eq (by rw [hcong]))
        (le_of_eq (by rw [hcong])) (Or.inl (by rw [hcong])) (by rw [huna]) (by rw [hmax])
        (by rw [hst]; exact id) ?_ ?_
      · intro j x m hj
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          rcases he with ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
        | succ j => simp at hj
      · intro j t cv pc hj
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          rcases he with ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
        | succ j => simp at hj
    rw [htr', hproto', show last'.agreed = last.agreed from rfl, hcong, hag, hends, huna, hmax,
        hloss_fl, hep_bud, hep_sent, hep_last, hep_at, hprev_st, hprev_end, hhas_rxw, hlast_rxw]
    refine ⟨by rw [hex.2.2.2.2.1]; exact c1, c2, c3,
      by rw [hex.2.2.2.2.2.1]; exact c4,
      by rw [hex.2.2.2.2.2.1]; exact c5,
      by rw [hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.1]; exact c6,
      by rw [hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.1]; exact c7,
      fun ep hep => ?_,
      by rw [hrto_rec]; exact c9,
      c10, c11,
      by rw [hex.2.2.2.2.2.2.2.1]; exact c12,
      fun i s n hlti hi hss y hy1 hy2 hocc hstay => ?_, hrepair⟩
    · rw [hex.2.2.2.2.2.2.2.1] at hep
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
      exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [e])
        (fun e' he' s n => by rw [List.mem_singleton.mp he']; exact dataUser_ne_sent he s n)
        e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
    · have hlti' : i < tr.length := by
        by_contra hge
        have heq : i = tr.length := by simp at hlti; omega
        subst heq; simp at hi; exact dataUser_ne_sent he s n hi
      rw [List.getElem?_append_left hlti'] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlti')] at hss
      have hca_eq :
          (((List.range (tr ++ [e]).length).filter (fun k => i < k ∧ k ≤ (tr ++ [e]).length - 1)).map
            fun k => match (tr ++ [e])[k]?, congestionNow ((tr ++ [e]).take k) with
              | some (.congestion _ c), some pc =>
                if cubicOn ((tr ++ [e]).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                   caGrowth last.agreed ((tr ++ [e]).take k) = true
                then c.cwnd - pc.cwnd else 0
              | _, _ => 0).sum =
          (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map
            fun k => match tr[k]?, congestionNow (tr.take k) with
              | some (.congestion _ c), some pc =>
                if cubicOn (tr.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                   caGrowth last.agreed (tr.take k) = true
                then c.cwnd - pc.cwnd else 0
              | _, _ => 0).sum := by
        rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.range_succ,
          List.filter_append, List.map_append, List.sum_append]
        have hlast0 : (match (tr ++ [e])[tr.length]?, congestionNow ((tr ++ [e]).take tr.length) with
            | some (.congestion _ c), some pc =>
              if cubicOn ((tr ++ [e]).take tr.length) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                 caGrowth last.agreed ((tr ++ [e]).take tr.length) = true
              then c.cwnd - pc.cwnd else 0
            | _, _ => 0) = 0 := by
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
          rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlast0, Nat.add_zero]
        have hflt : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt]; congr 1
        apply List.map_congr_left; intro k hk
        rw [List.mem_filter, List.mem_range] at hk
        rw [List.getElem?_append_left hk.1, List.take_append_of_le_length (Nat.le_of_lt hk.1)]
      have hmax_eq : maxSmssInRange (tr ++ [e]) i ((tr ++ [e]).length - 1) = maxSmssInRange tr i (tr.length - 1) := by
        unfold maxSmssInRange
        rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.range_succ,
          List.filter_append, List.filterMap_append]
        simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        have hflt : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          (simp only [List.append_nil]; congr 1; rw [hflt]; apply List.filterMap_congr; intro k hk;
           rw [List.mem_filter, List.mem_range] at hk; rw [List.getElem?_append_left hk.1])
      dsimp only
      rw [hca_eq, hmax_eq]
      exact c13 i s n hlti' hi hss y hy1 hy2 hocc (stay_of_prefix ⟨[e], rfl⟩ hstay)
  · intro hft
    have hft0 : HasFourTuple row.state := hst ▸ hft
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hm.ecn_sync hft0
    rw [hproto', htr', show last'.agreed = last.agreed from rfl, hst, hag, hecn,
      TcpLayerTier1.eceDataEnd_congr hfin hmax, huna,
      TcpLayerTier1.ecnReductionCeiling_congr hiss hmax, htim]
    refine ⟨e1, e2, e3, e4, e5, e6, fun hlt => by rw [hex.2.2.2.2.2.2.2.2]; exact e7 hlt, ?_,
      TcpLayerTopInv.reductionWindow_keep e10 (lastReductionOffset_snoc_dataUser _ tr he)
        (sentNew_snoc_dataUser _ tr he) rfl rfl rfl rfl rfl id (by rw [hiss])⟩
    intro hntw i x m hi hpr hece hmay hred c hc hcw hnote
    have hlti : i < tr.length := by
      by_contra hge
      have hlen : i < (tr ++ [e]).length := by
        by_contra hge'
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge')] at hi; cases hi
      have heq : i = tr.length := by simp at hlen; omega
      subst heq
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hi
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hi
    rw [List.getElem?_append_left hlti] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hmay hred hc
    have hnr : e.isReaction = false := by
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    rw [rtoAtReaction_snoc_nonReact _ _ _ _ i hlti hnr]
    exact e9 hntw i x m hi hpr hece hmay hred c hc hcw
      (fun j hij hjlt e' hj => hnote j hij (by simp [tr]; omega) e' (by rw [List.getElem?_append_left hjlt]; exact hj))
  · intro hft
    have hft0 : HasFourTuple row.state := hst ▸ hft
    obtain ⟨k1, k2, k3⟩ := hm.karn_sync hft0
    rw [htr', show last'.agreed = last.agreed from rfl, hkarn, huna, hmax, hag]
    have htr_def : entries last.log = tr := rfl
    refine ⟨fun hact => ?_, fun hoff hnf i s n hlti hi hss hso y hy1 hy2 hocc => ?_,
      fun hact => k3 hact⟩
    · obtain ⟨h1, h2, i, s, n, hlti, hi, ht, hss, hso, hocc⟩ := k1 hact
      rw [htr_def] at hlti hi hss hso
      exact ⟨h1, h2, i, s, n, by simp; omega, by rw [List.getElem?_append_left hlti]; exact hi, ht,
        by rw [List.take_append_of_le_length (Nat.le_of_lt hlti)]; exact hss,
        (hsentOnce_iff i s hlti).mpr hso, hocc⟩
    · have hlti' : i < tr.length := by
        by_contra hge
        have heq : i = tr.length := by simp at hlti; omega
        subst heq; simp at hi; exact dataUser_ne_sent he s n hi
      rw [List.getElem?_append_left hlti'] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlti')] at hss
      rcases k2 hoff hnf i s n hlti' hi hss ((hsentOnce_iff i s hlti').mp hso) y hy1 hy2 hocc with
        ⟨k, t, r, hik, hltk, hk⟩ | ⟨k, ev0, hik, hltk, hk, hme⟩
      · rw [htr_def] at hltk hk
        exact Or.inl ⟨k, t, r, hik, by simp; omega, by rw [List.getElem?_append_left hltk]; exact hk⟩
      · rw [htr_def] at hltk hk
        refine Or.inr ⟨k, ev0, hik, by simp; omega, by rw [List.getElem?_append_left hltk]; exact hk, ?_⟩
        cases ev0 with
        | sent z m => simpa only [List.take_append_of_le_length (Nat.le_of_lt hltk)] using hme
        | _ => exact hme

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

theorem slotSome_of_row_some {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    (hcnt_ex : ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row)) :
    SlotSome mem s i row := by
  obtain ⟨n, hcnt⟩ := hcnt_ex
  refine ⟨n, hcnt, ?_, hrow⟩
  by_contra hnot
  have hnone := laws.rows.2.2.1 s.rows n i hcnt (by omega)
  rw [hrow] at hnone
  cases TcpLayerArrive.ok_inj hnone

theorem slotSome_update_iff {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {i0 : Usize} {row0' : conn.Conn Bf Rn}
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ i, i ≠ i0 →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i0 = ok (some row0'))
    (i : Usize) (row : conn.Conn Bf Rn) :
    SlotSome mem s' i row ↔
      (i = i0 ∧ row = row0' ∧ ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n ∧ i0.val < n.val) ∨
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

/-- `tcpTopRel_snoc_hostRefused` from a named witness: the refusal keeps the
record logs, so the witness reads the grown log. -/
theorem tcpTopRel_snoc_hostRefused_with {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (now now1 : U64) (q : HostQ)
    (err : fictionet_interface_streams.tcp.TcpError) (why : CallError)
    (out' : Slice U8) (nm : Nat)
    (hnow1 : now1.val = max now.val s.clock.val)
    (herr : tcpErrorMatches err why)
    (hask_call : ∃ c, tcpReading.above (ups h) (.call q) = .call nm c)
    (hclk : s'.clock = now1)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed)
    (hdm : s'.deferred_mask = s.deferred_mask) (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrows_eq : (∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∨
      (∃ i0 row0, SlotSome mem s i0 row0 ∧ row0.state = .Closed ∧
        (∀ i, i ≠ i0 → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i0 =
          ok (some { row0 with now := if now1 > row0.now then now1 else row0.now }))) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .hostRefused t (tcpReading.above (ups h) (.call q)) why
    TcpTopRel mem laws config key s' (l ++ [ev])
      (h ++ [.above (.call q), .up (.answer (.Refused err, out'))]) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs ∧
    RowsInv mem laws config key s' cs (l ++ [ev]) ∧ NotBeforeInv mem laws s' cs (l ++ [ev]) ∧
    DueInv mem laws s' cs (l ++ [ev]) := by
  intro r t ev
  have ht_eq : now1.val = t := by
    rw [hnow1, hrel.clock_inv.clock_eq]; rfl
  obtain ⟨hkept', hat'⟩ := kept_snoc_hostRefused hrel.kept now q err why out' nm herr hask_call
  have hontime' := onTime_snoc_hostRefused (receiveBytes := config.receive_bytes) (key := key) (l := l)
    now (tcpReading.above (ups h) (.call q)) why
  have hto_eq : toHostLog (l ++ [ev]) = toHostLog l := by
    rw [toHostLog_append]; simp [ev, toHostLog]
  have hlat' : r.latest (l ++ [ev]) = t :=
    latest_snoc_at (latest_le_clock l now) rfl
  have hslot_rel : ∀ i row', SlotSome mem s' i row' →
      SlotSome mem s i row' ∨
      (∃ row0, SlotSome mem s i row0 ∧ row0.state = .Closed ∧
        row' = { row0 with now := if now1 > row0.now then now1 else row0.now }) := by
    intro i row' hs'
    rcases hrows_eq with hall | ⟨i0, row0, hslot0, hcl0, hother, hat0⟩
    · left; obtain ⟨n, hc, hlt, hr⟩ := hs'; rw [hcnt] at hc; rw [hall i] at hr; exact ⟨n, hc, hlt, hr⟩
    · rw [slotSome_update_iff hcnt hother hat0] at hs'
      rcases hs' with ⟨rfl, rfl, _⟩ | ⟨_, hs⟩
      · right; exact ⟨row0, hslot0, hcl0, rfl⟩
      · left; exact hs
  have hslot_fwd : ∀ i row, SlotSome mem s i row →
      SlotSome mem s' i row ∨
      (row.state = .Closed ∧
        SlotSome mem s' i { row with now := if now1 > row.now then now1 else row.now }) := by
    intro i row hs
    rcases hrows_eq with hall | ⟨i0, row0, hslot0, hcl0, hother, hat0⟩
    · left; obtain ⟨n, hc, hlt, hr⟩ := hs; exact ⟨n, by rw [hcnt]; exact hc, hlt, by rw [hall i]; exact hr⟩
    · by_cases heq : i = i0
      · subst heq
        obtain ⟨n, hc, hlt, hr⟩ := hs
        obtain ⟨_, _, _, hr0⟩ := hslot0
        rw [hr0] at hr; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr)
        right; exact ⟨hcl0, n, by rw [hcnt]; exact hc, hlt, hat0⟩
      · left; obtain ⟨n, hc, hlt, hr⟩ := hs
        exact ⟨n, by rw [hcnt]; exact hc, hlt, by rw [hother i heq]; exact hr⟩
  have clockLe : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hnow1]
    exact Nat.le_max_right _ _
  have hclock'_clean : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) := by
    refine ⟨hkey.trans hrel.clock_inv.key_eq, hkept'.allowed.2.2.2.1,
      by rw [hclk, ht_eq, hlat'],
      fun e he ta hta => ?_,
      by rw [howed]; exact hrel.clock_inv.owed_cap_pos,
      by rw [howed]; exact hrel.clock_inv.owed_cap_ok,
      by rw [howed, hlen]; exact hrel.clock_inv.owed_len_le,
      by rw [howed, hstart]; exact hrel.clock_inv.owed_start_lt,
      fun n hc hpos => by rw [hturn]; exact hrel.clock_inv.turn_bound n (hcnt ▸ hc) hpos,
      fun hne => by
        rw [hclk, hda, hnow1]
        have := hrel.clock_inv.deferred_clock (hdm ▸ hne); omega,
      fun i row' hs' => ?_, fun i row' hs' => ?_, fun i row' hs' => ?_⟩
    · rw [hto_eq] at he
      have := hrel.clock_inv.host_time_le e he ta hta
      rw [hclk, hnow1]; omega
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · have := hrel.clock_inv.row_now_le i row' hs; rw [hclk, hnow1]; omega
      · have := hrel.clock_inv.row_now_le i row0 hs0
        rw [hclk]; dsimp only
        by_cases hgt : now1 > row0.now
        · simp [hgt]
        · have : ¬ row0.now.val < now1.val := hgt; simp [hgt]; omega
    · rcases hslot_rel i row' hs' with hs | ⟨row0, _, closed, rfl⟩
      · exact (hrel.clock_inv.row_ecn_hold_clock i row' hs).clock_mono clockLe
      · exact EcnHoldClock.of_closed closed
    · rcases hslot_rel i row' hs' with hs | ⟨row0, _, closed, rfl⟩
      · exact (hrel.clock_inv.row_fresh_isn i row' hs).clock_mono clockLe
      · exact FreshIsnClock.of_closed closed
  have hqueue' : HostQueueInv mem laws s' (l ++ [ev]) := by
    obtain ⟨ost, host, hlen_o, hrep_o, hnod_o, hab_l, hab_r⟩ := hrel.host_queue.owed_match
    obtain ⟨prs, hprs, hnod_p, hpend_p, hmem_p⟩ := hrel.host_queue.pending_reports_match
    refine ⟨⟨ost, owedState_snoc_hostRefused t _ why host, by rw [hlen]; exact hlen_o,
        by rw [howed, hlen, hstart]; exact hrep_o, hnod_o, ?_, ?_⟩,
      ?_, ?_, ?_, by rw [hdm, hlen]; exact hrel.host_queue.deferred_owed_imp,
      by rw [hdm]; exact hrel.host_queue.deferred_mask_bits,
      fun h0 => by rw [hda]; exact hrel.host_queue.deferred_at_far (hdm ▸ h0),
      ?_, ?_, ⟨prs, pendingReports_snoc_hostRefused t _ why hprs, hnod_p, ?_, ?_⟩⟩
    · intro nm' entry hmem
      obtain ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, hnm, hrst, hmat⟩ := hab_l nm' entry hmem
      rcases hslot_fwd i row hs with hs' | ⟨_, hs'⟩
      · exact ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs', hnm, hrst, hmat⟩
      · exact ⟨i, _, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs', hnm, hrst, hmat⟩
    · intro i row' ends seqNo tos hop ts_p ts_v ts_e hs' hrst
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hab_r i row' ends seqNo tos hop ts_p ts_v ts_e hs hrst
      · exact hab_r i row0 ends seqNo tos hop ts_p ts_v ts_e hs0 hrst
    · rintro ⟨i, row', hs', hne, hdef⟩
      rw [hdm]
      rcases hslot_rel i row' hs' with hs | ⟨row0, _, hcl0, rfl⟩
      · exact hrel.host_queue.deferred_rows_sync ⟨i, row', hs, hne, hdef⟩
      · exact absurd hcl0 hne
    · intro i row' hs' hne hdef
      rw [hda]
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact List.mem_append_left _ (hrel.host_queue.deferred_row_logged i row' hs hne hdef)
      · exact absurd hcl0 hne
    · intro i row' hs' hne hdef
      rw [hda]
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrel.host_queue.deferred_tw_live i row' hs hne hdef
      · exact absurd hcl0 hne
    · intro hrf i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrel.host_queue.reports_owed_sound (hrep ▸ hrf) i row' hs
      · exact hrel.host_queue.reports_owed_sound (hrep ▸ hrf) i row0 hs0
    · intro hadvf i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrel.host_queue.advice_owed_sound (hadv ▸ hadvf) i row' hs
      · exact hrel.host_queue.advice_owed_sound (hadv ▸ hadvf) i row0 hs0
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hpend_p i row' hs
      · exact hpend_p i row0 hs0
    · intro nm' rep
      rw [hmem_p nm' rep]
      constructor
      · rintro ⟨i, row, hs, hnm, hmem⟩
        rcases hslot_fwd i row hs with hs' | ⟨_, hs'⟩
        · exact ⟨i, row, hs', hnm, hmem⟩
        · exact ⟨i, _, hs', hnm, hmem⟩
      · rintro ⟨i, row', hs', hnm, hmem⟩
        rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
        · exact ⟨i, row', hs, hnm, hmem⟩
        · exact ⟨i, row0, hs0, hnm, hmem⟩
  have hmatch_iff : ∀ i row' inc, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId i row') row' inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row') row' inc := by
    intro i row' inc
    constructor
    · intro hm
      exact { hm with
        in_names := by have h1 := hm.in_names; rw [hto_eq] at h1; exact h1
        listen_sync := fun hst => by
          have h1 := hm.listen_sync hst; rw [hto_eq] at h1; exact h1
        syn_recv_listen_carried := fun hst hop htw => by
          simpa only [hto_eq] using hm.syn_recv_listen_carried hst hop htw }
    · intro hm
      exact { hm with
        in_names := by rw [hto_eq]; exact hm.in_names
        listen_sync := fun hst => by
          have h1 := hm.listen_sync hst; rw [hto_eq]; exact h1
        syn_recv_listen_carried := fun hst hop htw => by
          simpa only [hto_eq] using hm.syn_recv_listen_carried hst hop htw }
  have hact_iff : ∀ i row' inc, ActiveRowInc mem laws s' cs (l ++ [ev]) i row' inc ↔
      ActiveRowInc mem laws s cs l i row' inc := by
    intro i row' inc
    constructor
    · rintro ⟨hs', hne, hgl, hm⟩
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact ⟨hs, hne, hgl, (hmatch_iff i row' inc).mp hm⟩
      · exact absurd hcl0 hne
    · rintro ⟨hs, hne, hgl, hm⟩
      rcases hslot_fwd i row' hs with hs' | ⟨hcl0, _⟩
      · exact ⟨hs', hne, hgl, (hmatch_iff i row' inc).mpr hm⟩
      · exact absurd hcl0 hne
  have howns_iff : ∀ nm' inc, ActiveRowOwns mem laws s' (l ++ [ev]) nm' inc ↔
      ActiveRowOwns mem laws s l nm' inc := by
    intro nm' inc
    constructor
    · rintro ⟨i, row', hs', hne, hnm, hm⟩
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact ⟨i, row', hs, hne, hnm,
          { hm with
            in_names := by have h1 := hm.in_names; rw [hto_eq] at h1; exact h1
            listen_sync := fun hst => by have h1 := hm.listen_sync hst; rw [hto_eq] at h1; exact h1
            syn_recv_listen_carried := fun hst hop htw => by
              simpa only [hto_eq] using hm.syn_recv_listen_carried hst hop htw }⟩
      · exact absurd hcl0 hne
    · rintro ⟨i, row, hs, hne, hnm, hm⟩
      rcases hslot_fwd i row hs with hs' | ⟨hcl0, _⟩
      · exact ⟨i, row, hs', hne, hnm,
          { hm with
            in_names := by rw [hto_eq]; exact hm.in_names
            listen_sync := fun hst => by have h1 := hm.listen_sync hst; rw [hto_eq]; exact h1
            syn_recv_listen_carried := fun hst hop htw => by
              simpa only [hto_eq] using hm.syn_recv_listen_carried hst hop htw }⟩
      · exact absurd hcl0 hne
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by
    rw [hto_eq]; exact hreads
  have hrows' : RowsInv mem laws config key s' cs (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨n, hc, hle⟩ := hrows.count_ok; exact ⟨n, by rw [hcnt]; exact hc, hle⟩
    · intro i row' g hs' hnm
      rw [hto_eq] at hnm
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.gen_mono i row' g hs hnm
      · exact hrows.gen_mono i row0 g hs0 hnm
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.cold_mask_sound i row' hs
      · exact hrows.cold_mask_sound i row0 hs0
    · intro i row' hs' hne
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.live_no_reset i row' hs hne
      · exact absurd hcl0 hne
    · intro i row' hs' hne
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.live_no_close_report i row' hs hne
      · exact absurd hcl0 hne
    · intro i row' hs' established
      rcases hslot_rel i row' hs' with hs | ⟨row0, _, hcl0, rfl⟩
      · exact hrows.est_fin_none i row' hs established
      · change row0.state = .Established at established
        rw [hcl0] at established
        cases established
    · intro i row' hs' established
      rcases hslot_rel i row' hs' with hs | ⟨row0, _, hcl0, rfl⟩
      · exact hrows.est_recv_fin i row' hs established
      · change row0.state = .Established at established
        rw [hcl0] at established
        cases established
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.rx_shift_eq i row' hs
      · exact hrows.rx_shift_eq i row0 hs0
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.retrans_limits_wf i row' hs
      · exact hrows.retrans_limits_wf i row0 hs0
    · intro i row' hs' hft
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.syn_una_iss_sync i row' hs hft
      · rw [hcl0] at hft; cases hft
    · intro i row' hs' hft
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.ts_offset_sync i row' hs hft
      · rw [hcl0] at hft; cases hft
    · intro i row' hs' hft
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.receive_shift_sync i row' hs hft
      · rw [hcl0] at hft; cases hft
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.pre_sync_clean i row' hs
      · exact hrows.pre_sync_clean i row0 hs0
    · intro i row' hs' hft
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.send_max_le_buf i row' hs hft
      · rw [hcl0] at hft; cases hft
    · rw [hto_eq]; exact hrows.reopen_no_syn_data
    · rw [hto_eq]; exact hrows.listen_start_clean
    · rw [hto_eq]; exact hrows.all_syns_ws
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, hcl0, rfl⟩
      · simpa only [hmatch_iff] using hrows.slot_wf i row' hs
      · have hwf := hrows.slot_wf i row0 hs0
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (fun hst => by change row0.state = .Listen at hst; rw [hcl0] at hst; cases hst),
          (fun hft => by change HasFourTuple row0.state at hft; rw [hcl0] at hft; cases hft)⟩
    · intro nm' hnm inc hinc hno
      have hnm_l : nm' ∈ names (toHostLog l) := by rwa [hto_eq] at hnm
      have hno_l : ¬ ActiveRowOwns mem laws s l nm' inc := fun ho => hno ((howns_iff nm' inc).mpr ho)
      obtain ⟨hend, hunt, _⟩ := hrows.closed_inc_ended nm' hnm_l inc hinc hno_l
      exact ⟨hend, hunt, closed_inc_ended_timed_of_rowsInv hclock'_clean hreads'
        (by rw [hto_eq]; exact hrows.reopen_no_syn_data)
        (by rw [hto_eq]; exact hrows.listen_start_clean) hnm hinc hend⟩
    · intro i j r1 r2 hne hs1 hs2 hf1 hf2
      rcases hslot_rel i r1 hs1 with h1 | ⟨_, _, hcl, rfl⟩
      · rcases hslot_rel j r2 hs2 with h2 | ⟨_, _, hcl, rfl⟩
        · exact hrows.unique_tcb i j r1 r2 hne h1 h2 hf1 hf2
        · rw [hcl] at hf2; cases hf2
      · rw [hcl] at hf1; cases hf1
    · intro i j r1 r2 hne hs1 hs2 hl1 hl2
      rcases hslot_rel i r1 hs1 with h1 | ⟨_, _, hcl, rfl⟩
      · rcases hslot_rel j r2 hs2 with h2 | ⟨_, _, hcl, rfl⟩
        · exact hrows.unique_listen i j r1 r2 hne h1 h2 hl1 hl2
        · rw [hcl] at hl2; cases hl2
      · rw [hcl] at hl1; cases hl1
    · intro i row' inc hact hftw
      exact hrows.reopen_saved_sync i row' inc ((hact_iff i row' inc).mp hact) hftw
  have hnb' : NotBeforeInv mem laws s' cs (l ++ [ev]) := by
    refine ⟨fun i row' inc hact => hnb.rto_floor i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact => hnb.persist_floor i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact =>
        (hnb.persist_at_una i row' inc ((hact_iff i row' inc).mp hact)).clock_mono
          (by rw [hclk, hnow1]; exact Nat.le_max_right _ _),
      fun i row' inc hact => hnb.time_wait_exact i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' hs' hne => ?_,
      fun i row' hs' hcl => ?_,
      fun i row' hs' hidle => ?_,
      fun i row' hs' => ?_,
      fun i row' hs' => ?_,
      fun i row' hs' => ?_⟩
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.time_wait_only i row' hs hne
      · exact hnb.time_wait_only i row0 hs0 hne
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.user_timeout_valid i row' hs hcl
      · exact hnb.user_timeout_valid i row0 hs0 hcl
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.idle_positive_and_eligible i row' hs hidle
      · obtain ⟨hel, t_arm, hta, hlt⟩ := hnb.idle_positive_and_eligible i row0 hs0 hidle
        refine ⟨hel, t_arm, ?_, hlt⟩
        dsimp only; by_cases hgt : now1 > row0.now
        · have : row0.now.val < now1.val := hgt; simp [hgt]; omega
        · simp [hgt]; exact hta
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.idle_deadlines_exact i row' hs
      · obtain ⟨d1, d2, d3, d4, d5⟩ := hnb.idle_deadlines_exact i row0 hs0
        refine ⟨d1, d2, d3, d4, KaOwedDue.frame d5 rfl rfl rfl rfl rfl rfl rfl ?_⟩
        dsimp only
        by_cases hgt : now1 > row0.now <;> simp only [hgt, ↓reduceIte] <;>
          first | exact Nat.le_of_lt hgt | exact le_refl _
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.rtt_min_floor i row' hs
      · exact hnb.rtt_min_floor i row0 hs0
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.timers_wake_eq i row' hs
      · exact hnb.timers_wake_eq i row0 hs0
  have hdue' : DueInv mem laws s' cs (l ++ [ev]) := by
    have hsub : ∀ x ∈ l, x ∈ l ++ [ev] := fun x hx => List.mem_append_left _ hx
    refine ⟨fun i row' inc hact => hdue.owed_conn_replies i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact hss hnx => (hdue.active_open_syn_due i row' inc ((hact_iff i row' inc).mp hact) hss hnx).imp id
        (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hclk, hnow1]; omega)⟩),
      fun i row' inc idx rx hact hidx hneeds hno => ?_,
      fun i row' inc t0 hact heo => ?_,
      fun i row' inc hact hlt => (hdue.unacked_retransmit_armed i row' inc ((hact_iff i row' inc).mp hact)
        hlt).imp_right (fun h => h.imp_left (fun c => c.clock_mono clockLe)),
      fun i row' inc b hact hpw hpos => ?_,
      fun i row' inc hact hfq => ?_,
      fun i row' inc hact => hdue.fin_queued_ready i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact hft hne hpos heq => ?_,
      fun i row' hs' hrst => ?_,
      fun i row' inc hact hnp => by
        rw [hrep]; exact hdue.pending_report_pullable i row' inc ((hact_iff i row' inc).mp hact) hnp⟩
    · obtain ⟨h1, h2, h3, hor⟩ := hdue.ack_deadline_armed i row' inc idx rx ((hact_iff i row' inc).mp hact) hidx hneeds hno
      refine ⟨h1, h2, h3, ?_⟩
      rcases hor with a | ⟨b1, b2, hdef⟩ | c
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨b1, b2, hdef.imp (ackDeferredBelow_mono hsub) (fun hle => by rw [hclk, hnow1]; omega)⟩)
      · exact Or.inr (Or.inr c)
    · obtain ⟨h1, hor⟩ := hdue.unacked_rto_armed i row' inc t0 ((hact_iff i row' inc).mp hact) heo
      refine ⟨h1, ?_⟩
      rcases hor with a | b | c
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (c.clock_mono clockLe))
    · obtain ⟨ha, hb⟩ := hdue.zwp_armed i row' inc b ((hact_iff i row' inc).mp hact) hpw hpos
      refine ⟨fun heq => ?_, fun hlt => ?_⟩
      · rcases ha heq with x | y | hrt_zwp | z
        · exact Or.inl x
        · exact Or.inr (Or.inl y)
        · exact Or.inr (Or.inr (Or.inl hrt_zwp))
        · exact Or.inr (Or.inr (Or.inr (z.clock_mono clockLe)))
      · rcases hb hlt with x | y | z
        · exact Or.inl x
        · exact Or.inr (Or.inl y)
        · exact Or.inr (Or.inr (z.clock_mono clockLe))
    · rcases hdue.fin_queued_progress i row' inc ((hact_iff i row' inc).mp hact) hfq with a | b | c | d
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr (by rw [hclk, hnow1]; omega)))
    · rcases hdue.unsent_progress i row' inc ((hact_iff i row' inc).mp hact) hft hne hpos heq with a | b | c
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (by rw [hclk, hnow1]; omega))
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hdue.pending_reset_tracked i row' hs hrst
      · exact hdue.pending_reset_tracked i row0 hs0 hrst
  exact ⟨⟨hkept', hclock'_clean, hqueue', ⟨cs, hreads', hrows', hnb', hdue'⟩,
    hto_eq.symm ▸ hrel.no_wire_close,
    hto_eq.symm ▸ hrel.open_first⟩, hat', hontime', hreads', hrows', hnb', hdue'⟩

theorem tcpTopRel_snoc_hostRefused {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h)
    (now now1 : U64) (q : HostQ)
    (err : fictionet_interface_streams.tcp.TcpError) (why : CallError)
    (out' : Slice U8) (nm : Nat)
    (hnow1 : now1.val = max now.val s.clock.val)
    (herr : tcpErrorMatches err why)
    (hask_call : ∃ c, tcpReading.above (ups h) (.call q) = .call nm c)
    (hclk : s'.clock = now1)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed)
    (hdm : s'.deferred_mask = s.deferred_mask) (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrows_eq : (∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∨
      (∃ i0 row0, SlotSome mem s i0 row0 ∧ row0.state = .Closed ∧
        (∀ i, i ≠ i0 → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i0 =
          ok (some { row0 with now := if now1 > row0.now then now1 else row0.now }))) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .hostRefused t (tcpReading.above (ups h) (.call q)) why
    TcpTopRel mem laws config key s' (l ++ [ev])
      (h ++ [.above (.call q), .up (.answer (.Refused err, out'))]) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  intro r t ev
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  obtain ⟨rel, at_, on, -⟩ := tcpTopRel_snoc_hostRefused_with hrel hreads hrows hnb hdue now now1 q err why
    out' nm hnow1 herr hask_call hclk howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hrows_eq
  exact ⟨rel, at_, on⟩

/-- Shared host-step preservation for live `call_send` and `call_receive`
(both `Ok` and `Refused` branches), returning `Allowed`, all 4 `TcpTopInv`
components (`ClockInv`, `HostQueueInv`, `HostReads`, `RowsInv`, `NotBeforeInv`,
`DueInv`), and `OnTime`. -/
theorem live_dataUser_step_invs {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)}
    (hclock : ClockInv mem laws config.receive_bytes key s l)
    (hqueue : HostQueueInv mem laws s l)
    (unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (now now1 : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (row row' : conn.Conn Bf Rn) (init : List (Inc Msg)) (last : Inc Msg)
    (e : Entry Msg)
    (he : IsDataUserEntry e)
    (hnow1 : now1.val = max now.val s.clock.val)
    (ht_e : e.time = (tcpHostForm config.receive_bytes key).clock l now)
    (hslot : SlotSome mem s nm.row row)
    (hgen : row.generation = nm.generation)
    (hne_cl : row.state ≠ .Closed)
    (hcs_nm : cs (tcpNameId nm) = init ++ [last])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (tcpNameId nm) row last)
    (hclk : s'.clock = now1)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed)
    (hdm : s'.deferred_mask = s.deferred_mask) (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ i, i ≠ nm.row →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some row'))
    (hr_hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hr_state : row'.state = row.state)
    (hr_gen : row'.generation = row.generation)
    (hr_ends : row'.ends = row.ends)
    (hr_bound : row'.bound = row.bound)
    (hr_agreed : row'.agreed = row.agreed)
    (hr_ts_offset : row'.send_cold.ts_offset = row.send_cold.ts_offset)
    (hr_timers : row'.timers = row.timers)
    (hr_tw_at_far : row'.tw_at_far = row.tw_at_far)
    (hr_settings : row'.settings = row.settings)
    (hr_reset : row'.reset = row.reset)
    (hr_reports : row'.reports = row.reports)
    (hr_retrans : row'.retrans = row.retrans)
    (hr_reopen : row'.reopen = row.reopen)
    (hr_ka_at : row'.keep_alive_at = row.keep_alive_at)
    (hr_ut_at : row'.user_timeout_at = row.user_timeout_at)
    (hr_ut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hr_ka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (hr_probes : row'.probes_unanswered = row.probes_unanswered)
    (hr_now : row'.now = if now1 > row.now then now1 else row.now)
    (hr_def : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hr_owes : row.owes = true → row'.owes = true)
    (hr_ack : row.ack_owed = true → row'.ack_owed = true)
    (hr_idle_eq : IdleEligibleOrUserTimeoutActive row → IdleEligibleOrUserTimeoutActive row')
    (hr_iss : row'.send.iss = row.send.iss)
    (hr_una : row'.send.una = row.send.una)
    (hr_next : row'.send.next = row.send.next)
    (hr_max : row'.send.max = row.send.max)
    (hr_isn : row'.incarnation.isn = row.incarnation.isn)
    (hr_chosen : row'.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at)
    (hr_fin : row'.send.fin = row.send.fin)
    (hr_rto : row'.rtt.rto = row.rtt.rto)
    (hr_idle_exact :
      row'.timers.idle.val = min row'.keep_alive_at.val row'.user_timeout_at.val ∧
      (row'.keep_alive_ms = seq.FAR → row'.keep_alive_owed = conn.KeepAlive.No) ∧
      (row'.idle = conn.Idle.Off →
        row'.keep_alive_at = seq.FAR ∧
        row'.user_timeout_at = seq.FAR ∧
        row'.keep_alive_owed = conn.KeepAlive.No) ∧
      (row'.idle = conn.Idle.On →
        row'.keep_alive_at.val = keepAliveDeadline row' ∧
        row'.user_timeout_at.val = userTimeoutDeadline row'))
    (hr_ka_owed : row'.keep_alive_owed = row.keep_alive_owed)
    (hr_ka_from : row'.keep_alive_from = row.keep_alive_from)
    (hr_lka : row'.last_keep_alive = row.last_keep_alive)
    (hr_rtt_min : 1000 ≤ row'.rtt_config.minimum.val ∧
      row'.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 })
    (hr_sbuf_le : row.send_buffer.len.val ≤ row'.send_buffer.len.val)
    (hr_zwp : 0 < row'.send_buffer.len.val → 0 < row.send_buffer.len.val ∨ row'.owes = true)
    (hr_cold : ColdMaskSound row')
    (hr_rxsh : tcpShiftFor ((bufLaw laws).view row'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val)
    (hr_rbuf_cap : ((bufLaw laws).view row'.recv_buffer.storage).length =
      ((bufLaw laws).view row.recv_buffer.storage).length)
    (hr_presync :
      (row'.state = .Closed →
        row'.recv.edge.val - row'.recv.next.val ≤ 1073741824) ∧
      (row'.state = .Listen →
        row'.send.fin = conn.Fin.None ∧ row'.recv.fin = false ∧
        row'.recv_buffer.len = 0#usize ∧
        row'.recv.edge.val - row'.recv.next.val ≤ 1073741824) ∧
      (row'.state = .SynSent →
        row'.recv.fin = false ∧ row'.recv_buffer.len = 0#usize ∧
        row'.send.max.val ≤ row'.send.iss.val + 1 ∧
        row'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        row'.early.len = 0#usize))
    (hr_estfin : row'.state = .Established → row'.recv.fin = false)
    (hr_maxbuf : HasFourTuple row'.state →
      row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
        (match row'.send.fin with | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        last.agreed (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened)
    (hr_match' :
      let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry e⟩)
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row'
        { last with own := last.own ++ [.entry e] })
    (hr_slot_wf' :
      RingWf (bufLaw laws) row'.recv_buffer ∧
      RingWf (bufLaw laws) row'.send_buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view row'.recv_buffer.storage).length ∧
      config.send_bytes.val ≤ ((bufLaw laws).view row'.send_buffer.storage).length ∧
      config.runs.val ≤ ((runsLaw laws).view row'.early.rows).length ∧
      config.runs.val ≤ ((runsLaw laws).view row'.sacked.rows).length ∧
      TcpLayerSackInv.SackBoardInv (runsLaw laws) row' ∧
      TcpLayerSackInv.RunsInv (runsLaw laws) row'.early row'.recv.next.val
        (min row'.recv.edge.val
          (row'.recv.next.val +
            (((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val))) ∧
      row'.ack_delay_ms.val ≤ 200 ∧
      row'.challenge.count.val ≤ row'.settings.challenge_limit.val ∧
      (row'.keep_alive_ms = seq.FAR ∨
        (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
      (row'.user_timeout_ms = seq.FAR ∨
        (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
      (row'.idle = conn.Idle.Off ↔
        (row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR)) ∧
      (row'.state = .Closed →
        row'.owes = (match row'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
        row'.timers.wake = seq.FAR ∧
        (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      (row'.state = .Listen →
        row'.timers.wake = seq.FAR ∧
        row'.generation.val > 0) ∧
      (HasFourTuple row'.state →
        seq.CYCLE.val ≤ row'.send.iss.val ∧
        row'.send.iss.val ≤ row'.send.una.val ∧
        row'.send.una.val ≤ row'.send.next.val ∧
        row'.send.next.val ≤ row'.send.max.val ∧
        row'.send.max.val < seq.LIMIT.val ∧
        (row'.send.max.val - row'.send.una.val + finRoom row'.send.fin ≤ 1073741826 ∧ sendEnd row' + 3 + isnRoom row' ≤ seq.LIMIT.val) ∧
        row'.send.window.val ≤ 1073741824 ∧
        row'.send.max_window.val ≤ 1073725440 ∧
        row'.agreed.send_shift.val ≤ 14 ∧
        row'.agreed.receive_shift.val ≤ 14 ∧
        seq.CYCLE.val ≤ row'.recv.irs.val ∧
        row'.recv.irs.val ≤ row'.recv.next.val ∧
        row'.recv.next.val ≤ row'.recv.edge.val ∧
        row'.recv.edge.val - row'.recv.next.val ≤ 1073741824 ∧
        row'.recv.edge.val - row'.recv.next.val ≤ 65535 * 2 ^ row'.agreed.receive_shift.val ∧
        row'.recv.edge.val < seq.LIMIT.val - 1 ∧
        (RttProofs.config row'.rtt_config).Valid ∧
        (RttProofs.tcp row'.rtt).Bounded ∧
        1000 ≤ row'.rtt.rto.val ∧ row'.rtt.rto.val ≤ 60000 ∧
        row'.keep_alive_from.val ≤ row'.now.val ∧
        row'.retrans.una_since.val ≤ row'.now.val ∧
        row'.outstanding_since.val ≤ row'.now.val ∧
        row'.last_heard.val ≤ row'.now.val ∧
        TxChecksumAndMtuOk row' ∧
        CongestionWf row'.congestion row'.cc.cubic ∧
        (∀ at' : U64, row'.send.fin = conn.Fin.Sent at' →
          (row'.send.una.val ≤ at'.val → at'.val = textStart row' + row'.send_buffer.len.val) ∧
          (at'.val < row'.send.una.val → row'.send_buffer.len.val = 0)) ∧
        row'.recv.edge.val - row'.recv.next.val ≤
          ((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val ∧
        (row'.retrans.probe_since = seq.FAR ∨ row'.retrans.probe_since.val ≤ row'.now.val) ∧
        row'.generation.val > 0)) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry e⟩)
    let cs' : Nat → List (Inc Msg) := fun n =>
      if n = tcpNameId nm then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n
    r.Allowed (l ++ [ev]) ∧
    ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) ∧
    HostQueueInv mem laws s' (l ++ [ev]) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs' ∧
    RowsInv mem laws config key s' cs' (l ++ [ev]) ∧
    NotBeforeInv mem laws s' cs' (l ++ [ev]) ∧
    DueInv mem laws s' cs' (l ++ [ev]) ∧
    OnTime r l [ev] t t := by
  intro r t ev cs'
  let hev : HostEv Msg := .conn (tcpNameId nm) ⟨none, none, .entry e⟩
  let last' : Inc Msg := { last with own := last.own ++ [.entry e] }
  have ht_eq : now1.val = t := by rw [hnow1, hclock.clock_eq]; rfl
  have hto_snoc : toHostLog (l ++ [ev]) = toHostLog l ++ [hev] := by
    rw [toHostLog_append]; rfl
  have hrec_id : slotRecordId nm.row row = tcpNameId nm := by
    unfold slotRecordId; rw [hgen]
  have hrec_id' : slotRecordId nm.row row' = tcpNameId nm := by
    unfold slotRecordId; rw [hr_gen, hgen]
  have hproto_last' : last'.proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry]; exact proj_snoc_dataUser _ he
  have hnames_eq : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [hto_snoc, names_append]
    simp only [hev, names, List.mem_append, List.mem_singleton]
    exact ⟨fun hor => hor.elim id (fun heq => heq ▸ hmatch0.in_names), Or.inl⟩
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [hto_snoc]
    have hlast_inc_ok : last'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
      obtain ⟨net, hnet, hsh, _⟩ :=
        (hreads.1 (tcpNameId nm) hmatch0.in_names).2.2.2.2.2.2.2.2 last (by rw [hcs_nm]; simp)
      refine ⟨net, hnet, fun ev0 hev0 => ?_, ?_⟩
      · simp only [last', List.mem_append, List.mem_singleton] at hev0
        rcases hev0 with h0 | rfl
        · exact hsh ev0 h0
        · rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
      · show EndpointTraceUntimed _ _ _ _ _ last.agreed
          (entries (last.carried ++ (last.own ++ [.entry e]))) last.start.isReopened
        rw [← List.append_assoc, entries_snoc_entry]
        exact hlast_ok net hnet
    refine hostReads_snoc_conn_dataUser he hreads hmatch0.in_names hcs_nm ?_ ?_ hlast_inc_ok
    · intro e0 he0 te hte
      have h1 := hclock.host_time_le e0 he0 te hte
      have h2 : e.time = now1.val := ht_e.trans ht_eq.symm
      rw [h2, hnow1]; omega
    · intro hend
      rw [hmatch0.not_ended] at hend
      cases hend
  have hnd' : NonDecreasing (l ++ [ev]) := by
    refine nonDecreasing_snoc (t := t) hclock.non_decreasing
      (fun e0 he0 te hte => time_le_clock_of_mem (receiveBytes := config.receive_bytes) (key := key) now he0 hte) ?_
    intro te hte
    simp only [ev, CallsEv.time, HostEv.time, Ev.time, Option.some.injEq] at hte
    exact hte.symm.trans ht_e
  have hlat' : r.latest (l ++ [ev]) = t :=
    latest_snoc_at (latest_le_clock l now) (by simp only [ev, CallsEv.time, HostEv.time, Ev.time, ht_e]; rfl)
  have hnod_hev : noDeferredReply hev = true := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  obtain ⟨ost, host, hlen_o, hrep_o, hnod_o, hab_l, hab_r⟩ := hqueue.owed_match
  obtain ⟨prs, hprs, hnod_p, hpend_p, hmem_p⟩ := hqueue.pending_reports_match
  have hallowed : r.Allowed (l ++ [ev]) :=
    ⟨⟨cs', hreads'⟩, ⟨ost, owedState_snoc_host host hnod_hev⟩,
     ⟨prs, pendingReports_snoc_host hprs⟩, hnd', unmatchedIcmpOk_append unmatched (by simp [ev]),
     TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
  have hslot_rel : ∀ i r0, SlotSome mem s' i r0 →
      (i = nm.row ∧ row' = r0) ∨ (i ≠ nm.row ∧ SlotSome mem s i r0) := by
    intro i r0 hs'
    rw [slotSome_update_iff hcnt hother hat] at hs'
    rcases hs' with ⟨rfl, rfl, _⟩ | ⟨hne, hs⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne, hs⟩
  have hslot_at' : SlotSome mem s' nm.row row' := by
    obtain ⟨n, hc, hlt, _⟩ := hslot
    exact ⟨n, by rw [hcnt]; exact hc, hlt, hat⟩
  have hslot_fwd : ∀ i r0, SlotSome mem s i r0 →
      (i = nm.row ∧ r0 = row ∧ SlotSome mem s' nm.row row') ∨
      (i ≠ nm.row ∧ SlotSome mem s' i r0) := by
    intro i r0 hs
    by_cases heq : i = nm.row
    · subst heq
      obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
      rw [hr0] at hr1; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, hslot_at'⟩
    · obtain ⟨n, hc, hlt, hr⟩ := hs
      exact Or.inr ⟨heq, n, by rw [hcnt]; exact hc, hlt, by rw [hother i heq]; exact hr⟩
  have hnow_le' : row'.now.val ≤ now1.val := by
    rw [hr_now]
    have h1 := hclock.row_now_le nm.row row hslot
    by_cases hgt : now1 > row.now
    · simp [hgt]
    · have : ¬ row.now.val < now1.val := hgt; simp [hgt]; omega
  have hnow_mono : row.now.val ≤ row'.now.val := by
    rw [hr_now]
    by_cases hgt : now1 > row.now
    · have : row.now.val < now1.val := hgt; simp [hgt]; omega
    · simp [hgt]
  have clockLe : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hnow1]
    exact Nat.le_max_right _ _
  have carryRto (old : RtoProgressClock row s.clock) : RtoProgressClock row' s'.clock :=
    old.of_frame (by rw [hr_rto]) (fun hold => hr_hold.trans hold) clockLe
  have hclock' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) := by
    refine ⟨hkey.trans hclock.key_eq, hnd', by rw [hclk, ht_eq, hlat'], ?_,
      by rw [howed]; exact hclock.owed_cap_pos,
      by rw [howed]; exact hclock.owed_cap_ok,
      by rw [howed, hlen]; exact hclock.owed_len_le,
      by rw [howed, hstart]; exact hclock.owed_start_lt,
      fun n hc hpos => by rw [hturn]; exact hclock.turn_bound n (hcnt ▸ hc) hpos,
      fun hne => by rw [hclk, hda, hnow1]; have := hclock.deferred_clock (hdm ▸ hne); omega,
      fun i r0 hs' => ?_, fun i r0 hs' => ?_, fun i r0 hs' => ?_⟩
    · intro e0 he0 ta hta
      rw [hto_snoc, List.mem_append, List.mem_singleton] at he0
      rcases he0 with he0 | rfl
      · have := hclock.host_time_le e0 he0 ta hta; rw [hclk, hnow1]; omega
      · simp only [hev, HostEv.time, Ev.time, Option.some.injEq] at hta
        have h2 : e.time = now1.val := ht_e.trans ht_eq.symm
        rw [← hta, h2, hclk]
    · rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hclk]; exact hnow_le'
      · have := hclock.row_now_le i r0 hs; rw [hclk, hnow1]; omega
    · rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact (hclock.row_ecn_hold_clock nm.row row hslot).of_frame hr_state
          (fun hold => hr_hold ▸ hold) (congrArg (·.retransmit) hr_timers) clockLe
      · exact (hclock.row_ecn_hold_clock i r0 hs).clock_mono clockLe
    · rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact (hclock.row_fresh_isn nm.row row hslot).of_parts
          (congrArg conn.ReopenState.from_tw hr_reopen) hr_isn hr_state hr_max hr_iss hr_ends hr_chosen clockLe
      · exact (hclock.row_fresh_isn i r0 hs).clock_mono clockLe
  have hqueue' : HostQueueInv mem laws s' (l ++ [ev]) := by
    refine ⟨⟨ost, owedState_snoc_host host hnod_hev, by rw [hlen]; exact hlen_o,
        by rw [howed, hlen, hstart]; exact hrep_o, hnod_o, ?_, ?_⟩,
      ?_, ?_, ?_, by rw [hdm, hlen]; exact hqueue.deferred_owed_imp,
      by rw [hdm]; exact hqueue.deferred_mask_bits,
      fun h0 => by rw [hda]; exact hqueue.deferred_at_far (hdm ▸ h0),
      ?_, ?_, ⟨prs, pendingReports_snoc_host hprs, hnod_p, ?_, ?_⟩⟩
    · intro nm' entry hmem
      obtain ⟨i, r0, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, hnm, hrst, hmat⟩ := hab_l nm' entry hmem
      rcases hslot_fwd i r0 hs with ⟨hieq, hreq, hs'⟩ | ⟨_, hs'⟩
      · subst hieq; subst hreq
        exact ⟨nm.row, row', ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs',
          by rw [hrec_id', ← hrec_id]; exact hnm,
          by rw [hr_reset]; exact hrst, hmat⟩
      · exact ⟨i, r0, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs', hnm, hrst, hmat⟩
    · intro i r0 ends seqNo tos hop ts_p ts_v ts_e hs' hrst
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hrec_id', ← hrec_id]
        exact hab_r nm.row row ends seqNo tos hop ts_p ts_v ts_e hslot (hr_reset ▸ hrst)
      · exact hab_r i r0 ends seqNo tos hop ts_p ts_v ts_e hs hrst
    · rintro ⟨i, r0, hs', hne, hdef⟩
      rw [hdm]
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        exact hqueue.deferred_rows_sync ⟨nm.row, row, hslot, hr_state ▸ hne, hr_def ▸ hdef⟩
      · exact hqueue.deferred_rows_sync ⟨i, r0, hs, hne, hdef⟩
    · intro i r0 hs' hne hdef
      rw [hda]
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hrec_id', ← hrec_id]
        exact List.mem_append_left _ (hqueue.deferred_row_logged nm.row row hslot (hr_state ▸ hne) (hr_def ▸ hdef))
      · exact List.mem_append_left _ (hqueue.deferred_row_logged i r0 hs hne hdef)
    · intro i r0 hs' hne hdef
      rw [hda]
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        exact (hqueue.deferred_tw_live nm.row row hslot (hr_state ▸ hne) (hr_def ▸ hdef)).frame
          hr_state (by rw [hr_timers]) hr_tw_at_far
      · exact hqueue.deferred_tw_live i r0 hs hne hdef
    · intro hrf i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hr_reports]; exact hqueue.reports_owed_sound (hrep ▸ hrf) nm.row row hslot
      · exact hqueue.reports_owed_sound (hrep ▸ hrf) i r0 hs
    · intro hadvf i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hr_retrans]; exact hqueue.advice_owed_sound (hadv ▸ hadvf) nm.row row hslot
      · exact hqueue.advice_owed_sound (hadv ▸ hadvf) i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [show rowPendingReports row' = rowPendingReports row from by unfold rowPendingReports; rw [hr_reports],
            hr_reports]
        exact hpend_p nm.row row hslot
      · exact hpend_p i r0 hs
    · intro nm' rep
      rw [hmem_p nm' rep]
      constructor
      · rintro ⟨i, r0, hs, hnm, hmem⟩
        rcases hslot_fwd i r0 hs with ⟨hieq, hreq, hs'⟩ | ⟨_, hs'⟩
        · rw [hieq, hreq] at hnm; rw [hreq] at hmem
          exact ⟨nm.row, row', hs', by rw [hrec_id', ← hrec_id]; exact hnm,
            by rw [show rowPendingReports row' = rowPendingReports row from by unfold rowPendingReports; rw [hr_reports]]; exact hmem⟩
        · exact ⟨i, r0, hs', hnm, hmem⟩
      · rintro ⟨i, r0, hs', hnm, hmem⟩
        rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
        · rw [hieq, ← hreq] at hnm; rw [← hreq] at hmem
          exact ⟨nm.row, row, hslot, by rw [hrec_id, ← hrec_id']; exact hnm,
            by rw [show rowPendingReports row' = rowPendingReports row from by unfold rowPendingReports; rw [hr_reports]] at hmem; exact hmem⟩
        · exact ⟨i, r0, hs, hnm, hmem⟩
  -- Helper: `RowMatchesInc` preservation for untouched slots `i ≠ nm.row`
  have hother_id_ne : ∀ (i : Usize) (r0 : conn.Conn Bf Rn), i ≠ nm.row → slotRecordId i r0 ≠ tcpNameId nm := by
    intro i r0 hne heq
    have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) = nm :=
      tcpNameId_inj heq
    exact hne (congrArg fictionet_interface_streams.tcp.TcpName.row h1)
  have hmatch_other : ∀ i r0 inc, i ≠ nm.row →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId i r0) r0 inc := by
    intro i r0 inc hne hm
    refine { hm with
      in_names := (hnames_eq _).mpr hm.in_names
      listen_sync := fun hst => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hst
        have hsub_eq : subLog (slotRecordId i r0) (toHostLog (l ++ [ev])) = subLog (slotRecordId i r0) (toHostLog l) := by
          rw [hto_snoc, TcpLayerTopRecoverable.subLog_append]
          have hne_id : tcpNameId nm ≠ slotRecordId i r0 := (hother_id_ne i r0 hne).symm
          simp [subLog, hev, hne_id]
        refine ⟨h1, h2, h3, ?_, h5, by rw [hsub_eq]; exact h6⟩
        rw [hto_snoc, awaitsAt_snoc_nonOpen (slotRecordId i r0) (tcpNameId nm) (toHostLog l)
          ⟨none, none, .entry e⟩
          (by rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)]
        exact h4
      syn_recv_listen_carried := fun hst hop htw => by
        have hno : (Ev.entry e).isOpen = false := by
          rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        simpa only [hto_snoc, hev,
          awaitsAt_snoc_nonOpen (slotRecordId i r0) (tcpNameId nm) (toHostLog l)
            ⟨none, none, .entry e⟩ hno] using hm.syn_recv_listen_carried hst hop htw }
  have hreop_clean' : ∀ nm' ∈ names (toHostLog (l ++ [ev])), ∀ inc ∈ cs' nm',
      ∀ y m, (inc.start = .reopened ∧
        inc.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm' hnm' inc hinc y m hcar
    have hnm_l := (hnames_eq nm').mp hnm'
    by_cases heq : nm' = tcpNameId nm
    · subst heq
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
      rcases hinc with hp | rfl
      · exact hrows.reopen_no_syn_data _ hnm_l inc (by rw [hcs_nm]; exact List.mem_append_left _ hp) y m hcar
      · exact hrows.reopen_no_syn_data _ hnm_l last (by rw [hcs_nm]; simp) y m hcar
    · simp only [cs', heq, ↓reduceIte] at hinc
      exact hrows.reopen_no_syn_data _ hnm_l inc hinc y m hcar
  have hlisten_clean' : ∀ n ∈ names (toHostLog (l ++ [ev])),
      Uniq.AllListenStartClean (cs' n) := by
    intro n hn inc hinc hx
    have hn_old := (hnames_eq n).mp hn
    by_cases heq : n = tcpNameId nm
    · subst heq
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
      rcases hinc with hp | rfl
      · exact hrows.listen_start_clean _ hn_old inc
          (by rw [hcs_nm]; exact List.mem_append_left _ hp) hx
      · have hstart : nextStart last'.toConn = nextStart last.toConn := by
          have hproto : last'.toConn.proto = last.toConn.proto := hproto_last'
          unfold nextStart
          rw [hproto]
        have hprefix := Uniq.startPrefix_proj_protoRel (a₁ := last'.agreed) (a₂ := last.agreed)
          (l₁ := last'.log) (l₂ := last.log) (Or.inl hproto_last')
        rw [hprefix]
        exact hrows.listen_start_clean _ hn_old last (by rw [hcs_nm]; simp) (hstart ▸ hx)
    · simp only [cs', heq, ↓reduceIte] at hinc
      exact hrows.listen_start_clean _ hn_old inc hinc hx
  have hrows' : RowsInv mem laws config key s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreop_clean', hlisten_clean', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨n, hc, hle⟩ := hrows.count_ok; exact ⟨n, by rw [hcnt]; exact hc, hle⟩
    · intro i r0 g hs' hnm
      have hnm_l := (hnames_eq _).mp hnm
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_gen]; exact hrows.gen_mono nm.row row g hslot hnm_l
      · exact hrows.gen_mono i r0 g hs hnm_l
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_cold
      · exact hrows.cold_mask_sound i r0 hs
    · intro i r0 hs' hne
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_reset]; exact hrows.live_no_reset nm.row row hslot (hr_state ▸ hne)
      · exact hrows.live_no_reset i r0 hs hne
    · intro i r0 hs' hne
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_reports]; exact hrows.live_no_close_report nm.row row hslot (hr_state ▸ hne)
      · exact hrows.live_no_close_report i r0 hs hne
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_state, hr_fin]; exact hrows.est_fin_none nm.row row hslot
      · exact hrows.est_fin_none i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_estfin
      · exact hrows.est_recv_fin i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_rxsh
      · exact hrows.rx_shift_eq i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_retrans]; exact hrows.retrans_limits_wf nm.row row hslot
      · exact hrows.retrans_limits_wf i r0 hs
    · intro i r0 hs' hft
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_state, hr_una, hr_iss]; exact hrows.syn_una_iss_sync nm.row row hslot (hr_state ▸ hft)
      · exact hrows.syn_una_iss_sync i r0 hs hft
    · intro i r0 hs' hft
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_ends, hr_ts_offset]; exact hrows.ts_offset_sync nm.row row hslot (hr_state ▸ hft)
      · exact hrows.ts_offset_sync i r0 hs hft
    · intro i r0 hs' hft
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_state, hr_agreed]; exact hrows.receive_shift_sync nm.row row hslot (hr_state ▸ hft)
      · exact hrows.receive_shift_sync i r0 hs hft
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_presync
      · exact hrows.pre_sync_clean i r0 hs
    · intro i r0 hs' hft
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_maxbuf hft
      · exact hrows.send_max_le_buf i r0 hs hft
    · intro nm' hnm' inc hinc hcr
      have hnm_l := (hnames_eq nm').mp hnm'
      by_cases heq : nm' = tcpNameId nm
      · subst heq
        simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
        rcases hinc with hp | rfl
        · exact hrows.all_syns_ws _ hnm_l inc (by rw [hcs_nm]; exact List.mem_append_left _ hp) hcr
        · rw [hproto_last'] at hcr ⊢
          exact hrows.all_syns_ws _ hnm_l last (by rw [hcs_nm]; simp) hcr
      · simp only [cs', heq, ↓reduceIte] at hinc
        exact hrows.all_syns_ws _ hnm_l inc hinc hcr
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨hne, hs⟩
      · obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16⟩ := hr_slot_wf'
        have hgl_at : (cs' (slotRecordId nm.row row')).getLast? = some last' := by
          rw [hrec_id']
          simp [cs', last']
        refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14,
          fun hst => ⟨(w15 hst).1, last', hgl_at, by rw [hrec_id']; exact hr_match', (w15 hst).2⟩,
          fun hft => ?_⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
          a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30⟩ := w16 hft
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
          a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
          last', hgl_at, by rw [hrec_id']; exact hr_match', a30⟩
      · have hwf := hrows.slot_wf i r0 hs
        have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
          simp [cs', hother_id_ne i r0 hne]
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
        · intro hst
          obtain ⟨hwk, inc, hgl, hm, hg⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
          exact ⟨hwk, inc, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc hne hm, hg⟩
        · intro hft
          have hft_wf := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          obtain ⟨inc, hgl, hm, hg⟩ := hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          exact ⟨hft_wf.1, hft_wf.2.1, hft_wf.2.2.1, hft_wf.2.2.2.1, hft_wf.2.2.2.2.1,
            hft_wf.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            inc, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc hne hm, hg⟩
    · intro nm' hnm' inc hinc hno
      have hnm_l := (hnames_eq nm').mp hnm'
      have hinc_l : inc ∈ cs nm' := by
        by_cases heq : nm' = tcpNameId nm
        · subst heq
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
          rcases hinc with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exfalso
            exact hno ⟨nm.row, row', hslot_at', by rw [hr_state]; exact hne_cl, hrec_id', hr_match'⟩
        · simpa [cs', heq] using hinc
      have hno_l : ¬ ActiveRowOwns mem laws s l nm' inc := by
        rintro ⟨i, r0, hs, hne0, hnm0, hm0⟩
        by_cases hi : i = nm.row
        · subst hi
          obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
          rw [hr0] at hr1; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr1)
          rw [hrec_id] at hnm0; subst hnm0
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
          rcases hinc with hp | rfl
          · have hlk := (hreads.1 _ hnm_l).2.1
            rw [hcs_nm] at hlk
            have hend_t := linked_init_ended hlk inc hp
            rw [hm0.not_ended] at hend_t; cases hend_t
          · exact hno ⟨nm.row, row', hslot_at', by rw [hr_state]; exact hne_cl, hrec_id', hr_match'⟩
        · exact hno ⟨i, r0, (hslot_fwd i r0 hs).resolve_left (fun h => hi h.1) |>.2,
            hne0, hnm0, by rw [← hnm0]; exact hmatch_other i r0 inc hi (hnm0 ▸ hm0)⟩
      obtain ⟨hend, hunt, _⟩ := hrows.closed_inc_ended nm' hnm_l inc hinc_l hno_l
      exact ⟨hend, hunt, closed_inc_ended_timed_of_rowsInv hclock' hreads' hreop_clean' hlisten_clean' hnm' hinc hend⟩
    · intro i j r1 r2 hne hs1 hs2 hf1 hf2
      rcases hslot_rel i r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
      · rcases hslot_rel j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · exact absurd rfl hne
        · rw [hr_ends]; exact hrows.unique_tcb nm.row j row r2 hne hslot h2 (hr_state ▸ hf1) hf2
      · rcases hslot_rel j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · rw [hr_ends]; exact hrows.unique_tcb i nm.row r1 row hne h1 hslot hf1 (hr_state ▸ hf2)
        · exact hrows.unique_tcb i j r1 r2 hne h1 h2 hf1 hf2
    · intro i j r1 r2 hne hs1 hs2 hl1 hl2
      rcases hslot_rel i r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
      · rcases hslot_rel j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · exact absurd rfl hne
        · rw [hr_ends, hr_bound]; exact hrows.unique_listen nm.row j row r2 hne hslot h2 (hr_state ▸ hl1) hl2
      · rcases hslot_rel j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · rw [hr_ends, hr_bound]; exact hrows.unique_listen i nm.row r1 row hne h1 hslot hl1 (hr_state ▸ hl2)
        · exact hrows.unique_listen i j r1 r2 hne h1 h2 hl1 hl2
    · intro i r0 inc' hact hftw
      rcases hslot_rel i r0 hact.1 with ⟨rfl, rfl⟩ | ⟨hne, hs⟩
      · have hftw0 : row.reopen.from_tw = true := by rw [← hr_reopen]; exact hftw
        have hact0 : ActiveRowInc mem laws s cs l nm.row row last :=
          ⟨hslot, hne_cl, by rw [hrec_id, hcs_nm]; simp, by rw [hrec_id]; exact hmatch0⟩
        have hinc_eq : inc' = last' := by
          have hgl := hact.2.2.1
          rw [hrec_id'] at hgl; simp [cs', last'] at hgl; exact hgl.symm
        subst hinc_eq
        obtain ⟨h1, h2, saved, pre, prev, savedRead, hcs_eq, hbody, hbodySeat⟩ :=
          hrows.reopen_saved_sync nm.row row last hact0 hftw0
        refine ⟨by rw [hr_state]; exact h1, h2, saved, pre, prev,
          by rw [hr_reopen]; exact savedRead, ?_, ?_,
            TcpLayerTopInv.ReopenSeatIss.frame hbodySeat hr_iss (by rw [hr_reopen])
              (fun hd => ⟨hr_isn.trans hd, hr_max⟩)⟩
        · rw [hrec_id']; simp only [cs', ↓reduceIte]
          rw [hrec_id] at hcs_eq
          have hinit_eq : init = pre ++ [prev] := by
            have h1 : init ++ [last] = (pre ++ [prev]) ++ [last] := by
              simpa [List.append_assoc] using hcs_nm.symm.trans hcs_eq
            exact List.append_inj_left' h1 rfl
          rw [hinit_eq]; simp [List.append_assoc, last']
        · have body : TcpLayerTopTimersTickSlot.ReopenBody config key last prev saved row.settings
              row.reopen.prev_max row.ends ((bufLaw laws).view row.recv_buffer.storage).length row.now.val :=
            hbody
          have retimed := TcpLayerTopTimersTickSlot.reopenBody_now_mono body hnow_mono
          rw [hr_reopen, hr_settings, hr_ends, hr_rbuf_cap]
          change TcpLayerTopTimersTickSlot.ReopenBody config key last' prev saved row.settings
            row.reopen.prev_max row.ends ((bufLaw laws).view row.recv_buffer.storage).length row'.now.val
          have appended : entries last'.log = entries last.log ++ [e] := by
            have entryLog : last'.log = last.log ++ [.entry e] := by
              unfold Conn.log
              simp [last', List.append_assoc]
            rw [entryLog, entries_snoc_entry]
          have settingsKept (defaults : Settings) :
              defaults.read (entries last.log ++ [e]) = defaults.read (entries last.log) :=
            settings_read_snoc_dataUser defaults _ he
          unfold TcpLayerTopTimersTickSlot.ReopenBody at retimed ⊢
          dsimp only at retimed ⊢
          rw [appended, show last'.pair = last.pair from rfl]
          simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn,
            diffservNow, ttlNow, settingsNow, settingsKept, lastCall_append]
          rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
            ⟨_, _, _, rfl⟩ <;>
            simpa only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn,
              diffservNow, ttlNow, settingsNow, lastCall, List.reverse_singleton,
              List.filterMap_cons, List.filterMap_nil, List.head?_nil, Option.none_or] using retimed
      · have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
          simp [cs', hother_id_ne i r0 hne]
        have hgl : (cs (slotRecordId i r0)).getLast? = some inc' := by
          rw [← hcs_eq]; exact hact.2.2.1
        have hwf := hrows.slot_wf i r0 hs
        have hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc' := by
          cases hst : r0.state with
          | Closed => exact absurd hst hact.2.1
          | Listen =>
            obtain ⟨_, inc0, hgl0, hm0, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
            rw [hgl0] at hgl; obtain rfl := Option.some.inj hgl; exact hm0
          | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
            have hft : HasFourTuple r0.state := by simp [HasFourTuple, hst]
            obtain ⟨inc0, hgl0, hm0, _⟩ := (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            rw [hgl0] at hgl; obtain rfl := Option.some.inj hgl; exact hm0
        rw [hcs_eq]
        exact hrows.reopen_saved_sync i r0 inc' ⟨hs, hact.2.1, hgl, hm⟩ hftw
  have hact_back : ∀ i r0 inc', ActiveRowInc mem laws s' cs' (l ++ [ev]) i r0 inc' →
      (i = nm.row ∧ r0 = row' ∧ inc' = last' ∧ ActiveRowInc mem laws s cs l nm.row row last) ∨
      (i ≠ nm.row ∧ ActiveRowInc mem laws s cs l i r0 inc') := by
    intro i r0 inc' ⟨hs', hne0, hgl', hm'⟩
    rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨hne, hs⟩
    · have hinc_eq : inc' = last' := by
        rw [hrec_id'] at hgl'; simp [cs', last'] at hgl'; exact hgl'.symm
      subst hinc_eq
      left
      refine ⟨rfl, rfl, rfl, hslot, hne_cl, by rw [hrec_id, hcs_nm]; simp, by rw [hrec_id]; exact hmatch0⟩
    · right
      have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
        simp [cs', hother_id_ne i r0 hne]
      have hgl : (cs (slotRecordId i r0)).getLast? = some inc' := by rw [← hcs_eq]; exact hgl'
      -- Recover `RowMatchesInc` at `l` from `hrows.slot_wf`
      have hwf := hrows.slot_wf i r0 hs
      have hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc' := by
        cases hst : r0.state with
        | Closed => exact absurd hst hne0
        | Listen =>
          obtain ⟨_, inc0, hgl0, hm0, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
          rw [hgl0] at hgl; obtain rfl := Option.some.inj hgl; exact hm0
        | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          have hft : HasFourTuple r0.state := by simp [HasFourTuple, hst]
          obtain ⟨inc0, hgl0, hm0, _⟩ := (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [hgl0] at hgl; obtain rfl := Option.some.inj hgl; exact hm0
      exact ⟨hne, hs, hne0, hgl, hm⟩
  have hnb' : NotBeforeInv mem laws s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc' hact hne_far
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · obtain ⟨t_arm, hta, hle⟩ := hnb.rto_floor nm.row row last hact0 (hr_timers ▸ hne_far)
        exact ⟨t_arm, Nat.le_trans hta hnow_mono, by rw [hr_timers, hr_rto]; exact hle⟩
      · exact hnb.rto_floor i r0 inc' hact0 hne_far
    · intro i r0 inc' hact hne_far
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · obtain ⟨t_arm, hta, hle⟩ := hnb.persist_floor nm.row row last hact0 (hr_timers ▸ hne_far)
        exact ⟨t_arm, Nat.le_trans hta hnow_mono, by rw [hr_timers]; exact hle⟩
      · exact hnb.persist_floor i r0 inc' hact0 hne_far
    · intro i r0 inc' hact
      have clock : s.clock.val ≤ s'.clock.val := by rw [hclk, hnow1]; exact Nat.le_max_right _ _
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · unfold PersistWake
        rw [hr_next, hr_una, hr_agreed, hr_timers]
        exact (hnb.persist_at_una nm.row row last hact0).clock_mono clock
      · exact (hnb.persist_at_una i r0 inc' hact0).clock_mono clock
    · intro i r0 inc' hact htw
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hr_timers, hr_tw_at_far, hproto_last']; exact hnb.time_wait_exact nm.row row last hact0 (hr_state ▸ htw)
      · exact hnb.time_wait_exact i r0 inc' hact0 htw
    · intro i r0 hs' hne
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_timers, hr_tw_at_far]; exact hnb.time_wait_only nm.row row hslot (hr_state ▸ hne)
      · exact hnb.time_wait_only i r0 hs hne
    · intro i r0 hs' hcl
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_ut_at] at hcl
        rw [hr_ut_ms, hr_state, hr_una, hr_max, hr_ka_ms, hr_probes]
        exact hnb.user_timeout_valid nm.row row hslot hcl
      · exact hnb.user_timeout_valid i r0 hs hcl
    · intro i r0 hs' hne_far
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · obtain ⟨hel, t_arm, hta, hlt⟩ := hnb.idle_positive_and_eligible nm.row row hslot (hr_timers ▸ hne_far)
        exact ⟨hr_idle_eq hel, t_arm, Nat.le_trans hta hnow_mono, by rw [hr_timers]; exact hlt⟩
      · exact hnb.idle_positive_and_eligible i r0 hs hne_far
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact ⟨hr_idle_exact.1, hr_idle_exact.2.1, hr_idle_exact.2.2.1, hr_idle_exact.2.2.2,
          KaOwedDue.frame (hnb.idle_deadlines_exact nm.row row hslot).2.2.2.2 hr_ka_owed hr_max hr_una
            hr_ka_from hr_ka_ms hr_lka hr_rto hnow_mono⟩
      · exact hnb.idle_deadlines_exact i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_rtt_min
      · exact hnb.rtt_min_floor i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_timers]; exact hnb.timers_wake_eq nm.row row hslot
      · exact hnb.timers_wake_eq i r0 hs
  have hdue' : DueInv mem laws s' cs' (l ++ [ev]) := by
    have hsub : ∀ x ∈ l, x ∈ l ++ [ev] := fun x hx => List.mem_append_left _ hx
    have hr_rod : RowReadyOrDeferred row → RowReadyOrDeferred row' := by
      rintro (h1 | h2)
      · exact Or.inl (hr_owes h1)
      · exact Or.inr (by rw [hr_def]; exact h2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc' hact how
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hproto_last'] at how; exact hr_rod (hdue.owed_conn_replies nm.row row last hact0 how)
      · exact hdue.owed_conn_replies i r0 inc' hact0 how
    · intro i r0 inc' hact hst hnx
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · have hss : row.send.next = row.send.iss := by
          rw [← hr_next, ← hr_iss]; exact hnx
        rcases hdue.active_open_syn_due nm.row row last hact0 (hr_state ▸ hst) hss with a | ⟨hlt, b | c⟩
        · exact Or.inl (hr_rod a)
        · exact Or.inr ⟨by rw [hr_una, hr_max]; exact hlt, Or.inl (by rw [hr_timers]; exact b)⟩
        · exact Or.inr ⟨by rw [hr_una, hr_max]; exact hlt, Or.inr (by rw [hclk, hnow1, hr_rto]; omega)⟩
      · exact (hdue.active_open_syn_due i r0 inc' hact0 hst hnx).imp id
          (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hclk, hnow1]; omega)⟩)
    · intro i r0 inc' idx rx hact hidx hneeds hno
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hproto_last'] at hidx hneeds hno
        obtain ⟨a1, a2, a3, hor⟩ := hdue.ack_deadline_armed nm.row row last idx rx hact0 hidx hneeds hno
        refine ⟨by rw [hr_state]; exact a1, by rw [hr_state]; exact a2, by rw [hr_state]; exact a3, ?_⟩
        rcases hor with ⟨ha, ho⟩ | ⟨ha, hd, hdef⟩ | ⟨ht1, ht2⟩
        · exact Or.inl ⟨hr_ack ha, hr_owes ho⟩
        · exact Or.inr (Or.inl ⟨hr_ack ha, by rw [hr_def]; exact hd,
            hdef.imp (fun hd0 => by rw [hrec_id', ← hrec_id]; exact ackDeferredBelow_mono hsub hd0)
              (fun hle => by rw [hclk, hnow1]; omega)⟩)
        · exact Or.inr (Or.inr ⟨by rw [hr_timers]; exact ht1, by rw [hr_timers]; exact ht2⟩)
      · obtain ⟨a1, a2, a3, hor⟩ := hdue.ack_deadline_armed i r0 inc' idx rx hact0 hidx hneeds hno
        refine ⟨a1, a2, a3, ?_⟩
        rcases hor with a | ⟨b1, b2, hdef⟩ | c
        · exact Or.inl a
        · exact Or.inr (Or.inl ⟨b1, b2, hdef.imp (ackDeferredBelow_mono hsub) (fun hle => by rw [hclk, hnow1]; omega)⟩)
        · exact Or.inr (Or.inr c)
    · intro i r0 inc' t0 hact heo
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hproto_last'] at heo
        obtain ⟨h1, hor⟩ := hdue.unacked_rto_armed nm.row row last t0 hact0 heo
        refine ⟨by rw [hr_una, hr_max]; exact h1, ?_⟩
        rcases hor with a | b | c
        · exact Or.inl (hr_rod a)
        · exact Or.inr (Or.inl (by rw [hr_timers]; exact b))
        · exact Or.inr (Or.inr (carryRto c))
      · obtain ⟨h1, hor⟩ := hdue.unacked_rto_armed i r0 inc' t0 hact0 heo
        refine ⟨h1, ?_⟩
        rcases hor with a | b | c
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (c.clock_mono clockLe))
    · intro i r0 inc' hact hlt
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · have hlt0 : row.send.una.val < row.send.max.val := by rw [← hr_una, ← hr_max]; exact hlt
        rcases hdue.unacked_retransmit_armed nm.row row last hact0 hlt0 with a | b | d
        · exact Or.inl (by rw [hr_timers]; exact a)
        · exact Or.inr (Or.inl (carryRto b))
        · exact Or.inr (Or.inr (by rw [hr_state]; exact d))
      · exact (hdue.unacked_retransmit_armed i r0 inc' hact0 hlt).imp_right
          (fun h => h.imp_left (fun c => c.clock_mono clockLe))
    · intro i r0 inc' b hact hpw hpos
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hproto_last'] at hpw
        rcases hr_zwp hpos with hpos0 | how'
        · obtain ⟨ha, hb⟩ := hdue.zwp_armed nm.row row last b hact0 hpw hpos0
          refine ⟨fun heq => ?_, fun hlt => ?_⟩
          · rcases ha (by rw [← hr_una, ← hr_next]; exact heq) with x | y | w | z
            · exact Or.inl (hr_rod x)
            · exact Or.inr (Or.inl (by rw [hr_timers]; exact y))
            · exact Or.inr (Or.inr (Or.inl ⟨by rw [hr_una, hr_max]; exact w.1, by rw [hr_timers]; exact w.2⟩))
            · exact Or.inr (Or.inr (Or.inr (carryRto z)))
          · rcases hb (by rw [← hr_una, ← hr_next]; exact hlt) with x | y | z
            · exact Or.inl (hr_rod x)
            · exact Or.inr (Or.inl (by rw [hr_timers]; exact y))
            · exact Or.inr (Or.inr (carryRto z))
        · exact ⟨fun _ => Or.inl (Or.inl how'), fun _ => Or.inl (Or.inl how')⟩
      · obtain ⟨ha, hb⟩ := hdue.zwp_armed i r0 inc' b hact0 hpw hpos
        refine ⟨fun heq => ?_, fun hlt => ?_⟩
        · rcases ha heq with x | y | hrt_zwp | z
          · exact Or.inl x
          · exact Or.inr (Or.inl y)
          · exact Or.inr (Or.inr (Or.inl hrt_zwp))
          · exact Or.inr (Or.inr (Or.inr (z.clock_mono clockLe)))
        · rcases hb hlt with x | y | z
          · exact Or.inl x
          · exact Or.inr (Or.inl y)
          · exact Or.inr (Or.inr (z.clock_mono clockLe))
    · intro i r0 inc' hact hfq
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rcases hdue.fin_queued_progress nm.row row last hact0 (hr_fin ▸ hfq) with a | b | c | d
        · exact Or.inl (hr_rod a)
        · exact Or.inr (Or.inl (by rw [hr_una, hr_max]; exact b))
        · exact Or.inr (Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs c (by rw [hr_timers]) hr_hold)))
        · exact Or.inr (Or.inr (Or.inr (by rw [hclk, hnow1, hr_rto]; omega)))
      · rcases hdue.fin_queued_progress i r0 inc' hact0 hfq with a | b | c | d
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (Or.inl c))
        · exact Or.inr (Or.inr (Or.inr (by rw [hclk, hnow1]; omega)))
    · intro i r0 inc' hact hfq heq hempty hfree
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · have hempty_old : row.send_buffer.len = 0#usize := by
          apply UScalar.eq_of_val_eq
          have hempty_val := congrArg UScalar.val hempty
          have hzero : (0#usize).val = 0 := by decide
          rw [hzero] at hempty_val ⊢
          omega
        exact hr_rod (hdue.fin_queued_ready nm.row row last hact0 (hr_fin ▸ hfq)
          (by rw [← hr_una, ← hr_max]; exact heq) hempty_old (by rw [← hr_hold]; exact hfree))
      · exact hdue.fin_queued_ready i r0 inc' hact0 hfq heq hempty hfree
    · intro i r0 inc' hact hft hne hpos heq
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rcases hr_zwp hpos with hpos0 | how'
        · rcases hdue.unsent_progress nm.row row last hact0 (hr_state ▸ hft) (hr_state ▸ hne) hpos0
              (by rw [← hr_una, ← hr_max]; exact heq) with a | b | c
          · exact Or.inl (hr_rod a)
          · exact Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs b (by rw [hr_timers]) hr_hold))
          · exact Or.inr (Or.inr (by rw [hclk, hnow1, hr_rto]; omega))
        · exact Or.inl (Or.inl how')
      · rcases hdue.unsent_progress i r0 inc' hact0 hft hne hpos heq with a | b | c
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (by rw [hclk, hnow1]; omega))
    · intro i r0 hs' hrst
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_owes (hdue.pending_reset_tracked nm.row row hslot (hr_reset ▸ hrst))
      · exact hdue.pending_reset_tracked i r0 hs hrst
    · intro i r0 inc' hact hnp
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · exfalso
        exact hnp (by
          show NoPendingEndpointObligations tcpEndpointConfig last.agreed
            (entries (last.carried ++ (last.own ++ [.entry e]))) last.start.isReopened
          rw [← List.append_assoc, entries_snoc_entry]
          exact noPending_snoc_dataUser he hmatch0.no_pending_obl)
      · rw [hrep]; exact hdue.pending_report_pullable i r0 inc' hact0 hnp
  have hontime' : OnTime r l [ev] t t :=
    onTime_snoc_dataUser_step he ht_e hmatch0.in_names hcs_nm hclock hreads hrows
      hmatch0.not_ended hclock' hqueue' hreads' hrows'
  exact ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hontime'⟩

#print axioms sentBefore_false_of_ge_max
#print axioms sndFlight_le_window_max_of_eventOk
#print axioms sndFlight_lt_half_of_eventOk
#print axioms dataUser_preserves_meta
#print axioms tcpTopRel_snoc_hostRefused
#print axioms tcpTopRel_snoc_hostRefused_with
#print axioms live_dataUser_step_invs

#print axioms outstanding_una_true
#print axioms retrans_rto_snoc_dataUser
#print axioms urgentEndOffset_snoc_refused

end TcpLayerTopDataUserHelpers
