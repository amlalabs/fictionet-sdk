import RfcFormTcpUniq
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Scoreboard

/-! # Phase 1 (`Handshake`): `CallObl` for `TcpHostCall.Status` and `TcpHostCall.Set`

Implements two of the five `Phase1Handshake` obligations (parameterized by the
shared `Recoverable` lemma from `TcpLayerTopRecoverable`):
* `call_status`: refused (`call_status_refused`) + live (`host_status_spec` +
  `UserTrace` + `HostLog.hostReads_snoc_existing_conn`).
* `call_set`: refused (`call_set_refused`) + live implementation-local settings
  (`CallsEv.localSetting`) + live RFC-visible settings (`UserTrace` +
  `HostLog.hostReads_snoc_existing_conn`).
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeStatusSetObservers`: trace and IncReopens observers after appending .entry (.user t c) for STATUS or a setting
- `TcpLayerTopHandshakeStatusSetTimes`: ACK deadlines, latest times and entry times over appended calls
- `TcpLayerTopHandshakeStatusSetArmIdle`: the exact arm_idle postcondition
- `TcpLayerTopHandshakeStatusSetSetting`: SettingWf, the setting reads and the per-setting steps
- `TcpLayerTopHandshakeStatusSetApplySetting`: the invariant-preservation spec of conn.Conn.apply_setting and the refreshed cold mask
- `TcpLayerTopHandshakeStatusSetRowStep`: SettingsMatch, RowStepOk and the observations of a setting
- `TcpLayerTopHandshakeStatusSetStepConn`: the TcpTopRel step that updates one live slot with SettingPreserves
- `TcpLayerTopHandshakeStatusSetStepLocal`: the TcpTopRel step for implementation-local Set calls
- `TcpLayerTopHandshakeStatusSetStatus`: Phase1Handshake.call_status
- `TcpLayerTopHandshakeStatusSetSet`: Phase1Handshake.call_set
- `TcpLayerTopHandshakeStatusSetChallenge`: the challenge-ACK policy settings
-/

/-! # TcpLayerTopHandshakeStatusSet: trace and IncReopens observers after appending .entry (.user t c) for STATUS or a setting -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopHandshakeSpecs

open TcpLayerTopHandshakeRowSpecs

open TcpLayerTopHandshakeUserTrace


set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet

open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

theorem send_cold_fields {B E : Type} {c c' : conn.Conn B E}
    (h : SettingPreserves c c') :
    c'.send_cold =
      { c.send_cold with
        active_ts_offer := c'.send_cold.active_ts_offer
        ts_offset := c'.send_cold.ts_offset } := by
  exact congrArg (fun cold : conn.SendCold =>
    { cold with
      active_ts_offer := c'.send_cold.active_ts_offer
      ts_offset := c'.send_cold.ts_offset }) h.send_cold

/-! ## Pure trace & `IncReopens` helpers for appending `.entry (.user t c)` -/

theorem entries_snoc_entry {M : Type} (xs : List (Ev M)) (e : Entry M) :
    entries (xs ++ [.entry e]) = entries xs ++ [e] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp [entries, ih]

theorem ne_close_of_isStatusOrSetting {c : UserCall} (hc : IsStatusOrSetting c) : c ≠ .close := by
  cases c <;> simp [IsStatusOrSetting, UserCall.isSetting] at hc <;> exact fun h => nomatch h

theorem proj_entries_snoc_user {M : Type} (xs : List (Ev M)) (t : Nat) (c : UserCall) (hnc : c ≠ .close) :
    proj (entries (xs ++ [.entry (.user t c)])) = proj (entries xs) := by
  rw [entries_snoc_entry, proj_snoc_user _ _ _ hnc]

theorem lastCall_snoc_some {M α : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (f : UserCall → Option α) (v : α) (hf : f c = some v) :
    lastCall (tr ++ [.user t c]) f = some v := by
  simp [lastCall, hf]

theorem lastCall_snoc_none {M α : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (f : UserCall → Option α) (hf : f c = none) :
    lastCall (tr ++ [.user t c]) f = lastCall tr f := by
  simp [lastCall, hf]

theorem listens_snoc_status_or_setting {M : Type} (xs : List (Ev M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    listens (xs ++ [.entry (.user t c)]) = listens xs := by
  unfold listens
  rw [entries_snoc_entry]
  have hf : (match c with | .openPassive _ => some true | .openActive .. => some false | _ => none) = none := by
    cases c <;> simp [IsStatusOrSetting, UserCall.isSetting] at hc <;> rfl
  rw [lastCall_snoc_none _ t c _ hf]

theorem activeOpen_snoc_status_or_setting {M : Type} (xs : List (Ev M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    activeOpen (xs ++ [.entry (.user t c)]) = activeOpen xs := by
  unfold activeOpen
  rw [entries_snoc_entry]
  have hf : (match c with | .openActive .. => some true | .openPassive _ => some false | _ => none) = none := by
    cases c <;> simp [IsStatusOrSetting, UserCall.isSetting] at hc <;> rfl
  rw [lastCall_snoc_none _ t c _ hf]

theorem listening_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    listening (tr ++ [.user t c]) = listening tr := by
  unfold listening
  have hf : (match c with | .openPassive _ => some true | .openActive .. => some false | _ => none) = none := by
    cases c <;> simp [IsStatusOrSetting, UserCall.isSetting] at hc <;> rfl
  rw [lastCall_snoc_none _ t c _ hf, proj_snoc_user _ _ _ (ne_close_of_isStatusOrSetting hc)]

theorem openedPassively_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    openedPassively (tr ++ [.user t c]) = openedPassively tr := by
  unfold openedPassively
  have hf : (match c with | .openPassive _ => some true | .openActive .. => some false | _ => none) = none := by
    cases c <;> simp [IsStatusOrSetting, UserCall.isSetting] at hc <;> rfl
  rw [lastCall_snoc_none _ t c _ hf]

private theorem takeWhile_snoc_false {α : Type} (p : α → Bool) (xs : List α) (e : α) (he : p e = false) :
    (xs ++ [e]).takeWhile p = xs.takeWhile p := by
  induction xs with
  | nil => simp [List.takeWhile, he]
  | cons x rest ih =>
    simp only [List.cons_append, List.takeWhile]
    cases p x <;> simp [ih]

theorem rtoAtReaction_snoc_user {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (c : UserCall) (i : Nat) (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [Entry.user t c]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction reactionEnd
  dsimp only
  have hd : (tr ++ [Entry.user t c]).drop (i + 1) = tr.drop (i + 1) ++ [Entry.user t c] :=
    List.drop_append_of_le_length (by omega)
  rw [hd, takeWhile_snoc_false Entry.isReaction _ _ rfl]
  have htw_le : ((tr.drop (i + 1)).takeWhile Entry.isReaction).length ≤ (tr.drop (i + 1)).length := by
    generalize tr.drop (i + 1) = ys
    induction ys with
    | nil => simp
    | cons y rest ih => cases h : Entry.isReaction y <;> simp [List.takeWhile, h]; omega
  have hle : i + 1 + ((tr.drop (i + 1)).takeWhile Entry.isReaction).length ≤ tr.length := by
    simp only [List.length_drop] at htw_le; omega
  rw [List.take_append_of_le_length hle]

private theorem startPrefix_snoc_user_of_ne_start {M : Type} (a : Agreed) (xs : List (Ev M))
    (t : Nat) (c : UserCall) (hnc : c ≠ .close)
    (hne : phase a (proj (entries xs)) ≠ .start) :
    startPrefix a (xs ++ [Ev.entry (Entry.user t c)]) = startPrefix a xs := by
  unfold startPrefix
  have hlen : (xs ++ [Ev.entry (Entry.user t c)]).length + 1 = (xs.length + 1) + 1 := by simp
  rw [hlen, List.range_succ, List.filter_append]
  have hlast_f : (phase a (proj (entries ((xs ++ [Ev.entry (Entry.user t c)]).take (xs.length + 1)))) == .start) = false := by
    rw [List.take_of_length_le (by simp), proj_entries_snoc_user _ _ _ hnc]
    exact beq_eq_false_iff_ne.mpr hne
  have hfc : (List.range (xs.length + 1)).filter
      (fun n => phase a (proj (entries ((xs ++ [Ev.entry (Entry.user t c)]).take n))) == .start) =
      (List.range (xs.length + 1)).filter
      (fun n => phase a (proj (entries (xs.take n))) == .start) := by
    apply List.filter_congr; intro n hn
    have hle : n ≤ xs.length := Nat.lt_succ_iff.mp (List.mem_range.mp hn)
    rw [List.take_append_of_le_length hle]
  rw [hfc]
  simp only [List.filter_cons, hlast_f, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
  set flt := (List.range (xs.length + 1)).filter (fun n => phase a (proj (entries (xs.take n))) == .start)
  have hk_le : flt.getLast?.getD 0 ≤ xs.length := by
    cases hgl : flt.getLast? with
    | none => simp
    | some k =>
      have hk_mem : k ∈ flt := List.mem_of_getLast? hgl
      exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hk_mem).1)
  rw [List.take_append_of_le_length hk_le]

theorem listenCarried_snoc_user_of_ne_start {M : Type} (a : Agreed) (xs : List (Ev M))
    (t : Nat) (c : UserCall) (hnc : c ≠ .close)
    (hne : phase a (proj (entries xs)) ≠ .start) :
    listenCarried a (xs ++ [Ev.entry (Entry.user t c)]) =
      if isListenerSetting c then listenCarried a xs ++ [Ev.entry (Entry.user t c)] else listenCarried a xs := by
  unfold listenCarried
  dsimp only
  rw [startPrefix_snoc_user_of_ne_start a xs t c hnc hne]
  have hpre_le : (startPrefix a xs).length ≤ xs.length := by
    unfold startPrefix; simp
  rw [List.drop_append_of_le_length hpre_le, List.filter_append]
  cases his : isListenerSetting c with
  | true => simp [his, List.append_assoc]
  | false => simp [his]

private theorem mem_listenCarried_mem {M : Type} (a : Agreed) (xs : List (Ev M)) (x : Ev M)
    (hx : x ∈ listenCarried a xs) : x ∈ xs := by
  unfold listenCarried at hx
  rcases List.mem_append.mp hx with h1 | h2
  · unfold startPrefix at h1; exact List.mem_of_mem_take h1
  · exact List.mem_of_mem_drop (List.mem_filter.mp h2).1

theorem mem_entries_listenCarried {M : Type} (a : Agreed) (xs : List (Ev M)) (e : Entry M)
    (he : e ∈ entries (listenCarried a xs)) : e ∈ entries xs := by
  have haux : ∀ (ys : List (Ev M)), e ∈ entries ys →
      Ev.entry e ∈ ys ∨ ∃ t s er, e = Entry.optionReset t s.bytes er ∧ Ev.reset t s er ∈ ys := by
    intro ys h; induction ys with
    | nil => cases h
    | cons y rest ih =>
      cases y with
      | entry e0 =>
        simp only [entries, List.mem_cons] at h
        rcases h with rfl | h'
        · exact Or.inl List.mem_cons_self
        · rcases ih h' with h1 | ⟨t, s, er, h1, h2⟩
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr ⟨t, s, er, h1, List.mem_cons_of_mem _ h2⟩
      | dropped _ _ _ =>
        simp only [entries] at h
        rcases ih h with h1 | ⟨t, s, er, h1, h2⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨t, s, er, h1, List.mem_cons_of_mem _ h2⟩
      | reset t0 s0 er0 =>
        simp only [entries, List.mem_cons] at h
        rcases h with rfl | h'
        · exact Or.inr ⟨t0, s0, er0, rfl, List.mem_cons_self⟩
        · rcases ih h' with h1 | ⟨t, s, er, h1, h2⟩
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr ⟨t, s, er, h1, List.mem_cons_of_mem _ h2⟩
  have hback : ∀ (ys : List (Ev M)),
      (Ev.entry e ∈ ys ∨ ∃ t s er, e = Entry.optionReset t s.bytes er ∧ Ev.reset t s er ∈ ys) →
      e ∈ entries ys := by
    intro ys h; induction ys with
    | nil =>
      rcases h with h1 | ⟨_, _, _, _, h2⟩
      · cases h1
      · cases h2
    | cons y rest ih =>
      rcases h with h1 | ⟨t, s, er, rfl, h2⟩
      · rcases List.mem_cons.mp h1 with rfl | hr
        · exact List.mem_cons_self
        · cases y <;> simp only [entries]
          · exact List.mem_cons_of_mem _ (ih (Or.inl hr))
          · exact ih (Or.inl hr)
          · exact List.mem_cons_of_mem _ (ih (Or.inl hr))
      · rcases List.mem_cons.mp h2 with rfl | hr
        · exact List.mem_cons_self
        · cases y <;> simp only [entries]
          · exact List.mem_cons_of_mem _ (ih (Or.inr ⟨t, s, er, rfl, hr⟩))
          · exact ih (Or.inr ⟨t, s, er, rfl, hr⟩)
          · exact List.mem_cons_of_mem _ (ih (Or.inr ⟨t, s, er, rfl, hr⟩))
  rcases haux _ he with h1 | ⟨t, s, er, h1, h2⟩
  · exact hback xs (Or.inl (mem_listenCarried_mem a xs (.entry e) h1))
  · exact hback xs (Or.inr ⟨t, s, er, h1, mem_listenCarried_mem a xs (.reset t s er) h2⟩)

theorem connectionLive_of_listening {M : Type} (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (hl : listening tr = true) :
    connectionLive a tr reopened = true := by
  unfold listening at hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨⟨hlast, hne⟩, -⟩, -⟩ := hl
  have hopen : tr.any Entry.openCall = true := by
    unfold lastCall at hlast
    have hmem : true ∈ tr.reverse.filterMap (fun e => match e with
        | .user _ c => (fun c => match c with
            | .openPassive _ => some true
            | .openActive .. => some false
            | _ => none) c
        | _ => none) := List.mem_of_head? hlast
    obtain ⟨e, he_rev, hfe⟩ := List.mem_filterMap.mp hmem
    have he : e ∈ tr := List.mem_reverse.mp he_rev
    rw [List.any_eq_true]
    refine ⟨e, he, ?_⟩
    cases e with
    | user _ uc =>
      cases uc <;> simp [Entry.openCall] at hfe ⊢
    | _ => simp at hfe
  unfold connectionLive
  simp [hopen, hne]

theorem connectionLive_snoc_status_or_setting {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (t : Nat) (c : UserCall) (hc : IsStatusOrSetting c) :
    connectionLive a (tr ++ [Entry.user t c]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  have hno : Entry.openCall (Entry.user t c : Entry M) = false := by
    cases c <;> simp [IsStatusOrSetting, UserCall.isSetting] at hc <;> rfl
  simp [List.any_append, hno, proj_snoc_user _ _ _ (ne_close_of_isStatusOrSetting hc)]

theorem any_closeCall_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    (tr ++ [Entry.user t c]).any Entry.closeCall = tr.any Entry.closeCall := by
  have hnc : Entry.closeCall (Entry.user t c : Entry M) = false := by
    cases c <;> simp [IsStatusOrSetting, UserCall.isSetting] at hc <;> rfl
  simp [List.any_append, hnc]

theorem sendStream_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    sendStream (tr ++ [Entry.user t c]) = sendStream tr := by
  cases c <;> simp [IsStatusOrSetting, UserCall.isSetting] at hc <;> simp [sendStream, List.filterMap_append]

theorem receivedStream_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    receivedStream (tr ++ [Entry.user t c]) = receivedStream tr := by
  cases c <;> simp [IsStatusOrSetting, UserCall.isSetting] at hc <;> simp [receivedStream, List.filterMap_append]

theorem written_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    written (tr ++ [Entry.user t c]) = written tr := by
  simp [written, sendStream_snoc_status_or_setting tr t c hc]

theorem sentNew_snoc_status_or_setting {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (c : UserCall) :
    sentNew a (tr ++ [Entry.user t c]) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_snoc, List.map_append]
  simp

theorem congestionNow_snoc_user {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall) :
    congestionNow (tr ++ [Entry.user t c]) = congestionNow tr := by
  simp [congestionNow]

theorem dupAcks_snoc_user {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (c : UserCall) :
    dupAcks a (tr ++ [Entry.user t c]) = dupAcks a tr := by
  unfold dupAcks; rw [prefixes_snoc, List.foldl_append]; rfl

theorem inRecovery_snoc_user {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (c : UserCall) :
    inRecovery a (tr ++ [Entry.user t c]) = inRecovery a tr := by
  unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl

theorem lossEpisode_snoc_user {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (c : UserCall) :
    lossEpisode a (tr ++ [Entry.user t c]) = lossEpisode a tr := by
  unfold lossEpisode; rw [prefixes_snoc, List.foldl_append]; rfl

theorem rtoRecoveryPoint_snoc_user {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (c : UserCall) :
    rtoRecoveryPoint a (tr ++ [Entry.user t c]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint; rw [prefixes_snoc, List.foldl_append]; rfl

theorem reducedThisWindow_snoc_user {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hnc : c ≠ .close) :
    reducedThisWindow a (tr ++ [Entry.user t c]) = reducedThisWindow a tr := by
  unfold reducedThisWindow
  have hlast : lastReductionOffset a (tr ++ [Entry.user t c]) = lastReductionOffset a tr := by
    unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl
  rw [hlast, proj_snoc_user _ _ _ hnc, sentNew_snoc_status_or_setting]

theorem urgentEndOffset_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    urgentEndOffset (tr ++ [Entry.user t c]) = urgentEndOffset tr := by
  unfold urgentEndOffset; rw [prefixes_snoc, List.foldl_append]
  cases c <;> simp [IsStatusOrSetting, UserCall.isSetting] at hc <;> rfl

theorem outstanding_una_of_snd_sync {a : Agreed} {p : List Event} {una max : U64}
    (hiss : (sndState a p).iss.isSome = true)
    (huna : (sndState a p).una = UInt32.ofNat una.val)
    (hnxt : (sndState a p).nxt = UInt32.ofNat max.val)
    (hlt : una.val < max.val) (hgap : max.val - una.val < 4294967296) :
    outstanding (sndState a p) (UInt32.ofNat una.val) = true := by
  unfold outstanding inRange32
  rw [hiss, huna, hnxt, Bool.true_and]
  have hsub : (UInt32.ofNat max.val - UInt32.ofNat una.val).toNat =
      (4294967296 - (una.val % 4294967296) + (max.val % 4294967296)) % 4294967296 := by
    change ((UInt32.ofNat max.val).toBitVec - (UInt32.ofNat una.val).toBitVec).toNat = _
    rw [BitVec.toNat_sub]; rfl
  have hdist : SerialArithmetic.distance SerialArithmetic.tcpBits
      (UInt32.ofNat una.val).toNat (UInt32.ofNat una.val).toNat = some 0 := by
    unfold SerialArithmetic.distance SerialArithmetic.Valid SerialArithmetic.modulus SerialArithmetic.tcpBits
    have hlt32 : (UInt32.ofNat una.val).toNat < 4294967296 := (UInt32.ofNat una.val).toNat_lt
    simp [hlt32]; omega
  rw [hdist, Option.any_some, hsub, decide_eq_true_eq]
  omega

theorem stalledSince_snoc_user {M : Type} (a : Agreed) (tr : List (Entry M)) (y : UInt32) (t : Nat) (c : UserCall)
    (hnc : c ≠ .close) (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [Entry.user t c]) y = stalledSince a tr y := by
  unfold stalledSince; rw [prefixes_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, proj_snoc_user _ _ _ hnc, hout, ↓reduceIte]

theorem probeTransmissions_snoc_user {M : Type} (a : Agreed) (tr : List (Entry M)) (y : UInt32) (t : Nat) (c : UserCall)
    (hnc : c ≠ .close) (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [Entry.user t c]) y = probeTransmissions a tr y := by
  unfold probeTransmissions; rw [prefixes_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, proj_snoc_user _ _ _ hnc, hout, ↓reduceIte]

theorem rtoAfter_snoc_user {M : Type} (p : RtoProfile) (a : Agreed) (tr : List (Entry M))
    (t : Nat) (c : UserCall) (hnc : c ≠ .close) :
    rtoAfter p a (tr ++ [Entry.user t c]) = rtoAfter p a tr := by
  unfold rtoAfter; rw [prefixes_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, rtoStep, proj_snoc_user _ _ _ hnc]
  cases established a (proj tr) <;> simp

theorem lastSend_snoc_user {M : Type} (p : RtoProfile) (a : Agreed) (tr : List (Entry M)) (y : UInt32)
    (t : Nat) (c : UserCall) :
    lastSend p a (tr ++ [Entry.user t c]) y = lastSend p a tr y := by
  unfold lastSend; rw [prefixes_snoc, List.foldl_append]; rfl

theorem sameStall_snoc_user {M : Type} {a : Agreed} {tr : List (Entry M)} {y : UInt32} {k : Nat}
    {t : Nat} {c : UserCall} (hnc : c ≠ .close)
    (h : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [Entry.user t c]) y k (tr ++ [Entry.user t c]).length := by
  obtain ⟨hk_lt, hall, hrx⟩ := h
  have hlen : (tr ++ [Entry.user t c]).length = tr.length + 1 := by simp
  rw [hlen]
  have htake_end : (tr ++ [Entry.user t c]).take (tr.length + 1) = tr ++ [Entry.user t c] :=
    List.take_of_length_le (by simp)
  have hproj_end : proj ((tr ++ [Entry.user t c]).take (tr.length + 1)) = proj (tr.take tr.length) := by
    rw [htake_end, List.take_length, proj_snoc_user _ _ _ hnc]
  refine ⟨by omega, ?_, ?_⟩
  · intro l hkl hle
    by_cases hlt : l ≤ tr.length
    · rw [take_snoc_le tr (.user t c) hlt, hproj_end]
      exact hall l hkl hlt
    · have hl_eq : l = tr.length + 1 := by omega
      subst hl_eq
      rw [hproj_end]
      exact hall tr.length (by omega) (Nat.le_refl _)
  · intro l r m hkl hlt hget hack hproc
    have hlt_tr : l < tr.length := lt_of_getElem?_snoc_ne hget (by simp)
    rw [getElem?_snoc_lt hlt_tr] at hget
    rw [take_snoc_le tr (.user t c) (by omega), take_snoc_le tr (.user t c) (by omega)]
    exact hrx l r m hkl hlt_tr hget hack hproc

theorem maxSmssInRange_snoc_user_pub {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (i : Nat) (hi : i < tr.length) :
    maxSmssInRange (tr ++ [Entry.user t c]) i ((tr ++ [Entry.user t c]).length - 1) =
      maxSmssInRange tr i (tr.length - 1) := by
  have hlen : (tr ++ [Entry.user t c]).length = tr.length + 1 := by simp
  unfold maxSmssInRange
  rw [hlen, List.range_succ, List.filter_append, List.filterMap_append]
  have hcond_last : decide (i < tr.length ∧ tr.length ≤ tr.length + 1 - 1) = true := by simp; omega
  have hget_last : (tr ++ [Entry.user t c])[tr.length]? = some (Entry.user t c) := by simp
  simp only [List.filter_cons, hcond_last, ↓reduceIte, List.filter_nil, List.filterMap_cons,
    List.filterMap_nil, hget_last, List.append_nil]
  have hfeq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr; intro k hk
    have hklt := List.mem_range.mp hk
    simp only [decide_eq_decide]; omega
  rw [hfeq]
  congr 1
  apply List.filterMap_congr; intro k hk
  rw [getElem?_snoc_lt (List.mem_range.mp (List.mem_filter.mp hk).1)]

private theorem proj_entries_resumedOwn_snoc_user {M : Type} (rest : List (Conn M)) (c : Conn M)
    (t : Nat) (u : UserCall) (hnc : u ≠ .close) :
    proj (entries (resumedOwn (rest ++ [{ c with own := c.own ++ [.entry (.user t u)] }]))) =
      proj (entries (resumedOwn (rest ++ [c]))) := by
  cases rest with
  | nil =>
    cases h : c.start <;> simp [resumedOwn, Start.isResumed, h, proj_entries_snoc_user _ _ _ hnc]
  | cons a ds => rfl

theorem incReopens_snoc_last_user {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    (init : List (Inc M)) (inc : Inc M) (t : Nat) (u : UserCall) (hnc : u ≠ .close)
    (h : IncReopens cfgOf secret tolPpm (init ++ [inc])) :
    IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [.entry (.user t u)] }]) := by
  let inc' : Inc M := { inc with own := inc.own ++ [.entry (.user t u)] }
  have hproto : inc'.proto = inc.proto := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.user t u)]))) =
         proj (entries (inc.carried ++ inc.own))
    rw [← List.append_assoc, proj_entries_snoc_user _ _ _ hnc]
  induction init with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at h ⊢
      refine ⟨fun hre net hnet => ?_, trivial⟩
      have h0 := h.1 hre net hnet
      simpa [inc', hproto] using h0
    | cons b ds =>
      simp only [List.cons_append, IncReopens] at h ⊢
      refine ⟨fun hre net hnet => ?_, ih h.2⟩
      have h0 := h.1 hre net hnet
      have hres := proj_entries_resumedOwn_snoc_user (ds.map Inc.toConn) inc.toConn t u hnc
      rw [List.map_append, List.map_singleton] at h0 ⊢
      simpa [inc', Inc.toConn, hres] using h0

end TcpLayerTopHandshakeStatusSet
