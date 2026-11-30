import TcpLayerTopHandshakeRowSpecs
import TcpLayerTopTimersTickCalmMask
import TcpLayerUser
import TcpLayerTopHandshakeUserTrace
import TcpLayerTopHandshakeHostLog
import RfcFormTcpUniq
import TcpLayerTopTimersTickSlot
import TcpLayerTopCloseLog
import TcpLayerTopDataRelOnTime
import TcpLayerTopDataUserHelpers

/-! # Phase 1 (`Handshake`): `CallObl` for `TcpHostCall.Status` and `TcpHostCall.Set`

Implements two of the five `Phase1Handshake` obligations (parameterized by the
shared `Recoverable` lemma from `TcpLayerTopRecoverable`):
* `call_status`: refused (`call_status_refused`) + live (`host_status_spec` +
  `UserTrace` + `HostLog.hostReads_snoc_existing_conn`).
* `call_set`: refused (`call_set_refused`) + live implementation-local settings
  (`CallsEv.localSetting`) + live RFC-visible settings (`UserTrace` +
  `HostLog.hostReads_snoc_existing_conn`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet

open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

private theorem send_cold_fields {B E : Type} {c c' : conn.Conn B E}
    (h : SettingPreserves c c') :
    c'.send_cold = { c.send_cold with active_ts_offer := c'.send_cold.active_ts_offer } := by
  exact congrArg (fun cold : conn.SendCold =>
    { cold with active_ts_offer := c'.send_cold.active_ts_offer }) h.send_cold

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

private theorem rtoAtReaction_snoc_user {M : Type} (p : RtoProfile) (a : Agreed)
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

private theorem listenCarried_snoc_user_of_ne_start {M : Type} (a : Agreed) (xs : List (Ev M))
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

private theorem mem_entries_listenCarried {M : Type} (a : Agreed) (xs : List (Ev M)) (e : Entry M)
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

private theorem outstanding_una_of_snd_sync {a : Agreed} {p : List Event} {una max : U64}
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

theorem ackDeferredBelow_append_left {M : Type} {l es : List (CallsEv M)} {nm : Nat} {rx : Rx}
    (h : AckDeferredBelow l nm rx) : AckDeferredBelow (l ++ es) nm rx := by
  rcases h with ⟨td, hmem, h1, h2⟩
  exact ⟨td, List.mem_append_left _ hmem, h1, h2⟩

theorem ackDeadlinesOkCalls_append_left {M : Type} {l es : List (CallsEv M)} {nm : Nat}
    {a : Agreed} {tr : List Event}
    (h : AckDeadlinesOkCalls l nm a tr) : AckDeadlinesOkCalls (l ++ es) nm a tr := fun i j r hij hi hna hj =>
  (h i j r hij hi hna hj).imp id ackDeferredBelow_append_left

theorem finishedAckOkCalls_append_left {M : Type} {l es : List (CallsEv M)} {nm : Nat}
    {a : Agreed} {tr : List Event}
    (h : FinishedAckOkCalls l nm a tr) : FinishedAckOkCalls (l ++ es) nm a tr := fun i r hi hna =>
  match h i r hi hna with
  | Or.inl ⟨k, tx, hik, hk, hcond, hacks⟩ =>
    Or.inl ⟨k, tx, hik, hk, hcond.imp id ackDeferredBelow_append_left, hacks⟩
  | Or.inr ⟨k, e, hik, hk, hcond, hend⟩ =>
    Or.inr ⟨k, e, hik, hk, hcond.imp id ackDeferredBelow_append_left, hend⟩

theorem latest_append_eq_clock {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (ev : CallsEv Msg) (now : U64)
    (ht : ev.time = some ((tcpHostForm receiveBytes key).clock l now)) :
    (tcpHostForm receiveBytes key).latest (l ++ [ev]) =
      (tcpHostForm receiveBytes key).clock l now := by
  let r := tcpHostForm receiveBytes key
  have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
    intro a b
    induction a with
    | nil => simp [Rfc.latest]
    | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
  rw [hlat_app]
  have hsing : r.latest [ev] = r.clock l now := by
    have hte : r.time ev = some (r.clock l now) := ht
    simp only [Rfc.latest, hte, Option.getD_some, Nat.max_zero]
  rw [hsing]
  exact Nat.max_eq_right (Nat.le_max_right now.val (r.latest l))

private theorem mem_entries_time {M : Type} : ∀ (xs : List (Ev M)) (e : Entry M),
    e ∈ entries xs → ∃ x ∈ xs, x.time = some e.time
  | [], _, h => by simp [entries] at h
  | .entry ent :: rest, e, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨.entry e, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, hxt⟩ := mem_entries_time rest e hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
  | .dropped _ _ _ :: rest, e, h => by
    simp only [entries] at h
    obtain ⟨x, hx, hxt⟩ := mem_entries_time rest e h
    exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
  | .reset t0 s0 e0 :: rest, e, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨.reset t0 s0 e0, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, hxt⟩ := mem_entries_time rest e hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩

theorem mem_proj_time {M : Type} : ∀ (tr : List (Entry M)) (ev : Event),
    ev ∈ proj tr → ∃ e ∈ tr, e.time = ev.time
  | [], _, h => by simp [proj] at h
  | e :: rest, ev, h => by
    simp only [proj, List.filterMap_cons] at h
    cases he : e.event? with
    | none =>
      rw [he] at h
      obtain ⟨e', he', ht⟩ := mem_proj_time rest ev h
      exact ⟨e', List.mem_cons_of_mem _ he', ht⟩
    | some ev0 =>
      rw [he] at h
      rcases List.mem_cons.mp h with rfl | hr
      · refine ⟨e, List.mem_cons_self, ?_⟩
        cases e with
        | user t c => cases c <;> simp [Entry.event?] at he; subst he; rfl
        | wire w => simp [Entry.event?] at he; subst he; rfl
        | sent x _ => simp [Entry.event?] at he; subst he; rfl
        | received r _ => simp [Entry.event?] at he; subst he; rfl
        | _ => simp [Entry.event?] at he
      · obtain ⟨e', he', ht⟩ := mem_proj_time rest ev hr
        exact ⟨e', List.mem_cons_of_mem _ he', ht⟩

theorem mem_rxs_event {p : List Event} {r : Rx} (hr : r ∈ rxs p) :
    Event.received r ∈ p := by
  unfold rxs at hr
  obtain ⟨ev, hev, hfev⟩ := List.mem_filterMap.mp hr
  cases ev <;> simp [Event.rx?] at hfev
  subst hfev; exact hev

theorem lastKeepAliveTime_mem {a : Agreed} {p : List Event} {t0 : Nat}
    (h : lastKeepAliveTime a p = some t0) :
    ∃ x : Tx, Event.sent x ∈ p ∧ x.t = t0 := by
  have hgen : ∀ (xs : List (List Event × Event)) (acc : Option Nat),
      (xs.foldl (fun t pe => match pe.2 with
        | .sent x => if keepAliveForm (sndState a pe.1) x.seg then some x.t else t
        | .received r => if r.d.action == .process then none else t
        | _ => t) acc) = some t0 →
      (∃ t1, acc = some t1 ∧ t1 = t0) ∨ ∃ (pre : List Event) (x : Tx), (pre, Event.sent x) ∈ xs ∧ x.t = t0 := by
    intro xs
    induction xs with
    | nil => intro acc hf; exact Or.inl ⟨t0, hf, rfl⟩
    | cons hd tl ih =>
      intro acc hf
      simp only [List.foldl_cons] at hf
      let acc1 := match hd.2 with
        | .sent x => if keepAliveForm (sndState a hd.1) x.seg then some x.t else acc
        | .received r => if r.d.action == RxAction.process then none else acc
        | _ => acc
      rcases ih acc1 (by simpa [acc1] using hf) with ⟨t1, hacc1, rfl⟩ | ⟨pre, x, hmem, hxt⟩
      · cases hhd : hd.2 with
        | sent x =>
          simp only [acc1, hhd] at hacc1
          split at hacc1
          · exact Or.inr ⟨hd.1, x, by rw [← hhd]; exact List.mem_cons_self, Option.some.inj hacc1⟩
          · exact Or.inl ⟨t1, hacc1, rfl⟩
        | received r =>
          simp only [acc1, hhd] at hacc1
          split at hacc1
          · cases hacc1
          · exact Or.inl ⟨t1, hacc1, rfl⟩
        | _ =>
          simp only [acc1, hhd] at hacc1
          exact Or.inl ⟨t1, hacc1, rfl⟩
      · exact Or.inr ⟨pre, x, List.mem_cons_of_mem _ hmem, hxt⟩
  have hwp_mem : ∀ (l acc : List Event) (pre : List Event) (e : Event),
      (pre, e) ∈ withPrefixAux acc l → e ∈ l := by
    intro l
    induction l with
    | nil => intro acc pre e hm; simp [withPrefixAux] at hm
    | cons x rest ih =>
      intro acc pre e hm
      simp only [withPrefixAux, List.mem_cons] at hm
      rcases hm with heq | hr
      · obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ _ hr)
  unfold lastKeepAliveTime at h
  rcases hgen (withPrefix p) none h with ⟨_, hc, _⟩ | ⟨pre, x, hmem, hxt⟩
  · cases hc
  · exact ⟨x, hwp_mem p [] pre (.sent x) hmem, hxt⟩

private theorem mem_inc_entries_time_le {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    {nm : Nat} {inc : Inc M} {t : Nat}
    (hmem : nm ∈ names log) (hinc : inc ∈ cs nm)
    (ht : ∀ e ∈ log, ∀ ta, e.time = some ta → ta ≤ t) :
    ∀ e ∈ entries inc.log, e.time ≤ t := by
  have hrec := hreads.1 nm hmem
  have hflat : (cs nm |>.map fun c => c.own).flatten = (subLog nm log).map Tagged.ev :=
    hrec.2.2.2.2.2.1.symm
  have hown_le : ∀ c ∈ cs nm, ∀ x ∈ c.own, ∀ ta, x.time = some ta → ta ≤ t := by
    intro c hc x hx ta hta
    have hx_flat : x ∈ (cs nm |>.map fun c => c.own).flatten :=
      List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, hc, rfl⟩, hx⟩
    rw [hflat] at hx_flat
    obtain ⟨tg, htg, rfl⟩ := List.mem_map.mp hx_flat
    exact ht (.conn nm tg) (mem_conn_of_mem_subLog htg) ta (by simpa [HostEv.time] using hta)
  have hcar_le : ∀ (cs0 : List (Inc M)) (before : Option (Conn M)),
      (∀ b, before = some b → ∀ x ∈ b.log, ∀ ta, x.time = some ta → ta ≤ t) →
      Linked before (cs0.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm cs0 →
      (∀ c ∈ cs0, c.Ok cfgOf secret tolPpm cfg) →
      (∀ c ∈ cs0, ∀ x ∈ c.own, ∀ ta, x.time = some ta → ta ≤ t) →
      (∀ a rest, cs0 = a :: rest → ∀ x ∈ a.carried, ∀ ta, x.time = some ta → ta ≤ t) →
      ∀ c ∈ cs0, ∀ x ∈ c.log, ∀ ta, x.time = some ta → ta ≤ t := by
    intro cs0
    induction cs0 with
    | nil => intro _ _ _ _ _ _ _ _ hc; cases hc
    | cons a rest ih =>
      intro before hbef hlink hreop hok hown ha_car c hc x hx ta hta
      have ha_all : ∀ y ∈ a.log, ∀ tb, y.time = some tb → tb ≤ t := by
        intro y hy tb htb
        rcases List.mem_append.mp hy with h1 | h2
        · exact ha_car a rest rfl y h1 tb htb
        · exact hown a List.mem_cons_self y h2 tb htb
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact ha_all x hx ta hta
      · cases rest with
        | nil => cases hrest
        | cons d ds =>
          simp only [List.map_cons, Linked] at hlink
          simp only [IncReopens] at hreop
          have hd_car : ∀ y ∈ d.carried, ∀ tb, y.time = some tb → tb ≤ t := by
            obtain ⟨-, -, hfol⟩ := hlink.1
            cases hst : d.start with
            | fresh =>
              rw [hst] at hfol; intro y hy; rw [hfol] at hy; cases hy
            | listen =>
              rw [hst] at hfol; intro y hy tb htb
              rw [hfol] at hy
              unfold listenCarried at hy
              rcases List.mem_append.mp hy with h1 | h2
              · exact ha_all y (List.mem_of_mem_take h1) tb htb
              · exact ha_all y (List.mem_of_mem_drop (List.mem_of_mem_filter h2)) tb htb
            | resumed =>
              rw [hst] at hfol; obtain ⟨b, hbeq, hdrop, -⟩ := hfol
              intro y hy tb htb
              rw [hdrop, resumeCarried] at hy
              rcases List.mem_append.mp hy with hy | hy
              · exact hbef b hbeq y (List.mem_of_mem_dropLast hy) tb htb
              · exact ha_all y (List.mem_append_right _ (List.mem_of_mem_filter hy)) tb htb
            | reopened =>
              rw [hst] at hfol
              obtain ⟨x0, y0, m0, -, _, hd_eq⟩ := hfol
              intro y hy tb htb
              rw [hd_eq, reopenCarried, List.mem_append] at hy
              rcases hy with hy | hy
              · exact ha_all y (List.mem_of_mem_filter hy) tb htb
              rw [List.mem_singleton] at hy
              subst hy
              obtain ⟨net, hnet, -, -⟩ := hok a List.mem_cons_self
              have hre := hreop.1 hst net hnet
              obtain ⟨x1, y1, tail, hx1_last, -, hd_proto, hy1_t, -, -⟩ := hre.2.2.1
              have hy0_eq : y1 = y0 := by
                have hdp : d.proto = .received y0 :: proj (entries d.own) := by
                  show proj (entries (d.carried ++ d.own)) = _
                  rw [hd_eq, Uniq.entries_append, Uniq.proj_append, reopenCarried_proj]
                  rfl
                rw [hdp] at hd_proto
                exact Event.received.inj (List.cons.inj hd_proto).1.symm
              subst hy0_eq
              have hx1_mem : Event.received x1 ∈ a.proto := List.mem_of_getLast? hx1_last
              obtain ⟨e1, he1, he1_t⟩ := mem_proj_time (entries a.log) (.received x1) hx1_mem
              obtain ⟨z1, hz1, hz1_t⟩ := mem_entries_time a.log e1 he1
              have htb_eq : tb = y1.t := by
                simp only [Ev.time, Entry.time, Option.some.injEq] at htb; exact htb.symm
              change e1.time = x1.t at he1_t
              rw [htb_eq, hy1_t]
              exact ha_all z1 hz1 x1.t (by rw [← he1_t]; exact hz1_t)
          exact ih (some a.toConn)
            (fun b hb => by cases hb; exact ha_all)
            hlink.2 hreop.2
            (fun u hu => hok u (List.mem_cons_of_mem _ hu))
            (fun u hu => hown u (List.mem_cons_of_mem _ hu))
            (fun u vs huv => by cases huv; exact hd_car)
            c hrest x hx ta hta
  have ha_car0 : ∀ a rest, cs nm = a :: rest → ∀ x ∈ a.carried, ∀ ta, x.time = some ta → ta ≤ t := by
    intro a rest heq x hx
    obtain ⟨c0, r0, hc0, -, hcr⟩ := hrec.1
    rw [heq] at hc0; cases hc0; rw [hcr] at hx; cases hx
  have hall := hcar_le (cs nm) none (fun _ h => by cases h) hrec.2.1 hrec.2.2.2.1 hrec.2.2.2.2.2.2.2.2 hown_le ha_car0 inc hinc
  intro e he
  obtain ⟨x, hx, hxt⟩ := mem_entries_time inc.log e he
  exact hall x hx e.time hxt

/-! ## Exact `arm_idle` postcondition (`IdleEligibleOrUserTimeoutActive` + `t_arm < idle`) -/

private theorem sat_add_val_u64 (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
  rw [hmax]
  change min U64.max (a.val + b.val) % 2 ^ UScalarTy.U64.numBits = min (a.val + b.val) U64.max
  have hlt : min U64.max (a.val + b.val) < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

theorem arm_idle_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hka_ms : c.keep_alive_ms = seq.FAR ∨ (1 ≤ c.keep_alive_ms.val ∧ c.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : c.user_timeout_ms = seq.FAR ∨ (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hidle_iff : c.idle = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR))
    (hka_ow : c.keep_alive_ms = seq.FAR → c.keep_alive_owed = conn.KeepAlive.No)
    (hiss_le : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val)
    (htimes : HasFourTuple c.state →
      c.keep_alive_from.val ≤ c.now.val ∧ c.outstanding_since.val ≤ c.now.val ∧ c.last_heard.val ≤ c.now.val) :
    ∃ ka ut idle1 w : U64,
      let c' : conn.Conn B E :=
        { c with incarnation.timers := { c.timers with idle := idle1, wake := w },
                 incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut }
      alive.Conn.arm_idle bR bM eR eM c = ok c' ∧
      idle1.val = min ka.val ut.val ∧
      w.val = min c.timers.retransmit.val (min c.timers.persist.val
                (min c.timers.time_wait.val (min c.timers.ack.val idle1.val))) ∧
      (c.state = .Closed ∨ c.state = .Listen → ka = seq.FAR ∧ ut = seq.FAR ∧ idle1 = seq.FAR) ∧
      (c.keep_alive_ms = seq.FAR → c.keep_alive_owed = conn.KeepAlive.No) ∧
      (c.idle = conn.Idle.Off → ka = seq.FAR ∧ ut = seq.FAR ∧ c.keep_alive_owed = conn.KeepAlive.No) ∧
      ka.val = keepAliveDeadline c' ∧
      ut.val = userTimeoutDeadline c' ∧
      (ut ≠ seq.FAR →
        c.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c.state ∧
        (c.send.una.val < c.send.max.val ∨ (c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val))) ∧
      (idle1 ≠ seq.FAR → IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ c.now.val ∧ t_arm < idle1.val) := by
  obtain ⟨ka, ut, idle1, w, harm, hka_dl, hut_dl, hmin, hw0⟩ :=
    TcpLayerTopTimersTickRow.arm_idle_spec bR bM eR eM c hiss_le
  have hw : w.val = min c.timers.retransmit.val (min c.timers.persist.val
      (min c.timers.time_wait.val (min c.timers.ack.val idle1.val))) := by
    simpa only [conn.Conn.timers, Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw0
  have hfar_val : seq.FAR.val = U64.max := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
  have hcl : c.state = .Closed ∨ c.state = .Listen →
      ka = seq.FAR ∧ ut = seq.FAR ∧ idle1 = seq.FAR := by
    intro hst
    rcases hst with hst | hst <;>
      have hka : ka = seq.FAR := UScalar.eq_of_val_eq (by rw [hka_dl]; simp [keepAliveDeadline, hst]) <;>
      have hut : ut = seq.FAR := UScalar.eq_of_val_eq (by rw [hut_dl]; simp [userTimeoutDeadline, hst]) <;>
      exact ⟨hka, hut, UScalar.eq_of_val_eq (by rw [hmin, hka, hut, Nat.min_self])⟩
  have hoff : c.idle = conn.Idle.Off → ka = seq.FAR ∧ ut = seq.FAR ∧ c.keep_alive_owed = conn.KeepAlive.No := by
    intro hoff
    obtain ⟨hka_f, hut_f⟩ := hidle_iff.mp hoff
    refine ⟨UScalar.eq_of_val_eq (by rw [hka_dl]; unfold keepAliveDeadline; simp [hka_f]),
            UScalar.eq_of_val_eq (by rw [hut_dl]; unfold userTimeoutDeadline; simp [hut_f]),
            hka_ow hka_f⟩
  have hka_post : c.idle = conn.Idle.On → ka ≠ seq.FAR →
      c.keep_alive_ms ≠ seq.FAR ∧ c.keep_alive_owed = conn.KeepAlive.No ∧
      (c.state = .Established ∨ c.state = .CloseWait ∨ c.state = .FinWait2) ∧
      c.send.max = c.send.una ∧
      c.keep_alive_from.val ≤ c.now.val ∧ c.keep_alive_from.val < ka.val := by
    intro hid hka_ne
    have hka_lt : ka.val < seq.FAR.val := by
      have hle : ka.val ≤ seq.FAR.val := by rw [hfar_val]; scalar_tac
      have hne_v : ka.val ≠ seq.FAR.val := fun hv => hka_ne (UScalar.eq_of_val_eq hv)
      omega
    have hdl := hka_dl
    unfold keepAliveDeadline at hdl
    dsimp only at hdl
    split_ifs at hdl with hnc
    · exact False.elim (by omega)
    all_goals
      push Not at hnc
      obtain ⟨hka_f, helig_ne, hmax_eq, howed_ne⟩ := hnc
      have hst_or : c.state = .Established ∨ c.state = .CloseWait ∨ c.state = .FinWait2 := by
        cases hst : c.state <;> simp [hst] at helig_ne ⊢
      have hft : HasFourTuple c.state := by rcases hst_or with h | h | h <;> simp [HasFourTuple, h]
      have howed_no : c.keep_alive_owed = conn.KeepAlive.No := by
        cases hko : c.keep_alive_owed <;> simp [hko] at howed_ne ⊢
      have hpos : 1 ≤ c.keep_alive_ms.val := by
        rcases hka_ms with h | h
        · exact False.elim (hka_f h)
        · exact h.1
      have hby_le : min (c.keep_alive_from.val + c.keep_alive_ms.val) seq.FAR.val ≤ ka.val := by
        rw [hdl]; try omega
      exact ⟨hka_f, howed_no, hst_or, hmax_eq, (htimes hft).1, by omega⟩
  have hut_post : c.idle = conn.Idle.On → ut ≠ seq.FAR →
      c.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c.state ∧
      ¬ (c.send.window = 0#u64 ∧ c.probe_answered = conn.Answered.Yes ∧ c.send.una ≠ c.send.iss) ∧
      (c.send.una.val < c.send.max.val ∨ (c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val)) ∧
      ∃ t_ut, t_ut ≤ c.now.val ∧ t_ut < ut.val := by
    intro hid hut_ne
    have hut_lt : ut.val < seq.FAR.val := by
      have hle : ut.val ≤ seq.FAR.val := by rw [hfar_val]; scalar_tac
      have hne_v : ut.val ≠ seq.FAR.val := fun hv => hut_ne (UScalar.eq_of_val_eq hv)
      omega
    have hdl := hut_dl
    unfold userTimeoutDeadline at hdl
    dsimp only at hdl
    split_ifs at hdl with hnc1 hnc2 hlt_um hka2
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · push Not at hnc1
      obtain ⟨hut_f, hinact_ne⟩ := hnc1
      have hft : HasFourTuple c.state := by
        cases hst : c.state <;> simp [hst, HasFourTuple] at hinact_ne ⊢
      have hpos : 1 ≤ c.user_timeout_ms.val := by
        rcases hut_ms with h | h
        · exact False.elim (hut_f h)
        · exact h.1
      have hnot_pa : ¬ (c.send.window = 0#u64 ∧ c.probe_answered = conn.Answered.Yes ∧ c.send.una ≠ c.send.iss) := by
        rintro ⟨hw0, hpa, hne_iss⟩
        exact hnc2 ⟨hw0, by simp [hpa], by simp [hne_iss]⟩
      exact ⟨hut_f, hft, hnot_pa, Or.inl hlt_um, c.outstanding_since.val, (htimes hft).2.1, by omega⟩
    · push Not at hnc1
      obtain ⟨hut_f, hinact_ne⟩ := hnc1
      have hft : HasFourTuple c.state := by
        cases hst : c.state <;> simp [hst, HasFourTuple] at hinact_ne ⊢
      have hpos : 1 ≤ c.user_timeout_ms.val := by
        rcases hut_ms with h | h
        · exact False.elim (hut_f h)
        · exact h.1
      have hnot_pa : ¬ (c.send.window = 0#u64 ∧ c.probe_answered = conn.Answered.Yes ∧ c.send.una ≠ c.send.iss) := by
        rintro ⟨hw0, hpa, hne_iss⟩
        exact hnc2 ⟨hw0, by simp [hpa], by simp [hne_iss]⟩
      have hle_lh : min (c.last_heard.val + c.user_timeout_ms.val) seq.FAR.val ≤ ut.val := by
        rw [hdl]; exact Nat.le_max_left _ _
      exact ⟨hut_f, hft, hnot_pa, Or.inr hka2, c.last_heard.val, (htimes hft).2.2, by omega⟩
    · exact False.elim (by omega)
  refine ⟨ka, ut, idle1, w, harm, hmin, hw, hcl, hka_ow, hoff, hka_dl, hut_dl,
    fun hut_ne => by
      have hidle_on : c.idle = conn.Idle.On := by
        cases hid : c.idle with
        | On => rfl
        | Off => exact False.elim (hut_ne (hoff hid).2.1)
      let ⟨h1, h2, _, h4, _⟩ := hut_post hidle_on hut_ne
      exact ⟨h1, h2, h4⟩, ?_⟩
  intro hne_idle
  have hidle_on : c.idle = conn.Idle.On := by
    cases hid : c.idle with
    | On => rfl
    | Off =>
      obtain ⟨hka_f, hut_f, -⟩ := hoff hid
      exact False.elim (hne_idle (UScalar.eq_of_val_eq (by rw [hmin, hka_f, hut_f, Nat.min_self])))
  by_cases hka_ne : ka ≠ seq.FAR
  · obtain ⟨h1, h2, h3, h4, hle_k, hlt_k⟩ := hka_post hidle_on hka_ne
    refine ⟨⟨hidle_on, Or.inl ⟨hka_ne, h1, h2, h3, h4⟩⟩, ?_⟩
    by_cases hut_ne : ut ≠ seq.FAR
    · obtain ⟨-, -, -, -, t_ut, hle_u, hlt_u⟩ := hut_post hidle_on hut_ne
      exact ⟨min c.keep_alive_from.val t_ut, Nat.le_trans (Nat.min_le_left _ _) hle_k, by rw [hmin]; omega⟩
    · push Not at hut_ne
      have hka_le : ka.val ≤ ut.val := by rw [hut_ne, hfar_val]; scalar_tac
      exact ⟨c.keep_alive_from.val, hle_k, by rw [hmin, Nat.min_eq_left hka_le]; exact hlt_k⟩
  · push Not at hka_ne
    have hut_ne : ut ≠ seq.FAR := by
      intro hut_f; apply hne_idle; apply UScalar.eq_of_val_eq; rw [hmin, hka_ne, hut_f, Nat.min_self]
    obtain ⟨h1, h2, h3, h4, t_ut, hle_u, hlt_u⟩ := hut_post hidle_on hut_ne
    have hut_le : ut.val ≤ ka.val := by rw [hka_ne, hfar_val]; scalar_tac
    exact ⟨⟨hidle_on, Or.inr ⟨hut_ne, h1, h2, h3, h4⟩⟩, t_ut, hle_u, by rw [hmin, Nat.min_eq_right hut_le]; exact hlt_u⟩

/-! ## Full invariant-preservation spec for `conn.Conn.apply_setting` -/

structure SettingWf {B E : Type} (c c' : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting) : Prop where
  preserves       : SettingPreserves c c'
  reports_urg_rem : c'.reports.urgent_remaining = c.reports.urgent_remaining
  retrans_probe   : c'.retrans.probe_since = c.retrans.probe_since
  has_rx_ack      : c'.has_rx_ack_window = c.has_rx_ack_window
  last_rx_ack     : c'.last_rx_ack_window = c.last_rx_ack_window
  ecn_ece         : c'.ecn.ece_owed = c.ecn.ece_owed
  ecn_cwr         : c'.ecn.cwr_owed = c.ecn.cwr_owed
  ecn_red         : c'.ecn.reduced_until = c.ecn.reduced_until
  ecn_th          : c'.ecn.timer_hold = c.ecn.timer_hold
  karn_eq         : c'.karn = c.karn
  probe_ans_eq    : c'.probe_answered = c.probe_answered
  probes_le       : c'.probes_unanswered.val ≤ c.probes_unanswered.val
  probe_clear     : c.keep_alive_owed = .No → c'.keep_alive_owed = .No
  last_heard_eq   : c'.idle = conn.Idle.On → c'.last_heard = c.now ∨ (c.idle = conn.Idle.On ∧ c'.last_heard = c.last_heard)
  ka_from_eq      : c'.idle = conn.Idle.On → c'.keep_alive_from = c.now ∨ (c.idle = conn.Idle.On ∧ c'.keep_alive_from = c.keep_alive_from)
  out_sync        : HasFourTuple c'.state → c'.send.una.val < c'.send.max.val → c'.idle = conn.Idle.On →
    c'.outstanding_since = c'.retrans.una_since
  r1_adv_reports  : c'.retrans.r1_advised = true → c'.settings.reports = conn.ReportSwitch.On →
    c.settings.reports = conn.ReportSwitch.On
  cold_mask_sound : ColdMaskSound c'
  ack_delay_le    : c'.ack_delay_ms.val ≤ 200
  challenge_le    : c'.challenge.count.val ≤ c'.settings.challenge_limit.val
  keep_alive_ms   : c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)
  user_timeout_ms : c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)
  idle_off_iff    : c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)
  listen_wake     : c'.state = .Listen → c'.timers.wake = seq.FAR
  idle_times_le   : HasFourTuple c'.state →
    c'.keep_alive_from.val ≤ c'.now.val ∧ c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val
  idle_deadlines  :
    c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
    (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
    (c'.idle = conn.Idle.Off →
      c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧ c'.keep_alive_owed = conn.KeepAlive.No) ∧
    (c'.idle = conn.Idle.On →
      c'.keep_alive_at.val = keepAliveDeadline c' ∧ c'.user_timeout_at.val = userTimeoutDeadline c')
  ut_valid        : c'.user_timeout_at ≠ seq.FAR →
    c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
    (c'.send.una.val < c'.send.max.val ∨ (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))
  idle_pos_elig   : c'.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive c' ∧ ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val
  nagle_eq        : c'.nagle = match setting with | .Nagle on => (if on then .On else .Off) | _ => c.nagle
  cubic_eq        : c'.settings.algorithm = match setting with | .Cubic on => (if on then .Cubic else .Reno) | _ => c.settings.algorithm
  r2_eq           : c'.settings.r2_ms = match setting with
    | .R2Ms ms => ms
    | _ => c.settings.r2_ms
  ut_ms_set       : ∀ ms, setting = .UserTimeoutMs ms →
    (c'.user_timeout_ms = seq.FAR ↔ ms = seq.FAR) ∧
    (ms ≠ seq.FAR → c'.user_timeout_ms.val = tcpClampIdleMs ms.val)
  ut_ms_other     : (∀ ms, setting ≠ .UserTimeoutMs ms) → c'.user_timeout_ms = c.user_timeout_ms
  ka_ms_set       : ∀ ms, setting = .KeepAliveMs ms →
    (c'.keep_alive_ms = seq.FAR ↔ ms = seq.FAR) ∧
    (ms ≠ seq.FAR → c'.keep_alive_ms.val = tcpClampIdleMs ms.val)
  ka_ms_other     : (∀ ms, setting ≠ .KeepAliveMs ms) → c'.keep_alive_ms = c.keep_alive_ms
  reports_en_eq   : c'.settings.reports = match setting with | .Reports on => (if on then .On else .Off) | _ => c.settings.reports
  tos_eq          : c'.tos = match setting with | .Tos v => v &&& 252#u8 | _ => c.tos
  hop_limit_eq    : c'.hop_limit = match setting with
    | .HopLimit .Default => none
    | .HopLimit (.Set v) => if v = 0#u8 then c.hop_limit else some v
    | _ => c.hop_limit
  syn_opts_ok     : TcpLayerUser.connSynOfferUnsettled c' = true →
    TcpLayerUser.connSynTimestampOffer c' = TcpLayerUser.connSynTimestampOffer c ∧ c'.ecn.enabled = c.ecn.enabled

private theorem start_keeping_wf {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hcms : ColdMaskSound c)
    (hka_ow : c.keep_alive_ms = seq.FAR → c.keep_alive_owed = conn.KeepAlive.No)
    (huna_le : HasFourTuple c.state → c.retrans.una_since.val ≤ c.now.val)
    (htimes : HasFourTuple c.state →
      c.keep_alive_from.val ≤ c.now.val ∧ c.outstanding_since.val ≤ c.now.val ∧ c.last_heard.val ≤ c.now.val)
    (hout_sync : HasFourTuple c.state → c.send.una.val < c.send.max.val → c.idle = conn.Idle.On →
      c.outstanding_since = c.retrans.una_since) :
    ∃ c' : conn.Conn B E,
      alive.Conn.start_keeping bR bM eR eM c = ok c' ∧
      c'.state = c.state ∧ c'.now = c.now ∧ c'.send = c.send ∧ c'.retrans = c.retrans ∧
      c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
      c'.ack_delay_ms = c.ack_delay_ms ∧ c'.challenge = c.challenge ∧
      c'.nagle = c.nagle ∧ c'.cc = c.cc ∧ c'.reports = c.reports ∧
      c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.ecn = c.ecn ∧
      c'.offer_timestamps = c.offer_timestamps ∧
      c'.has_rx_ack_window = c.has_rx_ack_window ∧ c'.last_rx_ack_window = c.last_rx_ack_window ∧
      c'.karn = c.karn ∧ c'.probe_answered = c.probe_answered ∧
      c'.timers = c.timers ∧ ColdMaskSound c' ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      c'.probes_unanswered.val ≤ c.probes_unanswered.val ∧
      (c.keep_alive_owed = .No → c'.keep_alive_owed = .No) ∧
      (c'.last_heard = c.now ∨ (c.idle = conn.Idle.On ∧ c'.last_heard = c.last_heard)) ∧
      (c'.keep_alive_from = c.now ∨ (c.idle = conn.Idle.On ∧ c'.keep_alive_from = c.keep_alive_from)) ∧
      (HasFourTuple c'.state → c'.send.una.val < c'.send.max.val → c'.outstanding_since = c'.retrans.una_since) ∧
      (HasFourTuple c'.state →
        c'.keep_alive_from.val ≤ c'.now.val ∧ c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val) ∧
      c'.settings = c.settings ∧ c'.send_cold = c.send_cold := by
  unfold alive.Conn.start_keeping alive.Conn.idle_on
  cases hid : c.incarnation.idle with
  | On =>
    simp only [hid, bind_ok, ↓reduceIte]
    exact ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hcms, hka_ow, Nat.le_refl _, id, Or.inr ⟨trivial, rfl⟩, Or.inr ⟨trivial, rfl⟩,
      fun hft hlt => hout_sync hft hlt hid, htimes, rfl, rfl⟩
  | Off =>
    simp only [hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : c.incarnation.send.max > c.incarnation.send.una
    · simp only [hgt, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hcms, fun _ => rfl, Nat.zero_le _, (fun _ => rfl), Or.inl rfl, Or.inl rfl,
        fun _ _ => rfl, fun hft => ⟨Nat.le_refl _, huna_le hft, Nat.le_refl _⟩, rfl, rfl⟩
    · simp only [hgt, ↓reduceIte]
      have hle_um : ¬ c.send.una.val < c.send.max.val := by
        intro hlt; exact hgt (show c.send.max.val > c.send.una.val by omega)
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hcms, fun _ => rfl, Nat.zero_le _, (fun _ => rfl), Or.inl rfl, Or.inl rfl,
        fun _ hlt => False.elim (hle_um hlt), fun _ => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, rfl, rfl⟩

private theorem settle_idle_wf {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ idl : conn.Idle,
      alive.Conn.settle_idle bR bM eR eM c = ok { c with incarnation.idle := idl } ∧
      (idl = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR)) := by
  have hand_far : (c.keep_alive_ms &&& c.user_timeout_ms) = seq.FAR ↔
      c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR := by
    have hfar_all : ∀ k, k < 64 → seq.FAR.bv.getLsbD k = true := by
      intro k hk
      have h1 : (seq.FAR.bv : BitVec 64) = BitVec.allOnes 64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_allOnes]
        change seq.FAR.val = 2 ^ 64 - 1
        simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
      change (seq.FAR.bv : BitVec 64).getLsbD k = true
      rw [h1, BitVec.getLsbD_allOnes]
      exact decide_eq_true hk
    constructor
    · intro heq
      have hbv : c.keep_alive_ms.bv &&& c.user_timeout_ms.bv = seq.FAR.bv := by
        simpa only [UScalar.bv_and] using congrArg UScalar.bv heq
      refine ⟨UScalar.eq_of_val_eq (congrArg BitVec.toNat ?_),
              UScalar.eq_of_val_eq (congrArg BitVec.toNat ?_)⟩
      · apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hbi := congrArg (fun v => v.getLsbD k) hbv
        rw [BitVec.getLsbD_and, hfar_all k hk, Bool.and_eq_true] at hbi
        rw [hfar_all k hk]; exact hbi.1
      · apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hbi := congrArg (fun v => v.getLsbD k) hbv
        rw [BitVec.getLsbD_and, hfar_all k hk, Bool.and_eq_true] at hbi
        rw [hfar_all k hk]; exact hbi.2
    · rintro ⟨h1, h2⟩; rw [h1, h2]
      apply UScalar.eq_of_val_eq
      apply congrArg BitVec.toNat
      rw [UScalar.bv_and]
      exact BitVec.and_self
  unfold alive.Conn.settle_idle
  simp only [lift, bind_ok]
  by_cases h : (c.keep_alive_ms &&& c.user_timeout_ms) = seq.FAR
  · exact ⟨.Off, by simp only [h, ↓reduceIte], by simp [hand_far.mp h]⟩
  · refine ⟨.On, by simp only [h, ↓reduceIte], ?_⟩
    exact ⟨(fun hc => by cases hc), (fun hp => False.elim (h (hand_far.mpr hp)))⟩

private theorem tos_mask_div4 (v : U8) : (v &&& 252#u8).val / 4 = v.val / 4 := by
  have hv : v.val < 2 ^ 8 := by scalar_tac
  have h252 : (252#u8 : U8).val = 252 := rfl
  rw [UScalar.val_and, h252]
  rw [← Nat.shiftRight_eq_div_pow _ 2, ← Nat.shiftRight_eq_div_pow _ 2]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hi : i < 6
  · have hbit : (252 : Nat).testBit (2 + i) = true := by
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    rw [hbit, Bool.and_true]
  · have h0 : v.val.testBit (2 + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ 2 + i)))
    rw [h0, Bool.false_and]

open TcpLayerTopTimersTickRow (refresh_cold_mask_spec)

private theorem refresh_cold_mask_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mask : U8)
    (run : conn.Conn.refresh_cold_mask bR bM eR eM c =
      ok { c with incarnation.cold_mask := mask }) :
    ColdMaskSound { c with incarnation.cold_mask := mask } :=
  (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM c _ run).2

/-- What a SET leaves of the future Timestamps offer and the challenge ACK
limit and interval. -/
def SettingReadsStep {B E : Type} (c c' : conn.Conn B E)
    (setting : fictionet_interface_streams.tcp.TcpSetting) : Prop :=
  c'.settings.offer_timestamps = (match setting with
    | .Timestamps on => on
    | _ => c.settings.offer_timestamps) ∧
  c'.settings.challenge_limit = (match setting with
    | .ChallengeAckLimit limit => limit
    | _ => c.settings.challenge_limit) ∧
  c'.settings.challenge_interval_ms = (match setting with
    | .ChallengeAckIntervalMs ms => if ms = 0#u64 then 1#u64 else ms
    | _ => c.settings.challenge_interval_ms)

/-- A SET with no RFC-visible call keeps the three reads. -/
theorem settingReadsStep_local {B E : Type} {c c' : conn.Conn B E}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (step : SettingReadsStep c c' setting) (local_ : tcpSettingAsk setting = .setLocal) :
    c'.settings.offer_timestamps = c.settings.offer_timestamps ∧
    c'.settings.challenge_limit = c.settings.challenge_limit ∧
    c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms := by
  obtain ⟨offer, limit, interval⟩ := step
  cases setting <;> simp_all [tcpSettingAsk]

/-- The future Timestamps offer and the challenge ACK limit and interval read
from a log, as `RowMatchesInc.settings_reads` states them. -/
def SettingsReads {Bf Rn : Type} (tr : List (Entry Msg)) (row : conn.Conn Bf Rn) : Prop :=
  row.settings.offer_timestamps = (Settings.read {} tr).timestamps ∧
  row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig tr ∧
  row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig tr

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- A STATUS or SET call moves the three reads exactly as the native SET does. -/
theorem settingsReads_snoc_setting {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {setting : fictionet_interface_streams.tcp.TcpSetting} {tr : List (Entry Msg)} {t : Nat}
    {uc : UserCall} (step : SettingReadsStep row row' setting)
    (ask : uc.toAsk = tcpSettingAsk setting) (prior : SettingsReads tr row) :
    SettingsReads (tr ++ [.user t uc]) row' := by
  obtain ⟨offer, limit, interval⟩ := step
  obtain ⟨offer0, limit0, interval0⟩ := prior
  have offer1 : row.settings.offer_timestamps =
      (lastCall tr fun | .setTimestampOffer on => some on | _ => none).getD false := offer0
  have limit1 : row.settings.challenge_limit.val =
      (lastCall tr fun | .setChallengeLimit n => some n | _ => none).getD 100 := limit0
  have interval1 : row.settings.challenge_interval_ms.val =
      (lastCall tr fun | .setChallengeInterval ms => some (max 1 ms) | _ => none).getD 1000 := interval0
  clear offer0 limit0 interval0
  have logged : ∀ {α : Type} (f : UserCall → Option α) (d : α),
      (lastCall (tr ++ [.user t uc]) f).getD d = (f uc).getD ((lastCall tr f).getD d) := by
    intro α f d
    rw [lastCall_append]
    cases hf : f uc <;> simp [lastCall, hf]
  have logged2 : ∀ {α : Type} (f : UserCall → Option α) (g : UserAsk → Option α) (d : α),
      (∀ c, f c = g c.toAsk) →
      (lastCall (tr ++ [.user t uc]) f).getD d = (g (tcpSettingAsk setting)).getD ((lastCall tr f).getD d) := by
    intro α f g d hfg
    rw [logged, hfg, ask]
  refine ⟨?_, ?_, ?_⟩
  · show _ = (lastCall (tr ++ [.user t uc]) _).getD _
    rw [logged2 (g := fun | .setTimestampOffer on => some on | _ => none), offer]
    · cases setting
      case HopLimit hl => cases hl <;> simp only [tcpSettingAsk] <;> (try split_ifs) <;>
        (try simp only [Option.getD_some, Option.getD_none]) <;> first | rfl | exact offer1
      all_goals simp only [tcpSettingAsk] <;> (try split_ifs) <;>
        (try simp only [Option.getD_some, Option.getD_none]) <;> first | rfl | exact offer1
    · intro c; cases c <;> rfl
  · show _ = (lastCall (tr ++ [.user t uc]) _).getD _
    rw [logged2 (g := fun | .setChallengeLimit n => some n | _ => none), limit]
    · cases setting
      case HopLimit hl => cases hl <;> simp only [tcpSettingAsk] <;> (try split_ifs) <;>
        (try simp only [Option.getD_some, Option.getD_none]) <;> first | rfl | exact limit1
      all_goals simp only [tcpSettingAsk] <;> (try split_ifs) <;>
        (try simp only [Option.getD_some, Option.getD_none]) <;> first | rfl | exact limit1
    · intro c; cases c <;> rfl
  · show _ = (lastCall (tr ++ [.user t uc]) _).getD _
    rw [logged2 (g := fun | .setChallengeInterval ms => some (max 1 ms) | _ => none), interval]
    · cases setting
      case ChallengeAckIntervalMs ms =>
        simp only [tcpSettingAsk, Option.getD_some]
        by_cases zero : ms = 0#u64
        · subst zero; rfl
        · have nz : ms.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
          simp only [zero, nz, ↓reduceIte]; omega
      case HopLimit hl => cases hl <;> simp only [tcpSettingAsk] <;> (try split_ifs) <;>
        (try simp only [Option.getD_some, Option.getD_none]) <;> first | rfl | exact interval1
      all_goals simp only [tcpSettingAsk] <;> (try split_ifs) <;>
        (try simp only [Option.getD_some, Option.getD_none]) <;> first | rfl | exact interval1
    · intro c; cases c <;> rfl

/-- A call that is no SET keeps the three reads of a row whose settings it keeps. -/
theorem settingsReads_snoc_other {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {tr : List (Entry Msg)} {e : Entry Msg} (same : row'.settings = row.settings)
    (other : e.setting = false) (prior : SettingsReads tr row) :
    SettingsReads (tr ++ [e]) row' := by
  have defaults : Settings.read {} (tr ++ [e]) = Settings.read {} tr := by
    rw [Settings.read_append, Settings.read_of_noSettings _ _ (by simpa using other)]
  have configured :
      settingsNow tcpEndpointConfig (tr ++ [e]) = settingsNow tcpEndpointConfig tr := by
    show Settings.read _ (tr ++ [e]) = Settings.read _ tr
    rw [Settings.read_append, Settings.read_of_noSettings _ _ (by simpa using other)]
  obtain ⟨offer, limit, interval⟩ := prior
  refine ⟨?_, ?_, ?_⟩
  · rw [same, defaults]; exact offer
  · show _ = (settingsNow tcpEndpointConfig (tr ++ [e])).challengeLimit
    rw [same, configured]; exact limit
  · show _ = (settingsNow tcpEndpointConfig (tr ++ [e])).challengeIntervalMs
    rw [same, configured]; exact interval

theorem apply_setting_wf {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting)
    (hcms : ColdMaskSound c)
    (hack_le : c.ack_delay_ms.val ≤ 200)
    (hchal_le : c.challenge.count.val ≤ c.settings.challenge_limit.val)
    (hka_ms : c.keep_alive_ms = seq.FAR ∨ (1 ≤ c.keep_alive_ms.val ∧ c.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : c.user_timeout_ms = seq.FAR ∨ (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hidle_iff : c.idle = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR))
    (hlis_wake : c.state = .Listen → c.timers.wake = seq.FAR)
    (hwake_eq : c.timers.wake.val =
      min c.timers.retransmit.val (min c.timers.ack.val
        (min c.timers.time_wait.val (min c.timers.persist.val c.timers.idle.val))))
    (hiss_le : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val)
    (huna_le : HasFourTuple c.state → c.retrans.una_since.val ≤ c.now.val)
    (htimes : HasFourTuple c.state →
      c.keep_alive_from.val ≤ c.now.val ∧ c.outstanding_since.val ≤ c.now.val ∧ c.last_heard.val ≤ c.now.val)
    (hout_sync : HasFourTuple c.state → c.send.una.val < c.send.max.val → c.idle = conn.Idle.On →
      c.outstanding_since = c.retrans.una_since)
    (hidle_dl :
      c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val ∧
      (c.keep_alive_ms = seq.FAR → c.keep_alive_owed = conn.KeepAlive.No) ∧
      (c.idle = conn.Idle.Off →
        c.keep_alive_at = seq.FAR ∧ c.user_timeout_at = seq.FAR ∧ c.keep_alive_owed = conn.KeepAlive.No) ∧
      (c.idle = conn.Idle.On →
        c.keep_alive_at.val = keepAliveDeadline c ∧ c.user_timeout_at.val = userTimeoutDeadline c))
    (hut_val : c.user_timeout_at ≠ seq.FAR →
      c.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c.state ∧
      (c.send.una.val < c.send.max.val ∨ (c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val)))
    (hidle_pos : c.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c ∧ ∃ t_arm, t_arm ≤ c.now.val ∧ t_arm < c.timers.idle.val) :
    ∃ c' : conn.Conn B E,
      conn.Conn.apply_setting bR bM eR eM c setting = ok c' ∧
      SettingWf c c' setting ∧
      SettingReadsStep c c' setting := by
  obtain ⟨c', hset, hpres, hreads⟩ := apply_setting_spec bR bM eR eM c setting hiss_le
  refine ⟨c', hset, ?_, hreads⟩
  have hfar_val : seq.FAR.val = U64.max := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
  have hlis_of_wake : c.state = .Listen →
      c.timers.retransmit = seq.FAR ∧ c.timers.persist = seq.FAR ∧
      c.timers.time_wait = seq.FAR ∧ c.timers.ack = seq.FAR := by
    intro hlis
    have hw := hlis_wake hlis
    have hwv : c.timers.wake.val = U64.max := by rw [hw, hfar_val]
    rw [hwv] at hwake_eq
    have h1 : c.timers.retransmit.val ≤ U64.max := by scalar_tac
    have h2 : c.timers.ack.val ≤ U64.max := by scalar_tac
    have h3 : c.timers.time_wait.val ≤ U64.max := by scalar_tac
    have h4 : c.timers.persist.val ≤ U64.max := by scalar_tac
    have h5 : c.timers.idle.val ≤ U64.max := by scalar_tac
    exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega),
           UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩
  have hdl_of_eq_idle : ∀ c0 : conn.Conn B E,
      c0.state = c.state → c0.send = c.send → c0.rtt = c.rtt →
      c0.idle = c.idle → c0.keep_alive_ms = c.keep_alive_ms →
      c0.user_timeout_ms = c.user_timeout_ms → c0.keep_alive_owed = c.keep_alive_owed →
      c0.keep_alive_from = c.keep_alive_from → c0.keep_alive_at = c.keep_alive_at →
      c0.user_timeout_at = c.user_timeout_at → c0.last_heard = c.last_heard →
      c0.outstanding_since = c.outstanding_since → c0.probes_unanswered = c.probes_unanswered →
      c0.probe_answered = c.probe_answered → c0.timers = c.timers → c0.now = c.now →
      (c0.timers.idle.val = min c0.keep_alive_at.val c0.user_timeout_at.val ∧
       (c0.keep_alive_ms = seq.FAR → c0.keep_alive_owed = conn.KeepAlive.No) ∧
       (c0.idle = conn.Idle.Off →
         c0.keep_alive_at = seq.FAR ∧ c0.user_timeout_at = seq.FAR ∧ c0.keep_alive_owed = conn.KeepAlive.No) ∧
       (c0.idle = conn.Idle.On →
         c0.keep_alive_at.val = keepAliveDeadline c0 ∧ c0.user_timeout_at.val = userTimeoutDeadline c0)) ∧
      (c0.user_timeout_at ≠ seq.FAR →
        c0.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c0.state ∧
        (c0.send.una.val < c0.send.max.val ∨ (c0.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c0.probes_unanswered.val))) ∧
      (c0.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive c0 ∧ ∃ t_arm, t_arm ≤ c0.now.val ∧ t_arm < c0.timers.idle.val) := by
    intro c0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
    have hka_d : keepAliveDeadline c0 = keepAliveDeadline c := by
      unfold keepAliveDeadline; rw [h1, h2, h3, h5, h7, h8, h13]
    have hut_d : userTimeoutDeadline c0 = userTimeoutDeadline c := by
      unfold userTimeoutDeadline; rw [h1, h2, h3, h5, h6, h8, h11, h12, h13, h14]
    have hie : IdleEligibleOrUserTimeoutActive c0 ↔ IdleEligibleOrUserTimeoutActive c := by
      unfold IdleEligibleOrUserTimeoutActive; rw [h1, h2, h4, h5, h6, h7, h9, h10, h13, h14]
    refine ⟨⟨by rw [h15, h9, h10]; exact hidle_dl.1,
             by rw [h5, h7]; exact hidle_dl.2.1,
             by rw [h4, h9, h10, h7]; exact hidle_dl.2.2.1,
             fun hon => by rw [h9, h10, hka_d, hut_d]; exact hidle_dl.2.2.2 (h4 ▸ hon)⟩,
            fun hne => by rw [h6, h1, h2, h5, h13]; exact hut_val (h10 ▸ hne),
            fun hne => by
              obtain ⟨he, ta, hta, hlt⟩ := hidle_pos (h15 ▸ hne)
              exact ⟨hie.mpr he, ta, by rw [h16]; exact hta, by rw [h15]; exact hlt⟩⟩
  cases setting with
  | Nagle on =>
    unfold conn.Conn.apply_setting at hset; dsimp only at hset
    unfold user.Conn.set_nagle at hset
    cases on with
    | true =>
      simp only [↓reduceIte, bind_ok] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hset
      unfold user.Conn.release_nagle at hset
      have hfin_nag : ∀ (st : conn.State) (hst : c.state = st) (ow ch : Bool),
          c' = { c with incarnation.state := st, owes := ow, changed := ch, settings.nagle := .Off } →
          SettingWf c c' (.Nagle false) := by
        intro st hst ow ch hceq
        subst hceq
        have hdl := hdl_of_eq_idle { c with incarnation.state := st, owes := ow, changed := ch, settings.nagle := .Off }
          hst.symm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
          (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
          (fun hft => hout_sync (hst.symm ▸ hft)), fun _ h => h,
          ⟨by simpa [coldTx, hst] using hcms.1, by simpa [coldRx, hst] using hcms.2⟩,
          hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, (fun h => hlis_wake (hst.symm ▸ h)),
          (fun hft => htimes (hst.symm ▸ hft)),
          hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
          (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
      cases hst : c.state <;> (
        simp only [hst, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte] at hset
        try (split at hset)
        all_goals exact hfin_nag _ hst _ _ (ok_inj hset).symm)
  | R2Ms ms =>
    have eq : c' = { c with settings.r2_ms := ms } := (ok_inj hset).symm
    subst c'
    have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
      (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
      hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
      hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
      (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | R1Ms ms =>
    unfold conn.Conn.apply_setting at hset; dsimp only at hset
    obtain rfl := ok_inj hset
    have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
      (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
      hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
      hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
      (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | UserTimeoutMs ms =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    unfold alive.Conn.set_user_timeout at hset
    obtain ⟨c1, hc1, h1_st, h1_now, h1_snd, h1_ret, h1_ka, _, h1_ad, h1_ch, h1_nag, h1_cc, h1_rep,
        h1_tos, h1_hl, h1_ecn, h1_ot, h1_hrx, h1_lrx, h1_karn, h1_pa, h1_tim, h1_cms, h1_kow, h1_ple, h1_clear,
        h1_lh, h1_kaf, h1_os, h1_tm, h1_cfg, h1_sc⟩ :=
      start_keeping_wf bR bM eR eM c hcms hidle_dl.2.1 huna_le htimes hout_sync
    rw [hc1, bind_ok] at hset
    let p : U64 × U64 :=
      if c1.user_timeout_ms = seq.FAR then
        (c1.now, if c1.send.max > c1.send.una then c1.retrans.una_since else c1.now)
      else (c1.last_heard, c1.outstanding_since)
    have hp : (if c1.settings.user_timeout_ms = seq.FAR then
        (do
          let (outstanding, retrans) ←
            if c1.incarnation.send.max > c1.incarnation.send.una then
              ok (c1.incarnation.retrans.una_since, c1.incarnation.retrans)
            else ok (c1.now, c1.incarnation.retrans)
          ok { c1.incarnation with
            last_heard := c1.now
            outstanding_since := outstanding
            retrans := retrans })
        else ok c1.incarnation) =
        ok { c1.incarnation with last_heard := p.1, outstanding_since := p.2 } := by
      dsimp only [p, conn.Conn.user_timeout_ms, conn.Conn.send, conn.Conn.retrans,
        conn.Conn.last_heard, conn.Conn.outstanding_since]
      by_cases disabled : c1.settings.user_timeout_ms = seq.FAR
      · by_cases outstanding : c1.incarnation.send.max > c1.incarnation.send.una <;>
          simp [disabled, outstanding, bind_ok, uncurry_apply_pair]
      · simp [disabled]
    have hp_le : HasFourTuple c1.state → p.1.val ≤ c1.now.val ∧ p.2.val ≤ c1.now.val := by
      intro hft; dsimp only [p]
      by_cases huf : c1.user_timeout_ms = seq.FAR
      · simp only [huf, ↓reduceIte]
        by_cases hgt : c1.send.max > c1.send.una
        · simp only [hgt, ↓reduceIte]; exact ⟨Nat.le_refl _, by rw [h1_ret, h1_now]; exact huna_le (h1_st ▸ hft)⟩
        · simp only [hgt, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · simp only [huf, ↓reduceIte]; exact ⟨(h1_tm hft).2.2, (h1_tm hft).2.1⟩
    have hp_lh : p.1 = c.now ∨ (c.idle = conn.Idle.On ∧ p.1 = c.last_heard) := by
      dsimp only [p]
      by_cases huf : c1.user_timeout_ms = seq.FAR
      · simp only [huf, ↓reduceIte]; exact Or.inl h1_now
      · simp only [huf, ↓reduceIte]; exact h1_lh
    have hp_os : HasFourTuple c1.state → c1.send.una.val < c1.send.max.val → p.2 = c1.retrans.una_since := by
      intro hft hlt; dsimp only [p]
      by_cases huf : c1.user_timeout_ms = seq.FAR
      · have hgt : c1.send.max > c1.send.una := hlt
        simp only [huf, hgt, ↓reduceIte]
      · simp only [huf, ↓reduceIte]; exact h1_os hft hlt
    rw [hp, bind_ok] at hset
    obtain ⟨i2, hi2, hi2_far, hi2_fin⟩ := clamp_idle_ms_spec ms
    simp only [hi2, bind_ok] at hset
    have hi2_fin' : ms ≠ seq.FAR → i2.val = tcpClampIdleMs ms.val := fun h => by
      rw [hi2_fin h]; unfold tcpClampIdleMs; split_ifs <;> omega
    have hi2_wf : i2 = seq.FAR ∨ (1 ≤ i2.val ∧ i2.val ≤ seq.FAR.val / 4) := by
      by_cases hf : ms = seq.FAR
      · exact Or.inl (hi2_far hf)
      · right
        have hv := hi2_fin hf
        have hmax : U64.max = 18446744073709551615 := U64.max_eq
        rw [hv, hfar_val, hmax]
        split_ifs <;> omega
    have hi2_far_iff : i2 = seq.FAR ↔ ms = seq.FAR := by
      constructor
      · intro hif; by_contra hne
        have hv := hi2_fin' hne
        have hlt : tcpClampIdleMs ms.val < seq.FAR.val := by
          unfold tcpClampIdleMs; rw [hfar_val]
          have hmax : U64.max = 18446744073709551615 := U64.max_eq
          rw [hmax]
          split_ifs <;> omega
        have : i2.val = seq.FAR.val := congrArg UScalar.val hif
        omega
      · exact hi2_far
    have hfinish : ∀ (ow1 : Bool),
        Aeneas.Std.bind (alive.Conn.settle_idle bR bM eR eM
          { c1 with
            owes := ow1
            settings.user_timeout_ms := i2
            incarnation.last_heard := p.1
            incarnation.outstanding_since := p.2 })
          (fun self2 => alive.Conn.arm_idle bR bM eR eM self2) = ok c' →
        SettingWf c c' (.UserTimeoutMs ms) := by
      intro ow1 hrest
      let c2 : conn.Conn B E :=
        { c1 with
          owes := ow1
          settings.user_timeout_ms := i2
          incarnation.last_heard := p.1
          incarnation.outstanding_since := p.2 }
      obtain ⟨idl, hsidl, hidl_iff⟩ := settle_idle_wf bR bM eR eM c2
      rw [hsidl, bind_ok] at hrest
      have hc2_tm : HasFourTuple c1.state →
          c1.keep_alive_from.val ≤ c1.now.val ∧ p.2.val ≤ c1.now.val ∧ p.1.val ≤ c1.now.val :=
        fun hft => ⟨(h1_tm hft).1, (hp_le hft).2, (hp_le hft).1⟩
      obtain ⟨ka, ut, idle1, w, harm, hmin, hw, hcl, hkow', hoff', hka_dl, hut_dl, hut_v, hpos⟩ :=
        arm_idle_full_spec bR bM eR eM
          { c2 with incarnation.idle := idl } (by simpa [c2, h1_ka] using hka_ms) hi2_wf hidl_iff
          (by simpa [c2] using h1_kow) (by intro hft; rw [h1_snd]; exact hiss_le (h1_st ▸ hft)) hc2_tm
      rw [harm] at hrest
      obtain rfl := ok_inj hrest
      refine ⟨hpres, by simpa [c2] using congrArg conn.Reports.urgent_remaining h1_rep,
        by simpa [c2] using congrArg conn.RetransLimits.probe_since h1_ret,
        by simpa [c2] using h1_hrx, by simpa [c2] using h1_lrx,
        by simpa [c2] using congrArg conn.EcnState.ece_owed h1_ecn,
        by simpa [c2] using congrArg conn.EcnState.cwr_owed h1_ecn,
        by simpa [c2] using congrArg conn.EcnState.reduced_until h1_ecn,
        by simpa [c2] using congrArg conn.EcnState.timer_hold h1_ecn,
        by simpa [c2] using h1_karn, by simpa [c2] using h1_pa, h1_ple, h1_clear,
        (fun _ => hp_lh), (fun _ => h1_kaf), (fun hft hlt _ => hp_os hft hlt),
        (fun _ h => by simpa [c2, h1_cfg] using h),
        h1_cms, by simpa [c2, h1_ad] using hack_le, by simpa [c2, h1_ch, h1_cfg] using hchal_le,
        by simpa [c2, h1_ka] using hka_ms, hi2_wf, hidl_iff, ?_, hc2_tm,
        ⟨hmin, hkow', hoff', fun _ => ⟨hka_dl, hut_dl⟩⟩, hut_v, hpos,
        by simpa [c2] using h1_nag, by simpa [c2] using congrArg conn.Settings.algorithm h1_cfg,
        by simpa [c2] using congrArg conn.Settings.r2_ms h1_cfg,
        (fun ms' h => by cases h; dsimp only [c2]; exact ⟨hi2_far_iff, hi2_fin'⟩),
        (fun h => False.elim (h ms rfl)),
        (fun _ h => by cases h), (fun _ => h1_ka),
        by simpa [c2] using congrArg conn.Settings.reports h1_cfg,
        by simpa [c2] using h1_tos, by simpa [c2] using h1_hl,
        fun _ => ⟨by simp [c2, TcpLayerUser.connSynTimestampOffer, h1_cfg, h1_sc], by simpa [c2] using congrArg conn.EcnState.enabled h1_ecn⟩⟩
      intro hlis
      have hlis_c : c.state = .Listen := h1_st ▸ hlis
      obtain ⟨h1, h2, h3, h4⟩ := hlis_of_wake hlis_c
      have hi_far : idle1 = seq.FAR := (hcl (Or.inr hlis)).2.2
      apply UScalar.eq_of_val_eq
      dsimp only
      rw [hw, h1_tim, h1, h2, h3, h4, hi_far]
      simp
    cases hst1 : c1.incarnation.state <;>
      simp only [hst1, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hset <;>
      rw [← hst1] at hset <;> exact hfinish _ hset
  | KeepAliveMs ms =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    unfold alive.Conn.set_keep_alive at hset
    obtain ⟨c1, hc1, h1_st, h1_now, h1_snd, h1_ret, _, h1_ut, h1_ad, h1_ch, h1_nag, h1_cc, h1_rep,
        h1_tos, h1_hl, h1_ecn, h1_ot, h1_hrx, h1_lrx, h1_karn, h1_pa, h1_tim, h1_cms, _, h1_ple, _,
        h1_lh, h1_kaf, h1_os, h1_tm, h1_cfg, h1_sc⟩ :=
      start_keeping_wf bR bM eR eM c hcms hidle_dl.2.1 huna_le htimes hout_sync
    rw [hc1, bind_ok] at hset
    let p : U8 × U64 :=
      (if c1.keep_alive_ms = seq.FAR ∨ ms = seq.FAR then 0#u8 else c1.probes_unanswered,
       if c1.keep_alive_ms = seq.FAR then c1.now else c1.keep_alive_from)
    have hkf_le : HasFourTuple c1.state → p.2.val ≤ c1.now.val := by
      intro hft
      dsimp only [p]; split
      · exact Nat.le_refl _
      · exact (h1_tm hft).1
    have hkf_ple : p.1.val ≤ c.probes_unanswered.val := by
      dsimp only [p]; split
      · exact Nat.zero_le _
      · exact h1_ple
    have hkf_kaf : p.2 = c.now ∨ (c.idle = conn.Idle.On ∧ p.2 = c.keep_alive_from) := by
      dsimp only [p]; split
      · exact Or.inl h1_now
      · exact h1_kaf
    obtain ⟨i1, hi1, hi1_far, hi1_fin⟩ := clamp_idle_ms_spec ms
    simp only [hi1, bind_ok] at hset
    have hi1_fin' : ms ≠ seq.FAR → i1.val = tcpClampIdleMs ms.val := fun h => by
      rw [hi1_fin h]; unfold tcpClampIdleMs; split_ifs <;> omega
    have hi1_wf : i1 = seq.FAR ∨ (1 ≤ i1.val ∧ i1.val ≤ seq.FAR.val / 4) := by
      by_cases hf : ms = seq.FAR
      · exact Or.inl (hi1_far hf)
      · right
        have hv := hi1_fin hf
        have hmax : U64.max = 18446744073709551615 := U64.max_eq
        rw [hv, hfar_val, hmax]
        split_ifs <;> omega
    have hi1_far_iff : i1 = seq.FAR ↔ ms = seq.FAR := by
      constructor
      · intro hif; by_contra hne
        have hv := hi1_fin' hne
        have hlt : tcpClampIdleMs ms.val < seq.FAR.val := by
          unfold tcpClampIdleMs; rw [hfar_val]
          have hmax : U64.max = 18446744073709551615 := U64.max_eq
          rw [hmax]
          split_ifs <;> omega
        have : i1.val = seq.FAR.val := congrArg UScalar.val hif
        omega
      · exact hi1_far
    have hfinish : ∀ (ow1 : Bool),
        Aeneas.Std.bind (alive.Conn.settle_idle bR bM eR eM
          { c1 with
            owes := ow1, settings.keep_alive_ms := i1,
            incarnation := { c1.incarnation with
              keep_alive_owed := .No, probes_unanswered := p.1, keep_alive_from := p.2 } })
          (fun self2 => alive.Conn.arm_idle bR bM eR eM self2) = ok c' →
        SettingWf c c' (.KeepAliveMs ms) := by
      intro ow1 hrest
      let c2 : conn.Conn B E :=
        { c1 with
            owes := ow1, settings.keep_alive_ms := i1,
            incarnation := { c1.incarnation with
              keep_alive_owed := .No, probes_unanswered := p.1, keep_alive_from := p.2 } }
      obtain ⟨idl, hsidl, hidl_iff⟩ := settle_idle_wf bR bM eR eM c2
      rw [hsidl, bind_ok] at hrest
      have hc2_tm : HasFourTuple c1.state →
          p.2.val ≤ c1.now.val ∧ c1.outstanding_since.val ≤ c1.now.val ∧ c1.last_heard.val ≤ c1.now.val :=
        fun hft => ⟨hkf_le hft, (h1_tm hft).2.1, (h1_tm hft).2.2⟩
      obtain ⟨ka, ut, idle1, w, harm, hmin, hw, hcl, hkow', hoff', hka_dl, hut_dl, hut_v, hpos⟩ :=
        arm_idle_full_spec bR bM eR eM
          { c2 with incarnation.idle := idl } hi1_wf (by simpa [c2, h1_ut] using hut_ms) hidl_iff
          (fun _ => rfl) (by intro hft; rw [h1_snd]; exact hiss_le (h1_st ▸ hft)) hc2_tm
      rw [harm] at hrest
      obtain rfl := ok_inj hrest
      refine ⟨hpres, by simpa [c2] using congrArg conn.Reports.urgent_remaining h1_rep,
        by simpa [c2] using congrArg conn.RetransLimits.probe_since h1_ret,
        by simpa [c2] using h1_hrx, by simpa [c2] using h1_lrx,
        by simpa [c2] using congrArg conn.EcnState.ece_owed h1_ecn,
        by simpa [c2] using congrArg conn.EcnState.cwr_owed h1_ecn,
        by simpa [c2] using congrArg conn.EcnState.reduced_until h1_ecn,
        by simpa [c2] using congrArg conn.EcnState.timer_hold h1_ecn,
        by simpa [c2] using h1_karn, by simpa [c2] using h1_pa, hkf_ple, (fun _ => rfl),
        (fun _ => h1_lh), (fun _ => hkf_kaf), (fun hft hlt _ => h1_os hft hlt),
        (fun _ h => by simpa [c2, h1_cfg] using h),
        h1_cms, by simpa [c2, h1_ad] using hack_le, by simpa [c2, h1_ch, h1_cfg] using hchal_le,
        hi1_wf, by simpa [c2, h1_ut] using hut_ms, hidl_iff, ?_, hc2_tm,
        ⟨hmin, hkow', hoff', fun _ => ⟨hka_dl, hut_dl⟩⟩, hut_v, hpos,
        by simpa [c2] using h1_nag, by simpa [c2] using congrArg conn.Settings.algorithm h1_cfg,
        by simpa [c2] using congrArg conn.Settings.r2_ms h1_cfg,
        (fun _ h => by cases h), (fun _ => h1_ut),
        (fun ms' h => by cases h; dsimp only [c2]; exact ⟨hi1_far_iff, hi1_fin'⟩),
        (fun h => False.elim (h ms rfl)),
        by simpa [c2] using congrArg conn.Settings.reports h1_cfg,
        by simpa [c2] using h1_tos, by simpa [c2] using h1_hl,
        fun _ => ⟨by simp [c2, TcpLayerUser.connSynTimestampOffer, h1_cfg, h1_sc], by simpa [c2] using congrArg conn.EcnState.enabled h1_ecn⟩⟩
      intro hlis
      have hlis_c : c.state = .Listen := h1_st ▸ hlis
      obtain ⟨h1, h2, h3, h4⟩ := hlis_of_wake hlis_c
      have hi_far : idle1 = seq.FAR := (hcl (Or.inr hlis)).2.2
      apply UScalar.eq_of_val_eq
      dsimp only
      rw [hw, h1_tim, h1, h2, h3, h4, hi_far]
      simp
    by_cases oldOff : c1.settings.keep_alive_ms = seq.FAR <;>
      by_cases newOff : ms = seq.FAR
    all_goals
      have clamp := hi1
      try rw [newOff] at clamp
      cases hst1 : c1.incarnation.state <;>
        simp only [oldOff, newOff, hst1, bind_ok, uncurry_apply_pair, Bool.false_eq_true,
          ↓reduceIte, clamp] at hset <;> rw [← hst1] at hset <;>
        exact hfinish _ (by
          simpa only [p, conn.Conn.keep_alive_ms, conn.Conn.probes_unanswered,
            conn.Conn.keep_alive_from, oldOff, newOff, true_or, false_or, or_true, or_false,
            ↓reduceIte] using hset)
  | Reports on =>
    unfold conn.Conn.apply_setting at hset; dsimp only at hset
    unfold conn.Conn.set_reports at hset
    cases hrep : c.settings.reports with
    | Off =>
      cases on with
      | true =>
        simp only [hrep, Bool.and_true, ↓reduceIte, bind_ok] at hset
        obtain rfl := ok_inj hset
        have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
          (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
          hout_sync, (fun h _ => False.elim (Bool.false_ne_true h)),
          ⟨hcms.1, fun hrx => hcms.2 (by
            cases h1 : c.retrans.r1_advised
            · simpa [coldRx, h1] using hrx
            · simp [coldRx, h1])⟩,
          hack_le, hchal_le,
          hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl,
          (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl,
          fun _ => ⟨rfl, rfl⟩⟩
      | false =>
        simp only [hrep, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok] at hset
        obtain rfl := ok_inj hset
        have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
          (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
          hout_sync, (fun _ h => by cases h), hcms, hack_le, hchal_le,
          hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl,
          (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl,
          fun _ => ⟨rfl, rfl⟩⟩
    | On =>
      cases on <;> (
        simp only [hrep, Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at hset
        obtain rfl := ok_inj hset
        have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
          (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
          hout_sync, (fun _ _ => hrep), hcms, hack_le, hchal_le,
          hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl,
          (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl,
          fun _ => ⟨rfl, rfl⟩⟩)
  | Tos v =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    unfold conn.Conn.set_tos at hset
    simp only [lift, bind_ok] at hset
    obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM { c with settings.tos := v &&& 252#u8 }
    have hsound := refresh_cold_mask_sound bR bM eR eM { c with settings.tos := v &&& 252#u8 } m hm
    rw [hm] at hset
    obtain rfl := ok_inj hset
    have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
      (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
      hout_sync, fun _ h => h, hsound, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
      hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
      (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | HopLimit hl =>
    cases hl with
    | Default =>
      unfold conn.Conn.apply_setting at hset
      dsimp only at hset
      unfold conn.Conn.set_hop_limit at hset
      obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM { c with settings.hop_limit := none }
      have hsound := refresh_cold_mask_sound bR bM eR eM { c with settings.hop_limit := none } m hm
      simp only [hm, bind_ok] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hsound, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    | Set v =>
      unfold conn.Conn.apply_setting at hset
      dsimp only at hset
      unfold conn.Conn.set_hop_limit at hset
      by_cases hv : v = 0#u8
      · simp only [hv, ↓reduceIte, bind_ok] at hset
        obtain rfl := ok_inj hset
        have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
          (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
          hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
          hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
          (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, by simp [hv], fun _ => ⟨rfl, rfl⟩⟩
      · simp only [hv, ↓reduceIte] at hset
        obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM { c with settings.hop_limit := some v }
        have hsound := refresh_cold_mask_sound bR bM eR eM { c with settings.hop_limit := some v } m hm
        simp only [hm, bind_ok] at hset
        obtain rfl := ok_inj hset
        have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
          (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
          hout_sync, fun _ h => h, hsound, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
          hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
          (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, by simp [hv], fun _ => ⟨rfl, rfl⟩⟩
  | Timestamps on =>
    have run : conn.Conn.set_timestamps bR bM eR eM c on = ok c' := hset
    have wireOffer : TcpLayerUser.connSynOfferUnsettled c' = true →
        TcpLayerUser.connSynTimestampOffer c' = TcpLayerUser.connSynTimestampOffer c := by
      intro hopen
      have hcross := congrArg conn.SendCold.crossing hpres.send_cold
      change c'.send_cold.crossing = c.send_cold.crossing at hcross
      have hbefore : TcpLayerUser.connSynOfferUnsettled c = true := by
        rw [TcpLayerUser.connSynOfferUnsettled_iff, ← hpres.state, ← hpres.send, ← hcross,
          ← TcpLayerUser.connSynOfferUnsettled_iff]
        exact hopen
      have same := TcpLayerUser.set_timestamps_preserves_unsettled_syn_offer bR bM eR eM c c' on
        hbefore run
      simpa only [TcpLayerUser.syn_timestamp_offer_readback, ok.injEq] using same
    rw [TcpLayerUser.set_timestamps_readback] at run
    obtain rfl := ok_inj run
    have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
      (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
      hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
      hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
      (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun hopen => ⟨wireOffer hopen, rfl⟩⟩
  | Ecn on =>
    let offer : conn.Ecn := if on then .On else .Off
    let requested := { c with settings.offer_ecn := offer }
    let wire := { requested with incarnation.ecn.enabled := offer }
    let updateWire : Bool := match c.incarnation.state with
      | .Closed | .Listen => true
      | .SynSent => decide (c.incarnation.send.max = c.incarnation.send.iss)
      | _ => false
    have readback : conn.Conn.apply_setting bR bM eR eM c (.Ecn on) =
        if updateWire = true then conn.Conn.refresh_cold_mask bR bM eR eM wire else ok requested :=
      apply_setting_ecn_readback bR bM eR eM c on
    by_cases hu : updateWire = true
    · rw [readback, ite_eq_left hu] at hset
      obtain ⟨mask, run, _⟩ := refresh_cold_mask_spec bR bM eR eM wire
      rw [run] at hset
      obtain rfl := ok_inj hset
      have sound := refresh_cold_mask_sound bR bM eR eM _ mask run
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, sound, hack_le, hchal_le,
        hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun hopen => by
          have hopen' : TcpLayerUser.connSynOfferUnsettled c = true := hopen
          rcases (TcpLayerUser.connSynOfferUnsettled_iff c).mp hopen' with ⟨hs, sent⟩ | ⟨hs, _⟩
          · have state : c.incarnation.state = .SynSent := hs
            have same : c.incarnation.send.max = c.incarnation.send.iss := by
              simpa only [updateWire, state, decide_eq_true_eq] using hu
            have hlt : c.incarnation.send.iss < c.incarnation.send.max := sent
            rw [same] at hlt
            exact (lt_irrefl _ hlt).elim
          · have state : c.incarnation.state = .SynReceived := hs
            simp [updateWire, state] at hu⟩
    · rw [readback, ite_eq_right hu] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | AckDelayMs ms =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    by_cases hgt : ms > 200#u64
    · simp only [hgt, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      have h200 : (200#u64 : U64).val ≤ 200 := by decide
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, h200, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    · simp only [hgt, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, by scalar_tac, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | Cubic on =>
    rw [apply_setting_cubic_readback bR bM eR eM c on] at hset
    dsimp only at hset
    cases on <;> (
      obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM _
      have hsound := refresh_cold_mask_sound bR bM eR eM _ m hm
      rw [hm] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hsound, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩)
  | ChallengeAckLimit limit =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    unfold conn.Conn.set_challenge_ack_limit at hset
    by_cases hgt : c.challenge.count > limit
    · simp only [hgt, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, hack_le, Nat.le_refl _, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    · simp only [hgt, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, hack_le, by scalar_tac, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | ChallengeAckIntervalMs ms =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    unfold conn.Conn.set_challenge_ack_interval at hset
    split at hset <;> (
      obtain rfl := ok_inj hset
      have hdl := hdl_of_eq_idle _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨hpres, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, id,
        (fun hon => Or.inr ⟨hon, rfl⟩), (fun hon => Or.inr ⟨hon, rfl⟩),
        hout_sync, fun _ h => h, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes,
        hdl.1, hdl.2.1, hdl.2.2, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl),
        (fun _ h => by cases h), (fun _ => rfl), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩)

/-! ## Shared `TcpTopRel` stepper for updating one live slot with `SettingPreserves` -/

/-- The 9 mutable per-connection settings conjuncts of `RowMatchesInc.settings_sync`. -/
def SettingsMatch {Bf Rn : Type} (tr : List (Entry Msg)) (row : conn.Conn Bf Rn) : Prop :=
  nagleOn tcpEndpointConfig tr = (match row.nagle with | .On => true | .Off => false) ∧
  cubicOn tr = (match row.settings.algorithm with | .Cubic => true | .Reno => false) ∧
  r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr) =
    (if row.settings.r2_ms = seq.FAR then none else some (.timeoutsAndElapsed 4 row.settings.r2_ms.val)) ∧
  userTimeoutNow tr = (if row.user_timeout_ms = seq.FAR then none else some row.user_timeout_ms.val) ∧
  (keepAliveNow tcpEndpointConfig tr).1 = (row.keep_alive_ms != seq.FAR) ∧
  (row.keep_alive_ms ≠ seq.FAR → (keepAliveNow tcpEndpointConfig tr).2 = row.keep_alive_ms.val) ∧
  reportsOn tcpEndpointConfig tr = (match row.settings.reports with | .On => true | .Off => false) ∧
  diffservNow tcpEndpointConfig tr = row.tos.val / 4 ∧
  ttlNow tcpEndpointConfig tr = (match row.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val)

private theorem reopenBody_latest_settings {Bf Rn : Type}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {inc inc' prev : Inc Msg} {saved : conn.Incarnation} {settings : conn.Settings}
    {prevMax : U64} {ends : conn.Ends} {stored now : Nat} {row' : conn.Conn Bf Rn}
    (body : TcpLayerTopTimersTickSlot.ReopenBody config key inc prev
      saved settings prevMax ends stored now)
    (pair : inc'.pair = inc.pair)
    (matched : SettingsMatch (entries inc'.log) row')
    (keepAlive : row'.keep_alive_ms = seq.FAR ∨
      (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (userTimeout : row'.user_timeout_ms = seq.FAR ∨
      (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4)) :
    TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev
      saved row'.settings prevMax ends stored now := by
  unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
  dsimp only at body ⊢
  rw [pair]
  repeat (refine ⟨body.1, ?_⟩; replace body := body.2)
  obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl⟩ := matched
  refine ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl, ?_⟩
  replace body := body.2.2.2.2.2.2.2.2.2
  repeat (refine ⟨body.1, ?_⟩; replace body := body.2)
  exact ⟨keepAlive, userTimeout, body.2.2⟩

private theorem setting_observations_snoc {M : Type} (cfg : EndpointConfig)
    (tr : List (Entry M)) (t : Nat) (call : UserCall)
    (other : match call with
      | .setTimestampOffer _ | .setEcnOffer _ | .setAckDelay _
      | .setChallengeLimit _ | .setChallengeInterval _ => True
      | _ => False) :
    let next := tr ++ [.user t call]
    nagleOn cfg next = nagleOn cfg tr ∧ cubicOn next = cubicOn tr ∧
    r2Now cfg next = r2Now cfg tr ∧ userTimeoutNow next = userTimeoutNow tr ∧
    keepAliveNow cfg next = keepAliveNow cfg tr ∧ reportsOn cfg next = reportsOn cfg tr ∧
    diffservNow cfg next = diffservNow cfg tr ∧ ttlNow cfg next = ttlNow cfg tr := by
  cases call <;> try contradiction
  all_goals
    simp [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
      ttlNow, lastCall]

/-- Shared per-row invariant preservation bundle for `STATUS` and `Set`. -/
structure RowStepOk {Bf Rn : Type} (row row' : conn.Conn Bf Rn) (t : Nat) : Prop where
  preserves       : SettingPreserves { row with now := row'.now } row'
  reports_urg_rem : row'.reports.urgent_remaining = row.reports.urgent_remaining
  retrans_probe   : row'.retrans.probe_since = row.retrans.probe_since
  has_rx_ack      : row'.has_rx_ack_window = row.has_rx_ack_window
  last_rx_ack     : row'.last_rx_ack_window = row.last_rx_ack_window
  ecn_ece         : row'.ecn.ece_owed = row.ecn.ece_owed
  ecn_cwr         : row'.ecn.cwr_owed = row.ecn.cwr_owed
  ecn_red         : row'.ecn.reduced_until = row.ecn.reduced_until
  ecn_th          : row'.ecn.timer_hold = row.ecn.timer_hold
  karn_eq         : row'.karn = row.karn
  probe_ans_eq    : row'.probe_answered = row.probe_answered
  probes_le       : row'.probes_unanswered.val ≤ row.probes_unanswered.val
  probe_clear     : row.keep_alive_owed = .No → row'.keep_alive_owed = .No
  last_heard_ok   : row'.idle = conn.Idle.On → t ≤ row'.last_heard.val ∨ (row.idle = conn.Idle.On ∧ row'.last_heard = row.last_heard)
  ka_from_ok      : row'.idle = conn.Idle.On → t ≤ row'.keep_alive_from.val ∨ (row.idle = conn.Idle.On ∧ row'.keep_alive_from = row.keep_alive_from)
  out_sync        : HasFourTuple row'.state → row'.send.una.val < row'.send.max.val → row'.idle = conn.Idle.On →
    row'.outstanding_since = row'.retrans.una_since
  r1_adv_reports  : row'.retrans.r1_advised = true → row'.settings.reports = conn.ReportSwitch.On →
    row.settings.reports = conn.ReportSwitch.On
  cold_mask_sound : ColdMaskSound row'
  ack_delay_le    : row'.ack_delay_ms.val ≤ 200
  challenge_le    : row'.challenge.count.val ≤ row'.settings.challenge_limit.val
  keep_alive_ms   : row'.keep_alive_ms = seq.FAR ∨ (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4)
  user_timeout_ms : row'.user_timeout_ms = seq.FAR ∨ (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4)
  idle_off_iff    : row'.idle = conn.Idle.Off ↔ (row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR)
  listen_wake     : row'.state = .Listen → row'.timers.wake = seq.FAR
  idle_times_le   : HasFourTuple row'.state →
    row'.keep_alive_from.val ≤ row'.now.val ∧ row'.outstanding_since.val ≤ row'.now.val ∧ row'.last_heard.val ≤ row'.now.val
  idle_deadlines  :
    row'.timers.idle.val = min row'.keep_alive_at.val row'.user_timeout_at.val ∧
    (row'.keep_alive_ms = seq.FAR → row'.keep_alive_owed = conn.KeepAlive.No) ∧
    (row'.idle = conn.Idle.Off →
      row'.keep_alive_at = seq.FAR ∧ row'.user_timeout_at = seq.FAR ∧ row'.keep_alive_owed = conn.KeepAlive.No) ∧
    (row'.idle = conn.Idle.On →
      row'.keep_alive_at.val = keepAliveDeadline row' ∧ row'.user_timeout_at.val = userTimeoutDeadline row')
  ut_valid        : row'.user_timeout_at ≠ seq.FAR →
    row'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple row'.state ∧
    (row'.send.una.val < row'.send.max.val ∨ (row'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.probes_unanswered.val))
  idle_pos_elig   : row'.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row' ∧ ∃ t_arm, t_arm ≤ row'.now.val ∧ t_arm < row'.timers.idle.val
  syn_opts_ok     : TcpLayerUser.connSynOfferUnsettled row' = true →
    TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row ∧ row'.ecn.enabled = row.ecn.enabled
  retrans_r2_syn  : row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms

private theorem rowStepOk_of_settingWf {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {setting : fictionet_interface_streams.tcp.TcpSetting} {t : Nat}
    (hwf : SettingWf { row with now := row'.now } row' setting)
    (ht_le : t ≤ row'.now.val) :
    RowStepOk row row' t where
  preserves := hwf.preserves
  reports_urg_rem := hwf.reports_urg_rem
  retrans_probe := hwf.retrans_probe
  has_rx_ack := hwf.has_rx_ack
  last_rx_ack := hwf.last_rx_ack
  ecn_ece := hwf.ecn_ece
  ecn_cwr := hwf.ecn_cwr
  ecn_red := hwf.ecn_red
  ecn_th := hwf.ecn_th
  karn_eq := hwf.karn_eq
  probe_ans_eq := hwf.probe_ans_eq
  probes_le := hwf.probes_le
  probe_clear := hwf.probe_clear
  last_heard_ok := fun hon => (hwf.last_heard_eq hon).imp (fun heq => by rw [heq]; exact ht_le) id
  ka_from_ok := fun hon => (hwf.ka_from_eq hon).imp (fun heq => by rw [heq]; exact ht_le) id
  out_sync := hwf.out_sync
  r1_adv_reports := hwf.r1_adv_reports
  cold_mask_sound := hwf.cold_mask_sound
  ack_delay_le := hwf.ack_delay_le
  challenge_le := hwf.challenge_le
  keep_alive_ms := hwf.keep_alive_ms
  user_timeout_ms := hwf.user_timeout_ms
  idle_off_iff := hwf.idle_off_iff
  listen_wake := hwf.listen_wake
  idle_times_le := hwf.idle_times_le
  idle_deadlines := hwf.idle_deadlines
  ut_valid := hwf.ut_valid
  idle_pos_elig := hwf.idle_pos_elig
  syn_opts_ok := hwf.syn_opts_ok
  retrans_r2_syn := hwf.preserves.retrans_r2_syn

set_option maxHeartbeats 800000 in
/-- Step `TcpTopRel` when slot `i` (currently live, non-`Closed`, record `nm`) is
updated to `row'` preserving all structural fields (`RowStepOk`) and
appending `.host (.conn nm ⟨none, none, .entry (.user t uc)⟩)` (`Status` or one
of the RFC-visible `Set` calls). -/
theorem step_status_or_setting_conn {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (i : Usize) (row row' : conn.Conn Bf Rn) (uc : UserCall)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hslot : SlotSome mem s i row)
    (hne_cl : row.state ≠ .Closed)
    (hfields :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = eff)
    (hcnt_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow_eq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = i then ok (some row') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hstep : RowStepOk row row' ((tcpHostForm config.receive_bytes key).clock l now))
    (hnow_ge : row.now.val ≤ row'.now.val) (hnow_le : row'.now.val ≤ eff.val)
    (huc : IsStatusOrSetting uc)
    (hsettings_new : ∀ (tr : List (Entry Msg)),
      SettingsMatch tr row →
      SettingsMatch (tr ++ [.user ((tcpHostForm config.receive_bytes key).clock l now) uc]) row')
    (hreads_new : ∀ (tr : List (Entry Msg)),
      SettingsReads tr row →
      SettingsReads (tr ++ [.user ((tcpHostForm config.receive_bytes key).clock l now) uc]) row')
    (hbelow : tookBelow tcpReading h xs = [])
    (habove : tookAbove tcpReading h xs = [.call (slotRecordId i row) uc.toAsk])
    (hup : List.Forall₂ tcpReading.up (ups xs) (HostEv.conn (Message := Msg) (slotRecordId i row)
      ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes key).clock l now) uc)⟩).up)
    (hdown : downs xs = []) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .host (.conn (slotRecordId i row) ⟨none, none, .entry (.user t uc)⟩)
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let nm := slotRecordId i row
  let tg : Tagged Msg := ⟨none, none, .entry (.user t uc)⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  have hpres := hstep.preserves
  have htw_far : row'.tw_at_far = row.tw_at_far := hpres.tw_at_far
  have hnc_uc : uc ≠ .close := ne_close_of_isStatusOrSetting huc
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_rep, hf_adv, hf_dm, hf_da, hf_clk⟩ := hfields
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right now.val (r.latest l)
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now rfl
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by
    rw [toHostLog_append]; rfl
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl hle_lat
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> simp [owedFrom, HostCalls.owedStep, noDeferredReply, ev, he]
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> simp [pendingReportsFrom, HostCalls.reportsStep, ev]
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hwf_i := hrows.slot_wf i row hslot
  have hinc_ex : ∃ inc, (cs nm).getLast? = some inc ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc ∧ row.generation.val > 0 := by
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen => exact (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst).2
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [HasFourTuple, hst]) with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, hlast, hm, hgp⟩
      exact ⟨inc, hlast, hm, hgp⟩
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ := hinc_ex
  have hcs_split : ∃ init, cs nm = init ++ [inc] := by
    cases hcs : cs nm with
    | nil => rw [hcs] at hinc_last; cases hinc_last
    | cons a rest =>
      rw [hcs] at hinc_last
      have hne : a :: rest ≠ [] := by simp
      have hlast : (a :: rest).getLast hne = inc := by
        rw [List.getLast?_eq_getLast_of_ne_nil hne] at hinc_last
        exact Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, by rw [← hlast, List.dropLast_append_getLast hne]⟩
  obtain ⟨init, hcs_nm⟩ := hcs_split
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.user t uc)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hinc'_entries : entries inc'.log = entries inc.log ++ [.user t uc] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = entries (inc.carried ++ inc.own) ++ [.user t uc]
    rw [← List.append_assoc, entries_snoc_entry]
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_entries, proj_snoc_user _ _ _ hnc_uc]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hreads.1 nm hrm.in_names
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hinc_ok
  have htime_host : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb
    subst htb
    exact Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ e ∈ entries inc.log, e.time ≤ t :=
    mem_inc_entries_time_le hreads hrm.in_names hinc_mem (fun e he ta hta =>
      Nat.le_trans (hRel.clock_inv.host_time_le e he ta hta) (by rw [ht_eq_eff]; exact hclk_le))
  have hlive_uc : uc = .status → connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true := by
    intro _
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      exact connectionLive_of_listening inc.agreed (entries inc.log) inc.start.isReopened
        (hrm.listen_sync hst).2.1
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      exact (hrm.live_sync (by simp [HasFourTuple, hst])).1
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_and_noPending_snoc_status_or_setting
    (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t uc
    htrace hrm.no_pending_obl hent_le huc hlive_uc
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hev_ok x hx
      · trivial
    · show EndpointTraceUntimed _ _ _ _ _ inc.agreed (entries inc'.log) inc.start.isReopened
      rw [hinc'_entries]; exact htrace'
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1
    rw [hcs_nm] at h0
    exact incReopens_snoc_last_user init inc t uc hnc_uc h0
  have hnot_open : ∀ t0 la, tg.ev ≠ .entry (.user t0 (.openPassive la)) := by
    intro t0 la h; cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> cases h
  have hnot_act : ∀ t0 la b0 r0, tg.ev ≠ .entry (.user t0 (.openActive la b0 r0)) := by
    intro t0 la b0 r0 h; cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> cases h
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1
    rw [hcs_nm] at hfl
    simpa [totalOwn] using hfl
  have hstate_same : stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1)
      (awaitsAt nm (toHostLog l ++ [he])) = recordAt cs (toHostLog l) nm := by
    have haw : awaitsAt nm (toHostLog l ++ [he]) = awaitsAt nm (toHostLog l) :=
      awaitsAt_snoc_non_open nm (toHostLog l) tg (by cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl)
    rw [haw]
    unfold recordAt stateOf
    rw [hcs_nm]
    have hge_init : totalOwn init ≤ (subLog nm (toHostLog l)).length := by
      rw [htot, totalOwn_append]; omega
    rw [current_append_right init [inc'] (by simp) (by omega),
        current_append_right init [inc] (by simp) hge_init]
    have hsub_eq : (subLog nm (toHostLog l)).length - totalOwn init = inc.own.length := by
      rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    have hsub1 : (subLog nm (toHostLog l)).length + 1 - totalOwn init = inc.own.length + 1 := by omega
    simp only [current, hsub_eq, hsub1, inc', List.take_length]
    have htake1 : (inc.own ++ [Ev.entry (.user t uc)]).take (inc.own.length + 1) = inc.own ++ [Ev.entry (.user t uc)] := by
      rw [List.take_of_length_le (by simp)]
    rw [htake1]
    have hp1 : proj (entries (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)]))) = proj (entries (inc.carried ++ inc.own)) := by
      rw [← List.append_assoc, proj_entries_snoc_user _ _ _ hnc_uc]
    have hl1 : listens (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)])) = listens (inc.carried ++ inc.own) := by
      rw [← List.append_assoc, listens_snoc_status_or_setting _ t uc huc]
    have ha1 : activeOpen (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)])) = activeOpen (inc.carried ++ inc.own) := by
      rw [← List.append_assoc, activeOpen_snoc_status_or_setting _ t uc huc]
    simp [hp1, hl1, ha1]
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [hthl]
    exact hostReads_snoc_existing_conn hreads nm tg init inc hrm.in_names hcs_nm
      (fun hend => by rw [hinc'_proto] at hend; exact False.elim (by rw [hrm.not_ended] at hend; cases hend))
      hreop' (by cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;>
        simp [TagOk, Fits, OpensOk, Ev.addressed, Ev.ends, Ev.openCall, tg]) hinc'_ok
      (by simp [EvOk, tg]) hnot_open htime_host
      (fun nm' p hne hp => by
        rw [hstate_same] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p (Ne.symm hne)
        simpa using hu (by simpa using hp))
      (fun t0 la b0 r0 _ hy => False.elim (hnot_act t0 la b0 r0 hy))
  have hAllow' : r.Allowed (l ++ [ev]) := by
    obtain ⟨_, hq, hp, _, hicmp, _⟩ := hRel.kept.allowed
    refine ⟨⟨cs', hreads'⟩, by rwa [howed_eq], by rwa [hrep_eq], hnd', ?_, ?_⟩
    · exact unmatchedIcmpOk_append hicmp (by
        intro x hx ti error
        rw [List.mem_singleton] at hx
        subst x
        exact fun eq => nomatch eq)
    · exact TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨hAllow', ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append, hbelow]
      simp [ev, he, tg, CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append, habove]
      simp [ev, he, tg, nm, CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by simpa [ev, CallsEv.up] using hup)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append, hdown]
      exact forall₂_append hRel.kept.down (by simp [ev, he, tg, CallsEv.down, HostEv.down, Tagged.down, TcpProtoSpec.Ev.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (i = j ∧ row' = rj) ∨ (j ≠ i ∧ SlotSome mem s j rj) := by
    intro j rj
    constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hji, ↓reduceIte] at hr; exact Or.inr ⟨hji, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, hi, _⟩ := hslot
        exact ⟨n, hcnt_eq.trans hn, hi, by rw [hrow_eq i]; simp⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_id_eq : slotRecordId i row' = nm := by simp [slotRecordId, nm, hpres.generation]
  have hnames_eq : names (toHostLog (l ++ [ev])) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n; rw [hnames_eq, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim id (fun heq => heq ▸ hrm.in_names), Or.inl⟩
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ [ev])) = awaitsAt n (toHostLog l) := by
    intro n; rw [hthl]
    by_cases hnn : n = nm
    · subst hnn; exact awaitsAt_snoc_non_open nm (toHostLog l) tg (by cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl)
    · exact awaitsAt_snoc_ne (Ne.symm hnn) (toHostLog l) tg
  -- `RowMatchesInc` for the updated row `(row', inc')`
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' := by as_aux_lemma =>
    have hst_eq : row'.state = row.state := hpres.state
    have hset_old : SettingsMatch (entries inc.log) row := by
      obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl, _⟩ := hrm.settings_sync
      exact ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl⟩
    have hset_sync := hsettings_new (entries inc.log) hset_old
    refine
      { in_names := (hnames_iff nm).mpr hrm.in_names
        crossing_offers := by
          rw [hinc'_proto]
          exact crossingOffers_of_same hrm.crossing_offers hst_eq (by rw [hpres.agreed])
            rfl rfl rfl rfl rfl
        not_ended := by rw [hinc'_proto]; exact hrm.not_ended
        not_awaiting_rst := by rw [hinc'_proto]; exact hrm.not_awaiting_rst
        not_pending_abort := by rw [hinc'_proto]; exact hrm.not_pending_abort
        no_abort_call := by
          rw [hinc'_entries, List.any_append]
          have hu_na : (Entry.user t uc : Entry Msg).abortCall = false := by
            cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl
          simp [hrm.no_abort_call, hu_na]
        no_owed_rst := by rw [hinc'_proto]; exact hrm.no_owed_rst
        no_pending_obl := by rw [hinc'_entries]; exact hno'
        sent_le_now := fun t0 ht0 => by
          rw [hinc'_proto, hrm.sent_le_now t0 (Nat.le_trans hnow_ge ht0), hrm.sent_le_now row'.now.val hnow_ge]
        pair_eq := fun hft => by rw [hpres.ends]; exact hrm.pair_eq (hst_eq ▸ hft)
        phase_eq := by rw [hinc'_proto, hrm.phase_eq]; simp [rowPhase, hst_eq, hpres.send]
        listening_eq := by rw [hinc'_entries, listening_snoc_status_or_setting _ t uc huc, hrm.listening_eq, hst_eq]
        listen_sync := fun hlis => by
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrm.listen_sync (hst_eq ▸ hlis)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = true
            rw [← List.append_assoc, listens_snoc_status_or_setting _ t uc huc]; exact h1
          · rw [hinc'_entries, listening_snoc_status_or_setting _ t uc huc]; exact h2
          · rw [hinc'_proto]; exact h3
          · rw [haw_eq, hpres.bound, hpres.ends]; exact h4
          · intro e he0
            rw [hinc'_entries, List.mem_append, List.mem_singleton] at he0
            rcases he0 with hold | rfl
            · rw [hpres.bound]; exact h5 e hold
            · cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> trivial
          · intro x hx
            rw [hthl, subLog_snoc_eq] at hx
            have hle_own : inc.own.length ≤ (subLog nm (toHostLog l)).length := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
            have hlen_eq : (subLog nm (toHostLog l) ++ [tg]).length - inc'.own.length =
                (subLog nm (toHostLog l)).length - inc.own.length := by
              simp [inc']
            rw [hlen_eq, List.drop_append_of_le_length (by omega), List.mem_append, List.mem_singleton] at hx
            rcases hx with hold | rfl
            · exact h6 x hold
            · rfl
        syn_sent_syns := fun hss s0 hs0 => by
          by_cases hmx : row'.send.max = row'.send.iss
          · have hnil := (hrm.unsent_syn_no_syns (by rw [← hst_eq, hss]; trivial) (by rw [← hpres.send, hmx])).1
            rw [hinc'_proto, hnil] at hs0; cases hs0
          · have beforeWf := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              (by simp [HasFourTuple, ← hst_eq, hss])
            have ordered : row'.send.iss.val ≤ row'.send.max.val := by
              rw [hpres.send]
              exact Nat.le_trans beforeWf.2.1 (Nat.le_trans beforeWf.2.2.1 beforeWf.2.2.2.1)
            have sent : row'.send.iss < row'.send.max := by
              change row'.send.iss.val < row'.send.max.val
              have unequal : row'.send.iss.val ≠ row'.send.max.val :=
                fun equal => hmx (UScalar.eq_of_val_eq equal.symm)
              omega
            obtain ⟨hot, hecn⟩ := hstep.syn_opts_ok
              ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inl ⟨hss, sent⟩))
            rw [hpres.agreed, hot, hecn, hpres.recv_buffer]
            exact hrm.syn_sent_syns (hst_eq ▸ hss) s0 (by rwa [← hinc'_proto])
        syn_recv_passive := fun hsr => by
          rw [hinc'_proto, hpres.opened, hpres.reopen]
          exact hrm.syn_recv_passive (hst_eq ▸ hsr)
        syn_recv_reopened := fun hsr hre => by
          rw [hpres.reopen]; exact hrm.syn_recv_reopened (hst_eq ▸ hsr) hre
        syn_recv_not_resumed := fun hsr => hrm.syn_recv_not_resumed (hst_eq ▸ hsr)
        syn_recv_crossing_offer := by
          rw [hinc'_proto]
          have hcross := congrArg conn.SendCold.crossing hpres.send_cold
          change row'.send_cold.crossing = row.send_cold.crossing at hcross
          intro hsr hcr
          have hoff := (hstep.syn_opts_ok
            ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inr ⟨hsr, hcr⟩))).1
          exact TcpLayerTopInv.synRecvCrossingOffer_of_same hrm.syn_recv_crossing_offer hst_eq hcross
            hoff rfl hsr hcr
        syn_recv_listen_carried := fun hsr hop hftw => by
          have hsr0 : row.state = .SynReceived := hst_eq ▸ hsr
          obtain ⟨h1, h2, h3, h4, haw, h5, h6⟩ :=
            hrm.syn_recv_listen_carried hsr0 (hpres.opened ▸ hop) (hpres.reopen ▸ hftw)
          have haw' : awaitsAt nm (toHostLog (l ++ [ev])) =
              some ⟨boundToAddr row'.bound, UInt16.ofNat row'.ends.local_port.val, none⟩ := by
            rw [haw_eq, hpres.bound, hpres.ends]; exact haw
          have hloc_back : ∀ (net0 : Network), (∀ a, boundToAddr row'.bound = some a → net0.localAddress = a) →
              ∀ a, boundToAddr row.bound = some a → net0.localAddress = a := by
            intro net0 hloc a ha; exact hloc a (by rw [hpres.bound]; exact ha)
          have hne_start : phase inc.agreed (proj (entries inc.log)) ≠ .start := by
            change phase inc.agreed inc.proto ≠ .start
            rw [hrm.phase_eq]; simp [rowPhase, hsr0]
          have hinc'_log_eq : inc'.log = inc.log ++ [.entry (.user t uc)] := by
            simp [Conn.log, inc', List.append_assoc]
          have hlc_eq : listenCarried inc'.agreed inc'.log =
              if isListenerSetting uc then listenCarried inc.agreed inc.log ++ [.entry (.user t uc)]
              else listenCarried inc.agreed inc.log := by
            change listenCarried inc.agreed inc'.log = _
            rw [hinc'_log_eq]
            exact listenCarried_snoc_user_of_ne_start inc.agreed inc.log t uc hnc_uc hne_start
          dsimp only
          cases hls : isListenerSetting uc with
          | false =>
            simp only [hls, Bool.false_eq_true, ↓reduceIte] at hlc_eq
            rw [hlc_eq]
            exact ⟨h1, h2, h3, h4, haw', fun e he => by rw [hpres.bound]; exact h5 e he,
              fun Secret cfgOf secret net0 a0 timestamps hv0 hloc => h6 Secret cfgOf secret net0 a0 timestamps hv0 (hloc_back net0 hloc)⟩
          | true =>
            simp only [hls, ↓reduceIte] at hlc_eq
            rw [hlc_eq]
            have hne_stat : uc ≠ .status := fun h => by rw [h] at hls; cases hls
            refine ⟨h1,
              by rw [listens_snoc_status_or_setting _ t uc huc]; exact h2,
              by rw [entries_snoc_entry, listening_snoc_status_or_setting _ t uc huc]; exact h3,
              by rw [proj_entries_snoc_user _ t uc hnc_uc]; exact h4,
              haw',
              fun e he => by
                rw [entries_snoc_entry, List.mem_append, List.mem_singleton] at he
                rcases he with hold | rfl
                · rw [hpres.bound]; exact h5 e hold
                · cases uc <;> simp [isListenerSetting] at hls <;> trivial,
              fun Secret cfgOf secret net0 a0 timestamps hv0 hloc => by
                obtain ⟨het0, hno0⟩ := h6 Secret cfgOf secret net0 a0 timestamps hv0 (hloc_back net0 hloc)
                rw [entries_snoc_entry]
                exact endpointTraceUntimed_and_noPending_snoc_status_or_setting
                  cfgOf secret net0 0 tcpEndpointConfig a0 (entries (listenCarried inc.agreed inc.log)) false t uc
                  het0 hno0
                  (fun e he => hent_le e (mem_entries_listenCarried inc.agreed inc.log e he))
                  huc (fun h => absurd h hne_stat)⟩
        agreed_scaling_sync := fun hft hns => by
          rw [hinc'_proto, hpres.agreed]
          exact hrm.agreed_scaling_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        agreed_sack_sync := fun hft hns htw => by
          rw [hinc'_proto, hpres.agreed]
          exact hrm.agreed_sack_sync (hst_eq ▸ hft) (hst_eq ▸ hns) (hst_eq ▸ htw)
        repair_sack_sync := fun hft => by
          rw [hpres.congestion, hpres.agreed]
          exact hrm.repair_sack_sync (hst_eq ▸ hft)
        live_sync := fun hft => by
          obtain ⟨h1, h2⟩ := hrm.live_sync (hst_eq ▸ hft)
          refine ⟨?_, fun hss => ?_⟩
          · rw [hinc'_entries, connectionLive_snoc_status_or_setting _ _ _ t uc huc]; exact h1
          · show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = false
            rw [← List.append_assoc, listens_snoc_status_or_setting _ t uc huc]; exact h2 (hst_eq ▸ hss)
        state_sync := fun hft => by
          rw [hinc'_proto, hst_eq]; exact hrm.state_sync (hst_eq ▸ hft)
        fin_called_iff := fun hft => by
          rw [hinc'_entries, any_closeCall_snoc_status_or_setting _ t uc huc, hpres.send]
          exact hrm.fin_called_iff (hst_eq ▸ hft)
        fin_in_closing := fun hcl => by
          rw [hpres.send]; exact hrm.fin_in_closing (hst_eq ▸ hcl)
        fin_sent_iff := fun hft => by
          rw [hinc'_proto, hpres.send]; exact hrm.fin_sent_iff (hst_eq ▸ hft)
        snd_sync := fun hft hlt => by
          rw [hinc'_proto, hpres.send, hst_eq, hpres.recv]; exact hrm.snd_sync (hst_eq ▸ hft) (hpres.send ▸ hlt)
        unsent_syn_no_syns := fun hft heq => by
          rw [hinc'_proto, hpres.send, hpres.recv]
          exact hrm.unsent_syn_no_syns (hst_eq ▸ hft) (hpres.send ▸ heq)
        rcv_sync := fun hft hns => by
          rw [hinc'_proto]
          simpa only [keptPeerFin, hpres.recv, hpres.recv_cold, hpres.early] using
            hrm.rcv_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        rx_ack_window_sync := fun hft => by
          rw [hinc'_proto, hstep.has_rx_ack, hstep.last_rx_ack]; exact hrm.rx_ack_window_sync (hst_eq ▸ hft)
        rx_urgent_sync := fun hft hns hrf => by
          rw [hinc'_proto, hinc'_entries, receivedStream_snoc_status_or_setting _ t uc huc, hpres.recv, hpres.recv_cold]
          exact hrm.rx_urgent_sync (hst_eq ▸ hft) (hst_eq ▸ hns) (hpres.recv ▸ hrf)
        early_above_next := fun hft => by
          rw [hpres.recv, hpres.early]; exact hrm.early_above_next (hst_eq ▸ hft)
        kept_fin_backed := fun hft => by
          simpa only [keptPeerFin, hpres.recv, hpres.recv_cold, hpres.early] using
            hrm.kept_fin_backed (hst_eq ▸ hft)
        rx_urgent_floor := fun hft hns hrf => by
          rw [hinc'_proto, hinc'_entries, receivedStream_snoc_status_or_setting _ t uc huc, hpres.recv, hpres.recv_cold]
          exact hrm.rx_urgent_floor (hst_eq ▸ hft) (hst_eq ▸ hns) (hpres.recv ▸ hrf)
        agreed_sync := fun hft hns => by
          rw [hpres.agreed, hpres.ends, hinc'_proto]; exact hrm.agreed_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        our_syns_ws := by rw [hinc'_proto]; exact hrm.our_syns_ws
        ts_sync := fun hft hst_on => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrm.ts_sync (hst_eq ▸ hft) (hpres.agreed ▸ hst_on)
          refine ⟨by rw [hinc'_proto, hst_eq]; exact h1,
            by rw [send_cold_fields hpres]; exact h2,
            by rw [send_cold_fields hpres]; exact Nat.le_trans h3 hnow_ge,
            by rw [hinc'_proto]; exact h4,
            by rw [hinc'_proto, send_cold_fields hpres]; exact h5,
            by rw [hinc'_proto, send_cold_fields hpres]; exact h6,
            fun tc htc => ?_⟩
          rw [hinc'_proto] at htc
          obtain ⟨t1, t2, t3, t4, t5, t6⟩ := h7 tc htc
          refine ⟨by rw [hpres.ts_recent]; exact t1, by rw [hpres.last_ack_sent]; exact t2,
            by rw [hpres.recv_cold]; exact t3,
            fun hvf => by
              have preserved : row'.recv_cold = row.recv_cold := hpres.recv_cold
              rw [preserved]
              exact Nat.le_trans (t4 hvf) (Nat.sub_le_sub_right hnow_ge _),
            by rw [hpres.last_ack_sent, hpres.recv]; exact t5,
            by rw [hpres.last_ack_sent, hpres.recv]; exact t6⟩
        settings_sync := by
          rw [hinc'_entries]
          exact ⟨hset_sync.1, hset_sync.2.1, hset_sync.2.2.1,
            hset_sync.2.2.2.1,
            hset_sync.2.2.2.2.1, hset_sync.2.2.2.2.2.1, hset_sync.2.2.2.2.2.2.1,
            hset_sync.2.2.2.2.2.2.2.1, hset_sync.2.2.2.2.2.2.2.2,
            by rw [openedPassively_snoc_status_or_setting _ t uc huc, hpres.opened]
               exact hrm.settings_sync.2.2.2.2.2.2.2.2.2⟩
        cubic_sync := fun four notTimeWait active => by
          obtain ⟨epoch, algorithm⟩ := hpres.active_cubic active
          rw [epoch] at active
          rw [show inc'.agreed = inc.agreed from rfl, hinc'_proto, hinc'_entries,
            cubicCaBounds_snoc_quiet _ _ (.user t uc)
              (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq),
            epoch, algorithm, hpres.congestion, hpres.send]
          exact hrm.cubic_sync (hst_eq ▸ four) (hst_eq ▸ notTimeWait) active
        cong_sync := fun hft hest => by
          rw [hinc'_proto] at hest
          have before := hrm.cong_sync (hst_eq ▸ hft) hest
          unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at before ⊢
          obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := before
          have hrep : rowRepairHistory row' inc' :=
            rowRepairHistory_append [Entry.user t uc] c14 hinc'_entries rfl
              (le_of_eq (by rw [hpres.congestion])) (le_of_eq (by rw [hpres.congestion]))
              (Or.inl (by rw [hpres.congestion]))
              (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hst_eq]; exact id)
              (fun j x m hj => by cases j <;> simp at hj)
              (fun j t' cv pc hj => by cases j <;> simp at hj)
          rw [hinc'_entries, hinc'_proto]
          refine ⟨by rw [congestionNow_snoc_user, hpres.congestion]; exact c1,
            by rw [hpres.agreed, hpres.congestion]; exact c2,
            by rw [hpres.congestion, hpres.ends, hpres.agreed]; exact c3,
            by rw [dupAcks_snoc_user, hpres.congestion]; exact c4,
            by rw [dupAcks_snoc_user, hpres.congestion]; exact c5,
            by rw [inRecovery_snoc_user, lossEpisode_snoc_user, hpres.congestion]; exact c6,
            by rw [inRecovery_snoc_user, lossEpisode_snoc_user]; exact c7,
            ?_, by rw [rtoRecoveryPoint_snoc_user, hpres.send, hpres.congestion]; exact c9,
            by rw [hstep.has_rx_ack]; exact c10,
            by rw [hstep.last_rx_ack]; exact c11,
            by rw [lossEpisode_snoc_user, send_cold_fields hpres, hpres.send]; exact c12, ?_, hrep⟩
          · intro ep hep
            rw [lossEpisode_snoc_user] at hep
            obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
            rw [hpres.send, hpres.congestion, send_cold_fields hpres]
            exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.user t uc])
              (fun e he s n => by rw [List.mem_singleton.mp he]; intro h; cases h)
              e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
          · intro tr idx s0 n0 hidx hget hss y hy1 hy2 hocc caSum
            dsimp only [tr] at hidx hget hss
            have hlt_old : idx < (entries inc.log).length := lt_of_getElem?_snoc_ne hget (by simp)
            rw [getElem?_snoc_lt hlt_old] at hget
            rw [take_snoc_le _ _ (Nat.le_of_lt hlt_old)] at hss
            rw [hpres.send] at hy1 hy2
            have h13 := c13 idx s0 n0 hlt_old hget hss y hy1 hy2 hocc
            have hca_eq : caSum =
                (((List.range (entries inc.log).length).filter
                    (fun k => idx < k ∧ k ≤ (entries inc.log).length - 1)).map
                  fun k => match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
                    | some (Entry.congestion _ c), some pc =>
                      if cubicOn ((entries inc.log).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                         caGrowth inc.agreed ((entries inc.log).take k) = true
                      then c.cwnd - pc.cwnd else 0
                    | _, _ => 0).sum := by
              dsimp only [caSum, tr, inc']
              rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
                  List.map_append, List.sum_append]
              have hcond_last : decide (idx < (entries inc.log).length ∧
                  (entries inc.log).length ≤ (entries inc.log).length + 1 - 1) = true := by simp; omega
              have hget_last : (entries inc.log ++ [Entry.user t uc])[(entries inc.log).length]? =
                  some (Entry.user t uc) := by simp
              simp only [List.filter_cons, hcond_last, ↓reduceIte, List.filter_nil, List.map_cons,
                List.map_nil, hget_last, List.sum_cons, List.sum_nil, Nat.add_zero]
              have hfeq : (List.range (entries inc.log).length).filter
                    (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length + 1 - 1)) =
                  (List.range (entries inc.log).length).filter
                    (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length - 1)) := by
                apply List.filter_congr; intro k hk
                have hklt := List.mem_range.mp hk
                simp only [decide_eq_decide]; omega
              rw [hfeq]
              congr 1
              apply List.map_congr_left; intro k hk
              have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
              rw [getElem?_snoc_lt hklt, take_snoc_le _ _ (Nat.le_of_lt hklt)]
              cases (entries inc.log)[k]? with
              | none => rfl
              | some ek => cases ek <;> rfl
            rw [hca_eq, show maxSmssInRange tr idx (tr.length - 1) = maxSmssInRange (entries inc.log) idx ((entries inc.log).length - 1) from
              maxSmssInRange_snoc_user_pub _ _ _ idx hlt_old, hpres.congestion]
            exact h13
        ecn_sync := fun hft => by
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hrm.ecn_sync (hst_eq ▸ hft)
          rw [hinc'_proto, hinc'_entries, reducedThisWindow_snoc_user _ _ _ _ hnc_uc]
          refine ⟨by rw [hpres.agreed]; exact e1, by rw [hpres.agreed]; exact e2,
            by rw [hpres.agreed]; exact e3, by rw [hstep.ecn_ece]; exact e4,
            by rw [hstep.ecn_cwr]; exact e5, by rw [hstep.ecn_cwr]; exact e6,
            by rw [hpres.send, hstep.ecn_red]; exact e7,
            ?_,
            TcpLayerTopInv.reductionWindow_keep e10
              (by unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl)
              (sentNew_snoc_status_or_setting _ _ _ _) rfl (by rw [hpres.send])
              (by rw [hpres.send]) (by rw [hstep.ecn_red]) (by rw [hpres.send])
              (fun g => by rwa [hpres.agreed, hst_eq] at g) (by rw [hpres.send])⟩
          intro hntw
          dsimp only
          intro idx x m hget hact hece hmay hred c0 hc0 hcw hno_te
          have hlt_old : idx < (entries inc.log).length := lt_of_getElem?_snoc_ne hget (by simp)
          rw [getElem?_snoc_lt hlt_old] at hget
          rw [take_snoc_le _ _ (Nat.le_of_lt hlt_old)] at hmay hred hc0
          have hno_te0 : ∀ j, idx < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
              e'.ecnHoldExpiry? = none := fun j hj1 hj2 e' hgj =>
            hno_te j hj1 (by simp; omega) e' (by rw [getElem?_snoc_lt hj2]; exact hgj)
          have hres := e9 (hst_eq ▸ hntw) idx x m hget hact hece hmay hred c0 hc0 hcw hno_te0
          rw [hstep.ecn_th, hpres.timer_retx, rtoAtReaction_snoc_user _ _ _ _ _ idx hlt_old]
          exact hres
        owed_sync := fun hft r hr => by
          rw [hinc'_proto] at hr; rw [hpres.ack_owed, hpres.recv, hpres.send]
          exact hrm.owed_sync (hst_eq ▸ hft) r hr
        receive_mss_ok := fun hft => by rw [hpres.agreed]; exact hrm.receive_mss_ok (hst_eq ▸ hft)
        path_room := by rw [hinc'_proto]; exact hrm.path_room
        syn_unacked_no_text := fun hft huna hfw => by
          rw [hpres.send_buffer]
          exact hrm.syn_unacked_no_text (hst_eq ▸ hft) (hpres.send ▸ huna) (hst_eq ▸ hfw)
        syn_ack_peer_sync := fun hft hst huna => by
          rw [hinc'_proto, hpres.recv]
          exact hrm.syn_ack_peer_sync (hst_eq ▸ hft) (hst_eq ▸ hst) (hpres.send ▸ huna)
        ecn_setup_syn_ack := fun hft hecn huna => by
          rw [hinc'_proto]
          exact hrm.ecn_setup_syn_ack (hst_eq ▸ hft) (hpres.agreed ▸ hecn) (hpres.send ▸ huna)
        urgent_sync := fun hft => by
          rw [hinc'_entries, hinc'_proto, urgentEndOffset_snoc_status_or_setting _ t uc huc,
              send_cold_fields hpres, hpres.send]
          exact hrm.urgent_sync (hst_eq ▸ hft)
        alive_sync := fun hft => by
          obtain ⟨a1, a2, a3⟩ := hrm.alive_sync (hst_eq ▸ hft)
          rw [hinc'_proto]
          refine ⟨Nat.le_trans hstep.probes_le a1, fun hon => ?_,
            fun live => by rw [hpres.send, hstep.probe_ans_eq]; exact a3 (hst_eq ▸ live)⟩
          have hrxs_le : ∀ rx ∈ (rxs inc.proto).filter (fun r => r.d.action == .process), rx.t ≤ t := by
            intro rx hrx
            have hmem_ev : Event.received rx ∈ inc.proto := mem_rxs_event (List.mem_filter.mp hrx).1
            obtain ⟨e0, he0, he0_t⟩ := mem_proj_time (entries inc.log) (.received rx) hmem_ev
            have hle0 := hent_le e0 he0
            change e0.time = rx.t at he0_t; omega
          have hka_le : ∀ t0, lastKeepAliveTime inc.agreed inc.proto = some t0 → t0 ≤ t := by
            intro t0 ht0
            obtain ⟨x0, hx0, hxt⟩ := lastKeepAliveTime_mem ht0
            obtain ⟨e0, he0, he0_t⟩ := mem_proj_time (entries inc.log) (.sent x0) hx0
            have hle0 := hent_le e0 he0
            change e0.time = x0.t at he0_t; omega
          refine ⟨fun rx hrx => ?_, fun rx hrx => ?_, fun t0 ht0 => ?_⟩
          · rcases hstep.last_heard_ok hon with hle_t | ⟨hon0, heq_lh⟩
            · exact Nat.le_trans (hrxs_le rx hrx) hle_t
            · rw [heq_lh]; exact (a2 hon0).1 rx hrx
          · rcases hstep.ka_from_ok hon with hle_t | ⟨hon0, heq_kf⟩
            · exact Nat.le_trans (hrxs_le rx hrx) hle_t
            · rw [heq_kf]; exact (a2 hon0).2.1 rx hrx
          · rcases hstep.ka_from_ok hon with hle_t | ⟨hon0, heq_kf⟩
            · exact Nat.le_trans (hka_le t0 ht0) hle_t
            · rw [heq_kf]; exact (a2 hon0).2.2 t0 ht0
        ack_allowance_sync := fun hft hns => by
          rw [hinc'_proto, hpres.recv, hpres.ack_owed, hpres.agreed, hpres.recv_buffer]
          exact hrm.ack_allowance_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        ack_timer_unacked := fun hft hns hne => by
          have hack : row'.timers.ack = row.timers.ack := hpres.timer_ack
          have hrecv : row'.recv = row.recv := hpres.recv
          rw [hrecv]
          exact hrm.ack_timer_unacked (hst_eq ▸ hft) (hst_eq ▸ hns) (by rwa [hack] at hne)
        syn_probe_unanswered := fun hft huna => by
          rw [hstep.probe_ans_eq]
          rw [hpres.send] at huna
          exact hrm.syn_probe_unanswered (hst_eq ▸ hft) huna
        tw_una_max := fun htw => by
          rw [hpres.send]
          exact hrm.tw_una_max (by rw [← hst_eq]; exact htw)
        tw_probe_clear := fun htw => hstep.probe_clear (hrm.tw_probe_clear (hst_eq ▸ htw))
        tw_retransmit_clear := fun htw => by
          rw [hpres.timer_retx]; exact hrm.tw_retransmit_clear (hst_eq ▸ htw)
        settings_reads := by
          have next := hreads_new (entries inc.log) hrm.settings_reads
          rw [hinc'_entries]; exact next
        retrans_sync := fun hft hlt => by
          obtain ⟨r1, r2, r3, r4⟩ := hrm.retrans_sync (hst_eq ▸ hft) (hpres.send ▸ hlt)
          have hft0 : HasFourTuple row.state := hst_eq ▸ hft
          have hlt0 : row.send.una.val < row.send.max.val := hpres.send ▸ hlt
          have hgap0 : row.send.max.val - row.send.una.val ≤ 1073741826 :=
            (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0).2.2.2.2.2.1
          obtain ⟨hs_iss, hs_una, hs_nxt, _, _, _⟩ := hrm.snd_sync hft0 (by
            have := (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0).2.1; omega)
          have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true :=
            outstanding_una_of_snd_sync (by rw [hs_iss]; rfl) hs_una hs_nxt hlt0 (by omega)
          rw [hinc'_entries, hpres.send]
          refine ⟨by rw [stalledSince_snoc_user _ _ _ _ _ hnc_uc hout, hpres.retrans_una]; exact r1,
            fun hon => hstep.out_sync hft hlt hon,
            by
              rw [TcpLayerTopInv.rtoProbeSince_snoc_keep _ _ _ _ (by intro _ _ h; cases h)
                (by intro _ _ _ h; cases h) (by intro _ _ h; cases h)
                (probeTransmissions_snoc_user _ _ _ _ _ hnc_uc hout), hstep.retrans_probe]
              exact r3,
            fun hadv hrep_on => ?_⟩
          have hadv0 : row.retrans.r1_advised = true := hpres.retrans_r1_adv hadv
          have hrep_row' : row'.settings.reports = conn.ReportSwitch.On := by
            have := hset_sync.2.2.2.2.2.2.1
            rw [hrep_on] at this
            cases he : row'.settings.reports <;> simp [he] at this ⊢
          have hrep_row : row.settings.reports = conn.ReportSwitch.On := hstep.r1_adv_reports hadv hrep_row'
          have hrep0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
            rw [hrm.settings_sync.2.2.2.2.2.2.1, hrep_row]
          obtain ⟨k, tk, hss, hreach, hget⟩ := r4 hadv0 hrep0
          have hklt : k < (entries inc.log).length := hss.1
          dsimp only [inc']
          refine ⟨k, tk, sameStall_snoc_user hnc_uc hss,
            by rw [take_snoc_le _ _ (Nat.le_of_lt hklt)]; exact hreach,
            by rw [getElem?_snoc_lt hklt]; exact hget⟩
        rto_sync := fun hft => by
          rw [hinc'_entries, rtoAfter_snoc_user _ _ _ _ _ hnc_uc, hpres.rtt]
          exact hrm.rto_sync (hst_eq ▸ hft)
        retrans_timer_ge_lastSend := fun hft hne hlt t0 r0 hls => by
          rw [hinc'_entries, lastSend_snoc_user, hpres.send] at hls
          rw [hpres.timer_retx]
          exact hrm.retrans_timer_ge_lastSend (hst_eq ▸ hft) (hpres.timer_retx ▸ hne) (hpres.send ▸ hlt) t0 r0 hls
        last_send_rto := fun hft he y t0 r0 hout hls => by
          rw [hinc'_entries, lastSend_snoc_user] at hls
          rw [hinc'_entries, rtoAfter_snoc_user _ _ _ _ _ hnc_uc]
          rw [hinc'_proto] at he hout
          exact hrm.last_send_rto (hst_eq ▸ hft) he y t0 r0 hout hls
        karn_sync := fun hft => by
          obtain ⟨k1, k2⟩ := hrm.karn_sync (hst_eq ▸ hft)
          rw [hinc'_entries]
          refine ⟨fun hact => ?_, fun hoff hinact idx s0 n0 hidx hget hss honce y hy1 hy2 hocc => ?_⟩
          · obtain ⟨a1, a2, idx, s0, n0, hidx, hget, hst, hss, honce, hocc⟩ := k1 (hstep.karn_eq ▸ hact)
            refine ⟨by rw [hpres.send, hstep.karn_eq]; exact a1,
              by rw [hpres.send, hstep.karn_eq]; exact a2,
              idx, s0, n0, by simp; omega, by rw [getElem?_snoc_lt hidx]; exact hget,
              by rw [hstep.karn_eq]; exact hst,
              by rw [take_snoc_le _ _ (Nat.le_of_lt hidx)]; exact hss,
              fun k0 hk0 hne z0 n1 hget0 hss0 y0 hy0 => ?_,
              by rw [hstep.karn_eq]; exact hocc⟩
            have hk0_old : k0 < (entries inc.log).length := lt_of_getElem?_snoc_ne hget0 (by simp)
            rw [getElem?_snoc_lt hk0_old] at hget0
            rw [take_snoc_le _ _ (Nat.le_of_lt hk0_old)] at hss0
            intro hstand
            exact honce k0 hk0_old hne z0 n1 hget0 hss0 y0 hy0
              (fun l0 hl1 hl2 => by
                have h0 := hstand l0 hl1 hl2
                rwa [take_snoc_le _ _ (by omega)] at h0)
          · have hlt_old : idx < (entries inc.log).length := lt_of_getElem?_snoc_ne hget (by simp)
            rw [getElem?_snoc_lt hlt_old] at hget
            rw [take_snoc_le _ _ (Nat.le_of_lt hlt_old)] at hss
            have honce0 : sentOnce inc.agreed (entries inc.log) idx s0 := by
              intro k0 hk0 hne z0 n1 hget0 hss0 y0 hy0 hstand
              exact honce k0 (by simp; omega) hne z0 n1 (by rw [getElem?_snoc_lt hk0]; exact hget0)
                (by rw [take_snoc_le _ _ (Nat.le_of_lt hk0)]; exact hss0) y0 hy0
                (fun l0 hl1 hl2 => by
                  rw [take_snoc_le _ _ (by omega)]
                  exact hstand l0 hl1 hl2)
            rw [hpres.send] at hy1 hy2
            rcases k2 (hpres.agreed ▸ hoff) (hstep.karn_eq ▸ hinact) idx s0 n0 hlt_old hget hss honce0 y hy1 hy2 hocc with
              ⟨k, tk, r0, hik, hkl, hgk⟩ | ⟨k, ek, hik, hkl, hgk, hmatch⟩
            · exact Or.inl ⟨k, tk, r0, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hgk⟩
            · refine Or.inr ⟨k, ek, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hgk, ?_⟩
              cases ek <;> try exact hmatch
              simpa [take_snoc_le _ _ (Nat.le_of_lt hkl)] using hmatch
        sent_before := fun hft => by
          rw [hinc'_proto, textStart, hpres.send, hpres.send_buffer]; exact hrm.sent_before (hst_eq ▸ hft)
        written_eq := fun hft => by
          rw [hinc'_entries, written_snoc_status_or_setting _ t uc huc, sentNew_snoc_status_or_setting,
              textStart, hpres.send, hpres.send_buffer]
          exact hrm.written_eq (hst_eq ▸ hft)
        send_buf_bytes := fun hft => by
          rw [hinc'_entries, sendStream_snoc_status_or_setting _ t uc huc, textStart, hpres.send, hpres.send_buffer]
          exact hrm.send_buf_bytes (hst_eq ▸ hft)
        recv_buf_bytes := fun hft hns => by
          rw [hinc'_entries, receivedStream_snoc_status_or_setting _ t uc huc, hinc'_proto,
              hpres.recv, hpres.recv_cold, hpres.recv_buffer]
          exact hrm.recv_buf_bytes (hst_eq ▸ hft) (hst_eq ▸ hns)
        recv_early_bytes := fun hft hns => by
          rw [hinc'_proto, hpres.recv, hpres.recv_buffer, hpres.early]
          exact hrm.recv_early_bytes (hst_eq ▸ hft) (hst_eq ▸ hns) }
  -- `RowMatchesInc` transport for unchanged rows
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      listen_sync := fun hl => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hl
        exact ⟨h1, h2, h3, by rw [haw_eq]; exact h4, h5, by rw [hthl, subLog_snoc_ne (Ne.symm hne)]; exact h6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨h1, h2, h3, h4, by rw [haw_eq]; exact h5, h6, h7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hl
        exact ⟨h1, h2, h3, by rw [haw_eq] at h4; exact h4, h5, by rw [hthl, subLog_snoc_ne (Ne.symm hne)] at h6; exact h6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨h1, h2, h3, h4, by rw [haw_eq] at h5; exact h5, h6, h7⟩ }
  have hslot_ne_nm : ∀ j rj, j ≠ i → SlotSome mem s j rj → slotRecordId j rj ≠ nm := by
    intro j rj hji _ heq
    have hinj := tcpNameId_inj heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row hinj)
  have hrow'_pend : rowPendingReports row' = rowPendingReports row := by
    simp [rowPendingReports, hpres.reports_close, hpres.reports_urgent, hstep.reports_urg_rem, hpres.reports_icmp, hpres.reports_r1, hpres.reports_abandoned]
  have hclock' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) := by
    exact
      { key_eq := hf_k.trans hRel.clock_inv.key_eq
        non_decreasing := hnd'
        clock_eq := by rw [hf_clk, hlat_eq, ht_eq_eff]
        host_time_le := fun e he' ta hta => by
          rw [hthl, List.mem_append, List.mem_singleton] at he'
          rw [hf_clk]
          rcases he' with hm | rfl
          · exact Nat.le_trans (hRel.clock_inv.host_time_le e hm ta hta) hclk_le
          · simp only [he, tg, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
            rw [← hta, ht_eq_eff]
        owed_cap_pos := by rw [hf_o]; exact hRel.clock_inv.owed_cap_pos
        owed_cap_ok := by rw [hf_o]; exact hRel.clock_inv.owed_cap_ok
        owed_len_le := by rw [hf_o, hf_ol]; exact hRel.clock_inv.owed_len_le
        owed_start_lt := by rw [hf_o, hf_os]; exact hRel.clock_inv.owed_start_lt
        turn_bound := fun n hn hpos => by
          rw [hf_t]; exact hRel.clock_inv.turn_bound n (hcnt_eq.symm.trans hn) hpos
        deferred_clock := fun hne => by
          rw [hf_da, hf_clk]
          exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [← hf_dm])) hclk_le
        row_now_le := fun j rj hjs => by
          rw [hf_clk]
          rcases (hslot_cases j rj).mp hjs with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact hnow_le
          · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
        row_ecn_hold_clock := fun j rj hjs => by
          rw [hf_clk]
          rcases (hslot_cases j rj).mp hjs with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact (hRel.clock_inv.row_ecn_hold_clock i row hslot).of_frame hpres.state
              (fun h => hpres.ecn_hold.symm.trans h) hpres.timer_retx hclk_le
          · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ [ev]) j rj c0 →
      (i = j ∧ row' = rj ∧ inc' = c0) ∨
      (j ≠ i ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hrm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj⟩
    · rw [hslot_id_eq] at hlast
      simp only [cs', ↓reduceIte] at hlast
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hji hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hji, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hrm0⟩
  have hreopen_clean : ∀ n ∈ names (toHostLog (l ++ [ev])), ∀ c0 ∈ cs' n,
      ∀ y m, (c0.start = .reopened ∧
        c0.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro n hn c0 hc0 y m hcar
    rw [hnames_iff] at hn
    by_cases hnn : n = nm
    · subst hnn
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with hci | rfl
      · exact hrows.reopen_no_syn_data nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci) y m hcar
      · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
    · simp only [cs', hnn, ↓reduceIte] at hc0
      exact hrows.reopen_no_syn_data n hn c0 hc0 y m hcar
  have hlisten_clean : ∀ n ∈ names (toHostLog (l ++ [ev])), Uniq.AllListenStartClean (cs' n) := by
    intro n hn c0 hc0 hns
    rw [hnames_iff] at hn
    by_cases hnn : n = nm
    · subst hnn
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with hci | rfl
      · exact hrows.listen_start_clean nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci) hns
      · have hstart : nextStart inc'.toConn = nextStart inc.toConn := by
          have hp : inc'.toConn.proto = inc.toConn.proto := hinc'_proto
          unfold nextStart
          rw [hp]
        rw [Uniq.startPrefix_proj_protoRel (a₁ := inc'.agreed) (a₂ := inc.agreed)
          (l₁ := inc'.log) (l₂ := inc.log) (Or.inl hinc'_proto)]
        exact hrows.listen_start_clean nm hn inc hinc_mem (hstart ▸ hns)
    · simp only [cs', hnn, ↓reduceIte] at hc0
      exact hrows.listen_start_clean n hn c0 hc0 hns
  have hrows' : RowsInv mem laws config key s' cs' (l ++ [ev]) := by as_aux_lemma =>
    refine
      { count_ok := by
          obtain ⟨n, h1, h2⟩ := hrows.count_ok
          exact ⟨n, hcnt_eq.trans h1, h2⟩
        gen_mono := fun j rj g hsj hmem => by
          rw [hnames_iff] at hmem
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.generation]; exact hrows.gen_mono i row g hslot hmem
          · exact hrows.gen_mono j rj g hsj hmem
        cold_mask_sound := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact hstep.cold_mask_sound
          · exact hrows.cold_mask_sound j rj hsj
        live_no_reset := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.reset]; exact hrows.live_no_reset i row hslot (by rw [← hpres.state]; exact hne)
          · exact hrows.live_no_reset j rj hsj hne
        live_no_close_report := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.reports_close]; exact hrows.live_no_close_report i row hslot (by rw [← hpres.state]; exact hne)
          · exact hrows.live_no_close_report j rj hsj hne
        est_fin_none := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.state, hpres.send]; exact hrows.est_fin_none i row hslot
          · exact hrows.est_fin_none j rj hsj
        est_recv_fin := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.state, hpres.recv]; exact hrows.est_recv_fin i row hslot
          · exact hrows.est_recv_fin j rj hsj
        rx_shift_eq := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.recv_buffer]; exact hrows.rx_shift_eq i row hslot
          · exact hrows.rx_shift_eq j rj hsj
        retrans_limits_wf := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · have hwf_ret := hrows.retrans_limits_wf i row hslot
            exact hstep.retrans_r2_syn.trans hwf_ret
          · exact hrows.retrans_limits_wf j rj hsj
        syn_una_iss_sync := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.state, hpres.send]; exact hrows.syn_una_iss_sync i row hslot (hpres.state ▸ hft)
          · exact hrows.syn_una_iss_sync j rj hsj hft
        ts_offset_sync := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [send_cold_fields hpres, hpres.ends]; exact hrows.ts_offset_sync i row hslot (hpres.state ▸ hft)
          · exact hrows.ts_offset_sync j rj hsj hft
        receive_shift_sync := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.agreed, hpres.state]; exact hrows.receive_shift_sync i row hslot (hpres.state ▸ hft)
          · exact hrows.receive_shift_sync j rj hsj hft
        pre_sync_clean := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.state, hpres.send, hpres.recv, hpres.agreed, hpres.recv_buffer, hpres.early]; exact hrows.pre_sync_clean i row hslot
          · exact hrows.pre_sync_clean j rj hsj
        send_max_le_buf := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [textStart, hpres.send, hpres.send_buffer]; exact hrows.send_max_le_buf i row hslot (hpres.state ▸ hft)
          · exact hrows.send_max_le_buf j rj hsj hft
        reopen_no_syn_data := hreopen_clean
        all_syns_ws := fun n hn c0 hc0 hnc => by
          rw [hnames_iff] at hn
          by_cases hnn : n = nm
          · subst hnn
            simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hci | rfl
            · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci) hnc
            · rw [hinc'_proto] at hnc ⊢
              exact hrows.all_syns_ws nm hn inc hinc_mem hnc
          · simp only [cs', hnn, ↓reduceIte] at hc0
            exact hrows.all_syns_ws n hn c0 hc0 hnc
        listen_start_clean := hlisten_clean
        slot_wf := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj⟩
          · have hst_eq : row'.state = row.state := hpres.state
            have hwf_s : RingWf (bufLaw laws) row'.recv_buffer ∧ RingWf (bufLaw laws) row'.send_buffer := by
              rw [hpres.recv_buffer, hpres.send_buffer]; exact ⟨hwf_i.1, hwf_i.2.1⟩
            refine ⟨hwf_s.1, hwf_s.2,
              by rw [hpres.recv_buffer]; exact hwf_i.2.2.1,
              by rw [hpres.send_buffer]; exact hwf_i.2.2.2.1,
              by rw [hpres.early]; exact hwf_i.2.2.2.2.1,
              by rw [hpres.sacked]; exact hwf_i.2.2.2.2.2.1,
              by simp only [TcpLayerSackInv.SackBoardInv, hpres.sacked, hpres.send]; exact hwf_i.2.2.2.2.2.2.1,
              by rw [hpres.recv, hpres.recv_buffer, hpres.early]; exact hwf_i.2.2.2.2.2.2.2.1,
              hstep.ack_delay_le, hstep.challenge_le, hstep.keep_alive_ms, hstep.user_timeout_ms, hstep.idle_off_iff,
              fun hcl => absurd (hst_eq ▸ hcl) hne_cl,
              fun hlis => ⟨hstep.listen_wake hlis, inc',
                by rw [hslot_id_eq]; simp [cs'], by rw [hslot_id_eq]; exact hrm',
                by rw [hpres.generation]; exact hgen_pos⟩,
              fun hft => ?_⟩
            rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hst_eq ▸ hft) with
              ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
               a16, a17, a18, a19, a20, _, a22, _, _, a25, a26, a27, a28, a29, _⟩
            have htm := hstep.idle_times_le hft
            exact ⟨by rw [hpres.send]; exact a1, by rw [hpres.send]; exact a2,
              by rw [hpres.send]; exact a3, by rw [hpres.send]; exact a4,
              by rw [hpres.send]; exact a5, by rw [hpres.send]; exact a6,
              by rw [hpres.send]; exact a7, by rw [hpres.send]; exact a8,
              by rw [hpres.agreed]; exact a9, by rw [hpres.agreed]; exact a10,
              by rw [hpres.recv]; exact a11, by rw [hpres.recv]; exact a12,
              by rw [hpres.recv]; exact a13, by rw [hpres.recv]; exact a14,
              by rw [hpres.recv, hpres.agreed]; exact a15, by rw [hpres.recv]; exact a16,
              by rw [hpres.rtt_config]; exact a17, by rw [hpres.rtt]; exact a18,
              by rw [hpres.rtt]; exact a19, by rw [hpres.rtt]; exact a20,
              htm.1, by rw [hpres.retrans_una]; exact Nat.le_trans a22 hnow_ge, htm.2.1, htm.2.2,
              by simp only [TxChecksumAndMtuOk, hpres.ends, hpres.tx_base_sum, hpres.tx_max_len]; exact a25,
              by simp only [CongestionWf, hpres.congestion]; exact a26,
              by simp only [textStart, hpres.send, hpres.send_buffer]; exact a27,
              by rw [hpres.recv, hpres.recv_buffer]; exact a28,
              by rw [hstep.retrans_probe]; exact a29.imp id (fun hle => Nat.le_trans hle hnow_ge),
              inc', by rw [hslot_id_eq]; simp [cs'], by rw [hslot_id_eq]; exact hrm',
              by rw [hpres.generation]; exact hgen_pos⟩
          · have hwf_j := hrows.slot_wf j rj hsj
            have hne_id := hslot_ne_nm j rj hji hsj
            exact ⟨hwf_j.1, hwf_j.2.1, hwf_j.2.2.1, hwf_j.2.2.2.1, hwf_j.2.2.2.2.1, hwf_j.2.2.2.2.2.1,
              hwf_j.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.1,
              hwf_j.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.2.1,
              hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              fun hlis => by
                obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
                exact ⟨hw, c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩,
              fun hft => by
                rcases hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
                  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                   a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                  a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                  c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩⟩
        closed_inc_ended := fun n hn c0 hc0 hnot_own => by
          have hn' := hn
          rw [hnames_iff] at hn
          have hc0_old : c0 ∈ cs n := by
            by_cases hnn : n = nm
            · subst hnn
              simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hci | rfl
              · rw [hcs_nm]; exact List.mem_append_left _ hci
              · exfalso
                exact hnot_own ⟨i, row', (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                  by rw [hpres.state]; exact hne_cl, hslot_id_eq, hrm'⟩
            · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
          have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
            rintro ⟨j, rj, hsj, hne_j, hid, hrm_j⟩
            by_cases hji : j = i
            · subst j
              obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
              rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
              subst hid
              have hnm_self : slotRecordId i row = nm := rfl
              simp only [cs', hnm_self, ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hci | rfl
              · have hlink := hrec_nm.2.1
                rw [hcs_nm, List.map_append, List.map_singleton] at hlink
                have hend_init : ∀ (bef : Option (Conn Msg)) (xs : List (Conn Msg)) (z : Conn Msg),
                    Linked bef (xs ++ [z]) → ∀ a ∈ xs, ended a.proto = true := by
                  intro bef xs z hl
                  induction xs generalizing bef with
                  | nil => intro _ ha; cases ha
                  | cons u us ih =>
                    cases us with
                    | nil =>
                      simp only [List.cons_append, List.nil_append, Linked] at hl
                      intro a ha; rw [List.mem_singleton] at ha; subst ha; exact hl.1.1
                    | cons v vs =>
                      simp only [List.cons_append, Linked] at hl
                      intro a ha
                      rcases List.mem_cons.mp ha with rfl | hrest
                      · exact hl.1.1
                      · exact ih (some u) hl.2 a hrest
                have he := hend_init none (init.map Inc.toConn) inc.toConn hlink c0.toConn
                  (List.mem_map.mpr ⟨c0, hci, rfl⟩)
                exact absurd he (by simp [Inc.toConn, hrm_j.not_ended])
              · exact hnot_own ⟨i, row', (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                  by rw [hpres.state]; exact hne_cl, hslot_id_eq, hrm'⟩
            · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩),
                hne_j, hid, hrm_other _ _ _ (hid ▸ hslot_ne_nm j rj hji hsj) hrm_j⟩
          obtain ⟨he, hclosed, _⟩ := hrows.closed_inc_ended n hn c0 hc0_old hnot_own_old
          exact ⟨he, hclosed, TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv
            hclock' hreads' hreopen_clean hlisten_clean hn' hc0 he⟩
        unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 hft1 hft2 => by
          rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨h1, hs1⟩
          · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
            · exact absurd rfl hne
            · rw [hpres.ends]; exact hrows.unique_tcb i j2 row r2 hne hslot hs2 (hpres.state ▸ hft1) hft2
          · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
            · rw [hpres.ends]; exact hrows.unique_tcb j1 i r1 row hne hs1 hslot hft1 (hpres.state ▸ hft2)
            · exact hrows.unique_tcb j1 j2 r1 r2 hne hs1 hs2 hft1 hft2
        unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
          rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨h1, hs1⟩
          · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
            · exact absurd rfl hne
            · rw [hpres.bound]; exact hrows.unique_listen i j2 row r2 hne hslot hs2 (hpres.state ▸ hl1) hl2 (hpres.ends ▸ hp)
          · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
            · rw [hpres.bound]; exact hrows.unique_listen j1 i r1 row hne hs1 hslot hl1 (hpres.state ▸ hl2) (hpres.ends ▸ hp)
            · exact hrows.unique_listen j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 hp
        reopen_saved_sync := fun j rj c0 ha hftw => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hji, ha0⟩
          · obtain ⟨h1, h2, h3, pre, prev, hSaved, hcs_eq, hrest, hrestSeat⟩ :=
              hrows.reopen_saved_sync i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.reopen ▸ hftw)
            have hinit_eq : init = pre ++ [prev] := by
              have h1' : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
                rw [← hcs_nm, hcs_eq, List.append_assoc]; rfl
              exact List.append_inj_left' h1' rfl
            refine ⟨by simpa only [hpres.state] using h1, h2, h3, pre, prev,
              by simpa only [hpres.reopen] using hSaved, ?_, ?_, TcpLayerTopInv.ReopenSeatIss.of_eqs hrestSeat hpres.send hpres.reopen hpres.isn⟩
            · rw [hslot_id_eq]; simp only [cs', ↓reduceIte, hinit_eq, List.append_assoc]; rfl
            · have oldBody : TcpLayerTopTimersTickSlot.ReopenBody config key inc prev
                  h3 row.settings row.reopen.prev_max row.ends
                  ((bufLaw laws).view row.recv_buffer.storage).length row.now.val := hrest
              have retimed := TcpLayerTopTimersTickSlot.reopenBody_now_mono oldBody hnow_ge
              have matched : SettingsMatch (entries inc'.log) row' := by
                obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl, _⟩ :=
                  hrm'.settings_sync
                exact ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl⟩
              change TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev
                h3 row'.settings row'.reopen.prev_max row'.ends
                ((bufLaw laws).view row'.recv_buffer.storage).length row'.now.val
              rw [hpres.reopen, hpres.recv_buffer, hpres.ends]
              exact reopenBody_latest_settings retimed rfl matched
                hstep.keep_alive_ms hstep.user_timeout_ms
          · have hne_id := hslot_ne_nm j rj hji ha0.1
            have hre := hrows.reopen_saved_sync j rj c0 ha0 hftw
            simpa [cs', hne_id] using hre }
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by as_aux_lemma =>
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.conn (by intro _ equal; cases equal))
        open_first := by
          rw [hthl]
          exact hRel.open_first.append (NoActiveOpen.conn hnot_act)
        clock_inv := hclock'
        host_queue :=
          { owed_match := by
              rw [howed_eq]
              obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
              refine ⟨ost, h1, by rw [hf_ol]; exact h2,
                fun k hk => by rw [hf_o, hf_os]; exact h3 k (by rwa [← hf_ol]), h4, ?_, ?_⟩
              · intro n entry hmem
                obtain ⟨j, rj, ends, sq, tos, hop, tsp, tsv, tse, hsj, hid, hrst, hm⟩ := h5 n entry hmem
                by_cases hji : j = i
                · subst j
                  obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                  rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                  exact ⟨i, row', ends, sq, tos, hop, tsp, tsv, tse, (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                    by rwa [hslot_id_eq], by rw [hpres.reset]; exact hrst, hm⟩
                · exact ⟨j, rj, ends, sq, tos, hop, tsp, tsv, tse, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hid, hrst, hm⟩
              · intro j rj ends sq tos hop tsp tsv tse hsj hrst
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hslot_id_eq]; exact h6 i row ends sq tos hop tsp tsv tse hslot (by rwa [← hpres.reset])
                · exact h6 j rj ends sq tos hop tsp tsv tse hsj hrst
            deferred_rows_sync := fun ⟨j, rj, hsj, hst, hcd⟩ => by
              rw [hf_dm]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hRel.host_queue.deferred_rows_sync ⟨i, row, hslot, by rwa [← hpres.state], by rwa [← hpres.cold_deferred]⟩
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hst, hcd⟩
            deferred_row_logged := fun j rj hsj hne hcd => by
              rw [hf_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hslot_id_eq]
                exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged i row hslot
                  (by rwa [← hpres.state]) (by rwa [← hpres.cold_deferred]))
              · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
            deferred_owed_imp := fun hne => by
              rw [hf_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hf_dm])
            deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun hz => by
              rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
            reports_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hpres.reports_pending]
                exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) i row hslot
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) j rj hsj
            advice_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hpres.retrans_neg]
                exact hRel.host_queue.advice_owed_sound (by rwa [← hf_adv]) i row hslot
              · exact hRel.host_queue.advice_owed_sound (by rwa [← hf_adv]) j rj hsj
            pending_reports_match := by
              rw [hrep_eq]
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              refine ⟨prs, h1, hnd_p, ?_, ?_⟩
              · intro j rj hsj
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hpres.reports_pending, hrow'_pend]; exact h2 i row hslot
                · exact h2 j rj hsj
              · intro n rep
                rw [h3 n rep]
                constructor
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  by_cases hji : j = i
                  · subst j
                    obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                    rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                    exact ⟨i, row', (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                      by rwa [hslot_id_eq], by rwa [hrow'_pend]⟩
                  · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hid, hrp⟩
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                  · rw [hslot_id_eq] at hid; rw [hrow'_pend] at hrp
                    exact ⟨i, row, hslot, hid, hrp⟩
                  · exact ⟨j, rj, hsj, hid, hrp⟩ }
        witness := ?_ }
    refine ⟨cs', hreads', hrows', ?_, ?_⟩
    -- 2. NotBeforeInv
    · refine
        { rto_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := hnb.rto_floor i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                (by rwa [← hpres.timer_retx])
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_retx, hpres.rtt]; exact hfl⟩
            · exact hnb.rto_floor j rj c0 ha0 hne
          persist_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := hnb.persist_floor i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                (by rwa [← hpres.timer_persist])
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_persist]; exact hfl⟩
            · exact hnb.persist_floor j rj c0 ha0 hne
          persist_at_una := fun j rj c0 ha => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · unfold PersistWake
              rw [hpres.send, hpres.agreed, hpres.timer_persist]
              exact (hnb.persist_at_una i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).clock_mono hclk_le
            · exact (hnb.persist_at_una j rj c0 ha0).clock_mono hclk_le
          time_wait_exact := fun j rj c0 ha htw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hpres.timer_tw, htw_far, hinc'_proto]
              exact hnb.time_wait_exact i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.state ▸ htw)
            · exact hnb.time_wait_exact j rj c0 ha0 htw
          time_wait_only := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.timer_tw, htw_far]; exact hnb.time_wait_only i row hslot (hpres.state ▸ hne)
            · exact hnb.time_wait_only j rj hsj hne
          user_timeout_valid := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hstep.ut_valid hne
            · exact hnb.user_timeout_valid j rj hsj hne
          idle_positive_and_eligible := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hstep.idle_pos_elig hne
            · exact hnb.idle_positive_and_eligible j rj hsj hne
          idle_deadlines_exact := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hstep.idle_deadlines
            · exact hnb.idle_deadlines_exact j rj hsj
          rtt_min_floor := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.rtt_config]; exact hnb.rtt_min_floor i row hslot
            · exact hnb.rtt_min_floor j rj hsj
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hw0 := hnb.timers_wake_eq i row hslot
              have hw_set := hpres.timers_settled (by
                simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw0)
              simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw_set
            · exact hnb.timers_wake_eq j rj hsj }
    -- 3. DueInv
    · refine
        { owed_conn_replies := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at hne
              rcases hdue.owed_conn_replies i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne with h1 | h2
              · exact Or.inl (hpres.owes_mono h1)
              · exact Or.inr (by rw [hpres.cold_deferred]; exact h2)
            · exact hdue.owed_conn_replies j rj c0 ha0 hne
          active_open_syn_due := fun j rj c0 ha hss hnx => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hf_clk]
              rcases hdue.active_open_syn_due i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                  (hpres.state ▸ hss) (hpres.send ▸ hnx) with (h1 | h2) | ⟨hlt, hr | hfar⟩
              · exact Or.inl (Or.inl (hpres.owes_mono h1))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact h2))
              · exact Or.inr ⟨by rw [hpres.send]; exact hlt, Or.inl (by rw [hpres.timer_retx]; exact hr)⟩
              · exact Or.inr ⟨by rw [hpres.send]; exact hlt, Or.inr (by
                  have preserved : row'.rtt = row.rtt := hpres.rtt
                  rw [preserved]
                  omega)⟩
            · rw [hf_clk]
              exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
                (fun h => ⟨h.1, h.2.imp id (fun hfar => by omega)⟩)
          fin_queued_ready := fun j rj c0 ha hfq hum hbl hfree => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rcases hdue.fin_queued_ready i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                (hpres.send ▸ hfq) (hpres.send ▸ hum) (hpres.send_buffer ▸ hbl)
                (hpres.ecn_hold ▸ hfree) with h1 | h2
              · exact Or.inl (hpres.owes_mono h1)
              · exact Or.inr (by rw [hpres.cold_deferred]; exact h2)
            · exact hdue.fin_queued_ready j rj c0 ha0 hfq hum hbl hfree
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno_ack => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at hidx hna hno_ack
              obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx
                ⟨hslot, hne_cl, hinc_last, hrm⟩ hidx hna hno_ack
              refine ⟨by rw [hpres.state]; exact h1, by rw [hpres.state]; exact h2,
                by rw [hpres.state]; exact h3, ?_⟩
              rcases hdisj with ⟨ha1, ho1⟩ | ⟨ha1, hcd, hdef⟩ | ⟨hta, hlt⟩
              · exact Or.inl ⟨by rw [hpres.ack_owed]; exact ha1, hpres.owes_mono ho1⟩
              · exact Or.inr (Or.inl ⟨by rw [hpres.ack_owed]; exact ha1,
                  by rw [hpres.cold_deferred]; exact hcd,
                  by rw [hslot_id_eq, hf_clk]
                     exact hdef.imp ackDeferredBelow_append_left (fun hle => by omega)⟩)
              · exact Or.inr (Or.inr ⟨by rw [hpres.timer_ack]; exact hta, by rw [hpres.timer_ack]; exact hlt⟩)
            · obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno_ack
              refine ⟨h1, h2, h3, ?_⟩
              rcases hdisj with h | ⟨ha1, hcd, hdef⟩ | h
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨ha1, hcd, by rw [hf_clk]; exact hdef.imp ackDeferredBelow_append_left (fun hle => by omega)⟩)
              · exact Or.inr (Or.inr h)
          unacked_rto_armed := fun j rj c0 t0 ha heo => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at heo
              obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 ⟨hslot, hne_cl, hinc_last, hrm⟩ heo
              refine ⟨by rw [hpres.send]; exact hlt, ?_⟩
              rcases hdisj with (ho | hcd) | hr | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
              · exact Or.inr (Or.inr (hfar.of_frame
                  (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                  (fun h => hpres.ecn_hold.trans h) hclk_le))
            · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
              refine ⟨hlt, ?_⟩
              rcases hdisj with h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (hfar.clock_mono hclk_le))
          unacked_retransmit_armed := fun j rj c0 ha hlt => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rcases hdue.unacked_retransmit_armed i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.send ▸ hlt) with hr | hfar | ⟨hq, ho | hcd⟩ | hl
              · exact Or.inl (by rw [hpres.timer_retx]; exact hr)
              · exact Or.inr (Or.inl (hfar.of_frame
                  (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                  (fun h => hpres.ecn_hold.trans h) hclk_le))
              · exact Or.inr (Or.inr (Or.inl ⟨by rw [hpres.send]; exact hq, Or.inl (hpres.owes_mono ho)⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨by rw [hpres.send]; exact hq,
                  Or.inr (by rw [hpres.cold_deferred]; exact hcd)⟩))
              · exact Or.inr (Or.inr (Or.inr (by rw [hpres.state]; exact hl)))
            · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
                (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
          zwp_armed := fun j rj c0 b ha hpw hpos => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at hpw
              obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b ⟨hslot, hne_cl, hinc_last, hrm⟩ hpw (hpres.send_buffer ▸ hpos)
              refine ⟨fun hu => ?_, fun hu => ?_⟩
              · rcases h1 (hpres.send ▸ hu) with (ho | hcd) | hp | ⟨hlt, hr⟩ | hfar
                · exact Or.inl (Or.inl (hpres.owes_mono ho))
                · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
                · exact Or.inr (Or.inl (by rw [hpres.timer_persist]; exact hp))
                · exact Or.inr (Or.inr (Or.inl ⟨by rw [hpres.send]; exact hlt, by rw [hpres.timer_retx]; exact hr⟩))
                · exact Or.inr (Or.inr (Or.inr (hfar.of_frame
                    (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                    (fun h => hpres.ecn_hold.trans h) hclk_le)))
              · rcases h2 (hpres.send ▸ hu) with (ho | hcd) | hr | hfar
                · exact Or.inl (Or.inl (hpres.owes_mono ho))
                · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
                · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
                · exact Or.inr (Or.inr (hfar.of_frame
                    (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                    (fun h => hpres.ecn_hold.trans h) hclk_le))
            · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hpos
              refine ⟨fun hu => ?_, fun hu => ?_⟩
              · rcases h1 hu with h | h | hrt_zwp | hfar
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl hrt_zwp))
                · exact Or.inr (Or.inr (Or.inr (hfar.clock_mono hclk_le)))
              · rcases h2 hu with h | h | hfar
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (hfar.clock_mono hclk_le))
          fin_queued_progress := fun j rj c0 ha hq => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rcases hdue.fin_queued_progress i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.send ▸ hq) with
                (ho | hcd) | hne | hp | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (by rw [hpres.send]; exact hne))
              · exact Or.inr (Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp hpres.timer_persist hpres.ecn_hold)))
              · exact Or.inr (Or.inr (Or.inr (by
                have preserved : row'.rtt = row.rtt := hpres.rtt
                rw [preserved]
                omega)))
            · rcases hdue.fin_queued_progress j rj c0 ha0 hq with h | h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (by omega)))
          unsent_progress := fun j rj c0 ha hft hns hpos hum => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rcases hdue.unsent_progress i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                (hpres.state ▸ hft) (hpres.state ▸ hns) (hpres.send_buffer ▸ hpos) (hpres.send ▸ hum) with
                (ho | hcd) | hp | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp hpres.timer_persist hpres.ecn_hold))
              · exact Or.inr (Or.inr (by
                have preserved : row'.rtt = row.rtt := hpres.rtt
                rw [preserved]
                omega))
            · rcases hdue.unsent_progress j rj c0 ha0 hft hns hpos hum with h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by omega))
          pending_reset_tracked := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hpres.owes_mono (hdue.pending_reset_tracked i row hslot (hpres.reset ▸ hne))
            · exact hdue.pending_reset_tracked j rj hsj hne
          pending_report_pullable := fun j rj c0 ha hne => by
            rw [hf_rep]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exact False.elim (hne hrm'.no_pending_obl)
            · exact hdue.pending_report_pullable j rj c0 ha0 hne }
  refine ⟨hRel', ?_, ?_⟩
  · intro e he' ta hta
    rw [List.mem_singleton] at he'; subst he'
    simp only [r, tcpHostForm, HostCalls.form, ev, he, tg, CallsEv.time, HostEv.time, Ev.time, Entry.time,
      Option.some.injEq] at hta
    exact hta.symm
  · exact TcpLayerTopDataRelOnTime.onTime_snoc_entry_step (now := now)
      hinc'_proto rfl hrm.in_names hcs_nm hRel.clock_inv hreads hrows hrm.not_ended
      hclock' hRel'.host_queue hreads' hrows'

/-! ## `TcpTopRel` stepper for implementation-local `Set` calls (`CallsEv.localSetting`) -/

/-- An implementation-local setting adds no host event, moves no reset and
queues or pulls no report. -/
private theorem neutral_localSetting (t : Nat) (nm : Nat) :
    TcpLayerTopCloseLog.Neutral (.localSetting t nm) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => nomatch h⟩

theorem step_local_setting {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data out : Slice U8)
    (row row' : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hslot : SlotSome mem s nm.row row)
    (_hgen : row.generation = nm.generation)
    (hne_cl : row.state ≠ .Closed)
    (hfields :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = eff)
    (hcnt_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow_eq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = nm.row then ok (some row') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hwf : SettingWf { row with now := row'.now } row' setting)
    (hnow_ge : row.now.val ≤ row'.now.val) (hnow_le : row'.now.val ≤ eff.val)
    (hask : tcpSettingAsk setting = .setLocal)
    (hlocal_eq :
      row'.nagle = row.nagle ∧ row'.settings.algorithm = row.settings.algorithm ∧
      row'.settings.r2_ms = row.settings.r2_ms ∧ row'.user_timeout_ms = row.user_timeout_ms ∧
      row'.keep_alive_ms = row.keep_alive_ms ∧ row'.settings.reports = row.settings.reports ∧
      row'.tos = row.tos ∧ row'.hop_limit = row.hop_limit ∧
      row'.idle = row.idle ∧ row'.last_heard = row.last_heard ∧
      row'.keep_alive_from = row.keep_alive_from ∧ row'.outstanding_since = row.outstanding_since ∧
      row'.probes_unanswered = row.probes_unanswered ∧ row'.retrans.r1_advised = row.retrans.r1_advised)
    (hr2_syn : row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (hreads_eq : row'.settings.offer_timestamps = row.settings.offer_timestamps ∧
      row'.settings.challenge_limit = row.settings.challenge_limit ∧
      row'.settings.challenge_interval_ms = row.settings.challenge_interval_ms) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
    let xs : List LayerEv := [.above (.call (.Set nm setting, data, out)), .up (.answer (.Taken, out))]
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
  let xs : List LayerEv := [.above (.call (.Set nm setting, data, out)), .up (.answer (.Taken, out))]
  have hpres := hwf.preserves
  have htw_far : row'.tw_at_far = row.tw_at_far := hpres.tw_at_far
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_rep, hf_adv, hf_dm, hf_da, hf_clk⟩ := hfields
  obtain ⟨hnagle, hcubic, hr2, hut, hka, hrep_en, htos, hhl, hidle_eq, hlh_eq, hkaf_eq, hos_eq, hpr_eq, hr1_eq⟩ := hlocal_eq
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right now.val (r.latest l)
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now rfl
  have hthl : toHostLog (l ++ [ev]) = toHostLog l := by
    rw [toHostLog_append]; simp [toHostLog, ev]
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl hle_lat
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> simp [owedFrom, HostCalls.owedStep, ev]
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> simp [pendingReportsFrom, HostCalls.reportsStep, ev]
  have hAllow' : r.Allowed (l ++ [ev]) := by
    obtain ⟨h1, h2, h3, _, hicmp, _⟩ := hRel.kept.allowed
    refine ⟨by rwa [hthl], by rwa [howed_eq], by rwa [hrep_eq], hnd', ?_, ?_⟩
    · exact unmatchedIcmpOk_append hicmp (by
        intro x hx ti error
        rw [List.mem_singleton] at hx
        subst x
        exact fun eq => nomatch eq)
    · exact TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨hAllow', ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, xs, CallsEv.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, xs, CallsEv.above, tookAbove, tcpReading, hask]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by simp only [ev, xs, ups, CallsEv.up, tcpReading]; exact .cons ⟨_, rfl⟩ .nil)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simp [ev, xs, downs, CallsEv.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (nm.row = j ∧ row' = rj) ∨ (j ≠ nm.row ∧ SlotSome mem s j rj) := by
    intro j rj
    constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hji : j = nm.row
      · subst hji; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hji, ↓reduceIte] at hr; exact Or.inr ⟨hji, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, hi, _⟩ := hslot
        exact ⟨n, hcnt_eq.trans hn, hi, by rw [hrow_eq nm.row]; simp⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_id_eq : slotRecordId nm.row row' = slotRecordId nm.row row := by
    simp [slotRecordId, hpres.generation]
  have hrow'_pend : rowPendingReports row' = rowPendingReports row := by
    simp [rowPendingReports, hpres.reports_close, hpres.reports_urgent, hwf.reports_urg_rem,
      hpres.reports_icmp, hpres.reports_r1, hpres.reports_abandoned]
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hwf_i := hrows.slot_wf nm.row row hslot
  have hrm_row'_mpr : ∀ inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId nm.row row) row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId nm.row row') row' inc := by
    intro inc hm0
    rw [hslot_id_eq]
    have hst_eq : row'.state = row.state := hpres.state
    exact rowMatchesInc_of_toHostLog_eq hthl
      { hm0 with
        sent_le_now := fun t0 ht0 => by
          rw [hm0.sent_le_now t0 (Nat.le_trans hnow_ge ht0), hm0.sent_le_now row'.now.val hnow_ge]
        crossing_offers := crossingOffers_of_same hm0.crossing_offers hst_eq (by rw [hpres.agreed])
          rfl rfl rfl rfl rfl
        pair_eq := fun hft => by rw [hpres.ends]; exact hm0.pair_eq (hst_eq ▸ hft)
        phase_eq := by rw [hm0.phase_eq]; simp [rowPhase, hst_eq, hpres.send]
        listening_eq := by rw [hm0.listening_eq, hst_eq]
        listen_sync := fun hl => by
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm0.listen_sync (hst_eq ▸ hl)
          exact ⟨a1, a2, a3, by rw [hpres.bound, hpres.ends]; exact a4, by rw [hpres.bound]; exact a5, a6⟩
        syn_sent_syns := fun hss s0 hs0 => by
          by_cases hmx : row'.send.max = row'.send.iss
          · have hnil := (hm0.unsent_syn_no_syns (by rw [← hst_eq, hss]; trivial) (by rw [← hpres.send, hmx])).1
            rw [hnil] at hs0; cases hs0
          · have beforeWf := (hrows.slot_wf nm.row row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              (by simp [HasFourTuple, ← hst_eq, hss])
            have ordered : row'.send.iss.val ≤ row'.send.max.val := by
              rw [hpres.send]
              exact Nat.le_trans beforeWf.2.1 (Nat.le_trans beforeWf.2.2.1 beforeWf.2.2.2.1)
            have sent : row'.send.iss < row'.send.max := by
              change row'.send.iss.val < row'.send.max.val
              have unequal : row'.send.iss.val ≠ row'.send.max.val :=
                fun equal => hmx (UScalar.eq_of_val_eq equal.symm)
              omega
            obtain ⟨hot, hecn⟩ := hwf.syn_opts_ok
              ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inl ⟨hss, sent⟩))
            rw [hpres.agreed, hot, hecn, hpres.recv_buffer]
            exact hm0.syn_sent_syns (hst_eq ▸ hss) s0 hs0
        syn_recv_passive := fun hsr => by
          rw [hpres.opened, hpres.reopen]; exact hm0.syn_recv_passive (hst_eq ▸ hsr)
        syn_recv_reopened := fun hsr hre => by
          rw [hpres.reopen]; exact hm0.syn_recv_reopened (hst_eq ▸ hsr) hre
        syn_recv_not_resumed := fun hsr => hm0.syn_recv_not_resumed (hst_eq ▸ hsr)
        syn_recv_crossing_offer := by
          have hcross := congrArg conn.SendCold.crossing hpres.send_cold
          change row'.send_cold.crossing = row.send_cold.crossing at hcross
          intro hsr hcr
          have hoff := (hwf.syn_opts_ok
            ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inr ⟨hsr, hcr⟩))).1
          exact TcpLayerTopInv.synRecvCrossingOffer_of_same hm0.syn_recv_crossing_offer hst_eq hcross
            hoff rfl hsr hcr
        syn_recv_listen_carried := fun hsr hop hftw => by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ :=
            hm0.syn_recv_listen_carried (hst_eq ▸ hsr) (hpres.opened ▸ hop) (hpres.reopen ▸ hftw)
          exact ⟨a1, a2, a3, a4, by rw [hpres.bound, hpres.ends]; exact a5,
            fun e he => by rw [hpres.bound]; exact a6 e he,
            fun Secret cfgOf secret net0 a0 timestamps hv0 hloc =>
              a7 Secret cfgOf secret net0 a0 timestamps hv0 (fun a ha => hloc a (by rw [hpres.bound]; exact ha))⟩
        agreed_scaling_sync := fun hft hns => by
          rw [hpres.agreed]; exact hm0.agreed_scaling_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        agreed_sack_sync := fun hft hns htw => by
          rw [hpres.agreed]; exact hm0.agreed_sack_sync (hst_eq ▸ hft) (hst_eq ▸ hns) (hst_eq ▸ htw)
        repair_sack_sync := fun hft => by
          rw [hpres.congestion, hpres.agreed]
          exact hm0.repair_sack_sync (hst_eq ▸ hft)
        live_sync := fun hft => ⟨(hm0.live_sync (hst_eq ▸ hft)).1, fun hss => (hm0.live_sync (hst_eq ▸ hft)).2 (hst_eq ▸ hss)⟩
        state_sync := fun hft => by rw [hst_eq]; exact hm0.state_sync (hst_eq ▸ hft)
        fin_called_iff := fun hft => by rw [hpres.send]; exact hm0.fin_called_iff (hst_eq ▸ hft)
        fin_in_closing := fun hcl => by rw [hpres.send]; exact hm0.fin_in_closing (hst_eq ▸ hcl)
        fin_sent_iff := fun hft => by rw [hpres.send]; exact hm0.fin_sent_iff (hst_eq ▸ hft)
        snd_sync := fun hft hlt => by
          rw [hpres.send, hst_eq, hpres.recv]; exact hm0.snd_sync (hst_eq ▸ hft) (hpres.send ▸ hlt)
        unsent_syn_no_syns := fun hft heq => by
          rw [hpres.send, hpres.recv]; exact hm0.unsent_syn_no_syns (hst_eq ▸ hft) (hpres.send ▸ heq)
        rcv_sync := fun hft hns => by
          simpa only [keptPeerFin, hpres.recv, hpres.recv_cold, hpres.early] using
            hm0.rcv_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        rx_ack_window_sync := fun hft => by rw [hwf.has_rx_ack, hwf.last_rx_ack]; exact hm0.rx_ack_window_sync (hst_eq ▸ hft)
        rx_urgent_sync := fun hft hns hrf => by
          rw [hpres.recv, hpres.recv_cold]; exact hm0.rx_urgent_sync (hst_eq ▸ hft) (hst_eq ▸ hns) (hpres.recv ▸ hrf)
        early_above_next := fun hft => by rw [hpres.recv, hpres.early]; exact hm0.early_above_next (hst_eq ▸ hft)
        kept_fin_backed := fun hft => by
          simpa only [keptPeerFin, hpres.recv, hpres.recv_cold, hpres.early] using
            hm0.kept_fin_backed (hst_eq ▸ hft)
        rx_urgent_floor := fun hft hns hrf => by
          rw [hpres.recv, hpres.recv_cold]; exact hm0.rx_urgent_floor (hst_eq ▸ hft) (hst_eq ▸ hns) (hpres.recv ▸ hrf)
        agreed_sync := fun hft hns => by rw [hpres.agreed, hpres.ends]; exact hm0.agreed_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        ts_sync := fun hft hon => by
          obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hm0.ts_sync (hst_eq ▸ hft) (hpres.agreed ▸ hon)
          refine ⟨by rw [hst_eq]; exact t1, by rw [send_cold_fields hpres]; exact t2,
            by rw [send_cold_fields hpres]; exact Nat.le_trans t3 hnow_ge, t4,
            by rw [send_cold_fields hpres]; exact t5, by rw [send_cold_fields hpres]; exact t6, fun tc htc => ?_⟩
          obtain ⟨u1, u2, u3, u4, u5, u6⟩ := t7 tc htc
          exact ⟨by rw [hpres.ts_recent]; exact u1, by rw [hpres.last_ack_sent]; exact u2,
            by rw [hpres.recv_cold]; exact u3, fun hvf => by
              have preserved : row'.recv_cold = row.recv_cold := hpres.recv_cold
              rw [preserved]
              exact Nat.le_trans (u4 hvf) (Nat.sub_le_sub_right hnow_ge _),
            by rw [hpres.last_ack_sent, hpres.recv]; exact u5, by rw [hpres.last_ack_sent, hpres.recv]; exact u6⟩
        settings_sync := by
          simpa only [hnagle, hcubic, hr2, hut, hka, hrep_en, htos, hhl, hpres.opened] using hm0.settings_sync
        cubic_sync := fun four notTimeWait active => by
          obtain ⟨epoch, algorithm⟩ := hpres.active_cubic active
          rw [epoch] at active
          rw [epoch, algorithm, hpres.congestion, hpres.send]
          exact hm0.cubic_sync (hst_eq ▸ four) (hst_eq ▸ notTimeWait) active
        cong_sync := fun hft hest => by
          unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory rowRepairHistory
          rw [send_cold_fields hpres]
          simpa only [rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory, rowRepairHistory,
            hpres.congestion, hpres.agreed, hpres.ends, hpres.send, hst_eq,
            hwf.has_rx_ack, hwf.last_rx_ack] using hm0.cong_sync (hst_eq ▸ hft) hest
        ecn_sync := fun hft => by
          simpa only [hpres.agreed, hwf.ecn_ece, hwf.ecn_cwr, hpres.send, hwf.ecn_red, hst_eq,
            hwf.ecn_th, hpres.timer_retx] using hm0.ecn_sync (hst_eq ▸ hft)
        owed_sync := fun hft r hr => by
          rw [hpres.ack_owed, hpres.recv, hpres.send]; exact hm0.owed_sync (hst_eq ▸ hft) r hr
        receive_mss_ok := fun hft => by rw [hpres.agreed]; exact hm0.receive_mss_ok (hst_eq ▸ hft)
        syn_unacked_no_text := fun hft huna hfw => by
          rw [hpres.send_buffer]
          exact hm0.syn_unacked_no_text (hst_eq ▸ hft) (hpres.send ▸ huna) (hst_eq ▸ hfw)
        syn_ack_peer_sync := fun hft hst huna => by
          rw [hpres.recv]; exact hm0.syn_ack_peer_sync (hst_eq ▸ hft) (hst_eq ▸ hst) (hpres.send ▸ huna)
        ecn_setup_syn_ack := fun hft hecn huna =>
          hm0.ecn_setup_syn_ack (hst_eq ▸ hft) (hpres.agreed ▸ hecn) (hpres.send ▸ huna)
        urgent_sync := fun hft => by
          rw [send_cold_fields hpres, hpres.send]
          exact hm0.urgent_sync (hst_eq ▸ hft)
        alive_sync := fun hft => by
          simpa only [hst_eq, hpr_eq, hidle_eq, hlh_eq, hkaf_eq, hpres.send, hwf.probe_ans_eq] using hm0.alive_sync (hst_eq ▸ hft)
        ack_allowance_sync := fun hft hns => by
          rw [hpres.recv, hpres.ack_owed, hpres.agreed, hpres.recv_buffer]; exact hm0.ack_allowance_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        ack_timer_unacked := fun hft hns hne => by
          have hack : row'.timers.ack = row.timers.ack := hpres.timer_ack
          have hrecv : row'.recv = row.recv := hpres.recv
          rw [hrecv]
          exact hm0.ack_timer_unacked (hst_eq ▸ hft) (hst_eq ▸ hns) (by rwa [hack] at hne)
        syn_probe_unanswered := fun hft huna => by
          rw [hwf.probe_ans_eq]
          rw [hpres.send] at huna
          exact hm0.syn_probe_unanswered (hst_eq ▸ hft) huna
        tw_una_max := fun htw => by
          rw [hpres.send]
          exact hm0.tw_una_max (by rw [← hst_eq]; exact htw)
        tw_probe_clear := fun htw => hwf.probe_clear (hm0.tw_probe_clear (hst_eq ▸ htw))
        tw_retransmit_clear := fun htw => by
          rw [hpres.timer_retx]; exact hm0.tw_retransmit_clear (hst_eq ▸ htw)
        settings_reads := by
          obtain ⟨o, li, iv⟩ := hm0.settings_reads
          rw [hreads_eq.1, hreads_eq.2.1, hreads_eq.2.2]
          exact ⟨o, li, iv⟩
        retrans_sync := fun hft hlt => by
          simpa only [hpres.send, hpres.retrans_una, hidle_eq, hos_eq, hwf.retrans_probe, hr1_eq] using
            hm0.retrans_sync (hst_eq ▸ hft) (hpres.send ▸ hlt)
        rto_sync := fun hft => by rw [hpres.rtt]; exact hm0.rto_sync (hst_eq ▸ hft)
        retrans_timer_ge_lastSend := fun hft hne hlt => by
          rw [hpres.timer_retx, hpres.send]
          exact hm0.retrans_timer_ge_lastSend (hst_eq ▸ hft) (hpres.timer_retx ▸ hne) (hpres.send ▸ hlt)
        last_send_rto := fun hft => hm0.last_send_rto (hst_eq ▸ hft)
        karn_sync := fun hft => by
          simpa only [hwf.karn_eq, hpres.send, hpres.agreed] using hm0.karn_sync (hst_eq ▸ hft)
        sent_before := fun hft => by rw [textStart, hpres.send, hpres.send_buffer]; exact hm0.sent_before (hst_eq ▸ hft)
        written_eq := fun hft => by rw [textStart, hpres.send, hpres.send_buffer]; exact hm0.written_eq (hst_eq ▸ hft)
        send_buf_bytes := fun hft => by rw [textStart, hpres.send, hpres.send_buffer]; exact hm0.send_buf_bytes (hst_eq ▸ hft)
        recv_buf_bytes := fun hft hns => by
          rw [hpres.recv, hpres.recv_cold, hpres.recv_buffer]; exact hm0.recv_buf_bytes (hst_eq ▸ hft) (hst_eq ▸ hns)
        recv_early_bytes := fun hft hns => by
          rw [hpres.recv, hpres.recv_buffer, hpres.early]; exact hm0.recv_early_bytes (hst_eq ▸ hft) (hst_eq ▸ hns) }
  have hrow_inc_unique : ∀ c0, (cs (slotRecordId nm.row row)).getLast? = some c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId nm.row row) row c0 := by
    intro c0 hlast
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      obtain ⟨-, inc0, hl0, hm0, -⟩ := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
      rw [hl0] at hlast; obtain rfl := Option.some.inj hlast; exact hm0
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [HasFourTuple, hst]) with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc0, hl0, hm0, -⟩
      rw [hl0] at hlast; obtain rfl := Option.some.inj hlast; exact hm0
  have hneu : TcpLayerTopCloseLog.Neutral ev := neutral_localSetting t (tcpNameId nm)
  have hnd : ∀ t0 nm0, ev ≠ CallsEv.deferred t0 nm0 := by
    intro t0 nm0 h
    change CallsEv.localSetting t (tcpNameId nm) = CallsEv.deferred t0 nm0 at h
    cases h
  have hlat_le : r.latest l ≤ r.latest (l ++ [ev]) := by
    rw [hlat_eq]; exact hle_lat
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := hthl.symm ▸ hRel.no_wire_close
        open_first := hthl.symm ▸ hRel.open_first
        clock_inv :=
          { key_eq := hf_k.trans hRel.clock_inv.key_eq
            non_decreasing := hnd'
            clock_eq := by rw [hf_clk, hlat_eq, ht_eq_eff]
            host_time_le := fun e he' ta hta => by
              rw [hthl] at he'; rw [hf_clk]
              exact Nat.le_trans (hRel.clock_inv.host_time_le e he' ta hta) hclk_le
            owed_cap_pos := by rw [hf_o]; exact hRel.clock_inv.owed_cap_pos
            owed_cap_ok := by rw [hf_o]; exact hRel.clock_inv.owed_cap_ok
            owed_len_le := by rw [hf_o, hf_ol]; exact hRel.clock_inv.owed_len_le
            owed_start_lt := by rw [hf_o, hf_os]; exact hRel.clock_inv.owed_start_lt
            turn_bound := fun n hn hpos => by
              rw [hf_t]; exact hRel.clock_inv.turn_bound n (hcnt_eq.symm.trans hn) hpos
            deferred_clock := fun hne => by
              rw [hf_da, hf_clk]
              exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [← hf_dm])) hclk_le
            row_now_le := fun j rj hsj => by
              rw [hf_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hnow_le
              · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
            row_ecn_hold_clock := fun j rj hsj => by
              rw [hf_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact (hRel.clock_inv.row_ecn_hold_clock nm.row row hslot).of_frame hpres.state
                  (fun h => hpres.ecn_hold.symm.trans h) hpres.timer_retx hclk_le
              · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le }
        host_queue :=
          { owed_match := by
              rw [howed_eq]
              obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
              refine ⟨ost, h1, by rw [hf_ol]; exact h2,
                fun k hk => by rw [hf_o, hf_os]; exact h3 k (by rwa [← hf_ol]), h4, ?_, ?_⟩
              · intro n entry hmem
                obtain ⟨j, rj, ends, sq, tos, hop, tsp, tsv, tse, hsj, hid, hrst, hm⟩ := h5 n entry hmem
                by_cases hji : j = nm.row
                · subst hji
                  obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                  rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                  exact ⟨nm.row, row', ends, sq, tos, hop, tsp, tsv, tse, (hslot_cases nm.row row').mpr (Or.inl ⟨rfl, rfl⟩),
                    by rwa [hslot_id_eq], by rw [hpres.reset]; exact hrst, hm⟩
                · exact ⟨j, rj, ends, sq, tos, hop, tsp, tsv, tse, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hid, hrst, hm⟩
              · intro j rj ends sq tos hop tsp tsv tse hsj hrst
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hslot_id_eq]; exact h6 nm.row row ends sq tos hop tsp tsv tse hslot (by rwa [← hpres.reset])
                · exact h6 j rj ends sq tos hop tsp tsv tse hsj hrst
            deferred_rows_sync := fun ⟨j, rj, hsj, hst, hcd⟩ => by
              rw [hf_dm]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hRel.host_queue.deferred_rows_sync ⟨nm.row, row, hslot, by rwa [← hpres.state], by rwa [← hpres.cold_deferred]⟩
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hst, hcd⟩
            deferred_row_logged := fun j rj hsj hne hcd => by
              rw [hf_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hslot_id_eq]
                exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged nm.row row hslot
                  (by rwa [← hpres.state]) (by rwa [← hpres.cold_deferred]))
              · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
            deferred_owed_imp := fun hne => by
              rw [hf_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hf_dm])
            deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun hz => by
              rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
            reports_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hpres.reports_pending]
                exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) nm.row row hslot
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) j rj hsj
            advice_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hpres.retrans_neg]
                exact hRel.host_queue.advice_owed_sound (by rwa [← hf_adv]) nm.row row hslot
              · exact hRel.host_queue.advice_owed_sound (by rwa [← hf_adv]) j rj hsj
            pending_reports_match := by
              rw [hrep_eq]
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              refine ⟨prs, h1, hnd_p, ?_, ?_⟩
              · intro j rj hsj
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hpres.reports_pending, hrow'_pend]; exact h2 nm.row row hslot
                · exact h2 j rj hsj
              · intro n rep
                rw [h3 n rep]
                constructor
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  by_cases hji : j = nm.row
                  · subst hji
                    obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                    rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                    exact ⟨nm.row, row', (hslot_cases nm.row row').mpr (Or.inl ⟨rfl, rfl⟩),
                      by rwa [hslot_id_eq], by rwa [hrow'_pend]⟩
                  · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hid, hrp⟩
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                  · rw [hslot_id_eq] at hid; rw [hrow'_pend] at hrp
                    exact ⟨nm.row, row, hslot, hid, hrp⟩
                  · exact ⟨j, rj, hsj, hid, hrp⟩ }
        witness := ?_ }
    have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs (l ++ [ev]) j rj c0 →
        (nm.row = j ∧ row' = rj ∧ ActiveRowInc mem laws s cs l nm.row row c0) ∨
        (j ≠ nm.row ∧ ActiveRowInc mem laws s cs l j rj c0) := by
      rintro j rj c0 ⟨hsj, hne, hlast, hrm0⟩
      rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj⟩
      · rw [hslot_id_eq] at hlast
        exact Or.inl ⟨rfl, rfl, hslot, hpres.state ▸ hne, hlast, hrow_inc_unique c0 hlast⟩
      · exact Or.inr ⟨hji, hsj, hne, hlast,
          rowMatchesInc_of_toHostLog_eq hthl.symm hrm0⟩
    refine ⟨cs, by rw [hthl]; exact hreads, ?_, ?_, ?_⟩
    · refine
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans h1, h2⟩
          gen_mono := fun j rj g hsj hmem => by
            rw [hthl] at hmem
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.generation]; exact hrows.gen_mono nm.row row g hslot hmem
            · exact hrows.gen_mono j rj g hsj hmem
          cold_mask_sound := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hwf.cold_mask_sound
            · exact hrows.cold_mask_sound j rj hsj
          live_no_reset := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.reset]; exact hrows.live_no_reset nm.row row hslot (by rw [← hpres.state]; exact hne)
            · exact hrows.live_no_reset j rj hsj hne
          live_no_close_report := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.reports_close]; exact hrows.live_no_close_report nm.row row hslot (by rw [← hpres.state]; exact hne)
            · exact hrows.live_no_close_report j rj hsj hne
          est_fin_none := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.state, hpres.send]; exact hrows.est_fin_none nm.row row hslot
            · exact hrows.est_fin_none j rj hsj
          est_recv_fin := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.state, hpres.recv]; exact hrows.est_recv_fin nm.row row hslot
            · exact hrows.est_recv_fin j rj hsj
          rx_shift_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.recv_buffer]; exact hrows.rx_shift_eq nm.row row hslot
            · exact hrows.rx_shift_eq j rj hsj
          retrans_limits_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hwf_ret := hrows.retrans_limits_wf nm.row row hslot
              exact hr2_syn.trans hwf_ret
            · exact hrows.retrans_limits_wf j rj hsj
          syn_una_iss_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.state, hpres.send]; exact hrows.syn_una_iss_sync nm.row row hslot (hpres.state ▸ hft)
            · exact hrows.syn_una_iss_sync j rj hsj hft
          ts_offset_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [send_cold_fields hpres, hpres.ends]; exact hrows.ts_offset_sync nm.row row hslot (hpres.state ▸ hft)
            · exact hrows.ts_offset_sync j rj hsj hft
          receive_shift_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.agreed, hpres.state]; exact hrows.receive_shift_sync nm.row row hslot (hpres.state ▸ hft)
            · exact hrows.receive_shift_sync j rj hsj hft
          pre_sync_clean := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.state, hpres.send, hpres.recv, hpres.agreed, hpres.recv_buffer, hpres.early]; exact hrows.pre_sync_clean nm.row row hslot
            · exact hrows.pre_sync_clean j rj hsj
          send_max_le_buf := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [textStart, hpres.send, hpres.send_buffer]; exact hrows.send_max_le_buf nm.row row hslot (hpres.state ▸ hft)
            · exact hrows.send_max_le_buf j rj hsj hft
          reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
            rw [hthl] at hn
            exact hrows.reopen_no_syn_data n hn c0 hc0 y m hcar
          all_syns_ws := fun n hn c0 hc0 hnc => by
            rw [hthl] at hn
            exact hrows.all_syns_ws n hn c0 hc0 hnc
          listen_start_clean := fun n hn c0 hc0 hns => by
            rw [hthl] at hn
            exact hrows.listen_start_clean n hn c0 hc0 hns
          slot_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hst_eq : row'.state = row.state := hpres.state
              exact ⟨by rw [hpres.recv_buffer]; exact hwf_i.1,
                by rw [hpres.send_buffer]; exact hwf_i.2.1,
                by rw [hpres.recv_buffer]; exact hwf_i.2.2.1,
                by rw [hpres.send_buffer]; exact hwf_i.2.2.2.1,
                by rw [hpres.early]; exact hwf_i.2.2.2.2.1,
                by rw [hpres.sacked]; exact hwf_i.2.2.2.2.2.1,
                by simp only [TcpLayerSackInv.SackBoardInv, hpres.sacked, hpres.send]; exact hwf_i.2.2.2.2.2.2.1,
                by rw [hpres.recv, hpres.recv_buffer, hpres.early]; exact hwf_i.2.2.2.2.2.2.2.1,
                hwf.ack_delay_le, hwf.challenge_le, hwf.keep_alive_ms, hwf.user_timeout_ms, hwf.idle_off_iff,
                fun hcl => absurd (hst_eq ▸ hcl) hne_cl,
                fun hlis => by
                  obtain ⟨-, c0, hlast, hm, hgp⟩ := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hst_eq ▸ hlis)
                  exact ⟨hwf.listen_wake hlis, c0, by rw [hslot_id_eq]; exact hlast,
                    hrm_row'_mpr c0 hm, by rw [hpres.generation]; exact hgp⟩,
                fun hft => by
                  rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hst_eq ▸ hft) with
                    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                     a16, a17, a18, a19, a20, _, a22, _, _, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                  have htm := hwf.idle_times_le hft
                  exact ⟨by rw [hpres.send]; exact a1, by rw [hpres.send]; exact a2,
                    by rw [hpres.send]; exact a3, by rw [hpres.send]; exact a4,
                    by rw [hpres.send]; exact a5, by rw [hpres.send]; exact a6,
                    by rw [hpres.send]; exact a7, by rw [hpres.send]; exact a8,
                    by rw [hpres.agreed]; exact a9, by rw [hpres.agreed]; exact a10,
                    by rw [hpres.recv]; exact a11, by rw [hpres.recv]; exact a12,
                    by rw [hpres.recv]; exact a13, by rw [hpres.recv]; exact a14,
                    by rw [hpres.recv, hpres.agreed]; exact a15, by rw [hpres.recv]; exact a16,
                    by rw [hpres.rtt_config]; exact a17, by rw [hpres.rtt]; exact a18,
                    by rw [hpres.rtt]; exact a19, by rw [hpres.rtt]; exact a20,
                    htm.1, by rw [hpres.retrans_una]; exact Nat.le_trans a22 hnow_ge, htm.2.1, htm.2.2,
                    by simp only [TxChecksumAndMtuOk, hpres.ends, hpres.tx_base_sum, hpres.tx_max_len]; exact a25,
                    by simp only [CongestionWf, hpres.congestion]; exact a26,
                    by simp only [textStart, hpres.send, hpres.send_buffer]; exact a27,
                    by rw [hpres.recv, hpres.recv_buffer]; exact a28,
                    by rw [hwf.retrans_probe]; exact a29.imp id (fun hle => Nat.le_trans hle hnow_ge),
                    c0, by rw [hslot_id_eq]; exact hlast, hrm_row'_mpr c0 hm,
                    by rw [hpres.generation]; exact hgp⟩⟩
            · have hwf_j := hrows.slot_wf j rj hsj
              exact ⟨hwf_j.1, hwf_j.2.1, hwf_j.2.2.1, hwf_j.2.2.2.1, hwf_j.2.2.2.2.1, hwf_j.2.2.2.2.2.1,
                hwf_j.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.1,
                hwf_j.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.2.1,
                hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                fun hlis => by
                  obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
                  exact ⟨hw, c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩,
                fun hft => by
                  rcases hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
                    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                     a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                    a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                    c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩⟩
          closed_inc_ended := fun n hn c0 hc0 hnot_own => by
            rw [hthl] at hn
            have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
              rintro ⟨j, rj, hsj, hne_j, hid, hm_j⟩
              by_cases hji : j = nm.row
              · subst hji
                obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                subst hid
                exact hnot_own ⟨nm.row, row', (hslot_cases nm.row row').mpr (Or.inl ⟨rfl, rfl⟩),
                  by rw [hpres.state]; exact hne_j, hslot_id_eq, by rw [← hslot_id_eq]; exact hrm_row'_mpr c0 hm_j⟩
              · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hne_j, hid,
                  rowMatchesInc_of_toHostLog_eq hthl hm_j⟩
            obtain ⟨he, ⟨net0, hnet0, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩, hack⟩ :=
              hrows.closed_inc_ended n hn c0 hc0 hnot_own_old
            exact ⟨he, ⟨net0, hnet0, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩,
              fun hpost =>
                let ⟨had, hfa⟩ := hack (TcpLayerTopCloseLog.recoverable_drop_neutral
                  config.receive_bytes key hneu hnd hlat_le hpost)
                ⟨ackDeadlinesOkCalls_append_left had, finishedAckOkCalls_append_left hfa⟩⟩
          unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 hft1 hft2 => by
            rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
              · exact absurd rfl hne
              · rw [hpres.ends]; exact hrows.unique_tcb nm.row j2 row r2 hne hslot hs2 (hpres.state ▸ hft1) hft2
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
              · rw [hpres.ends]; exact hrows.unique_tcb j1 nm.row r1 row hne hs1 hslot hft1 (hpres.state ▸ hft2)
              · exact hrows.unique_tcb j1 j2 r1 r2 hne hs1 hs2 hft1 hft2
          unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
            rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
              · exact absurd rfl hne
              · rw [hpres.bound]; exact hrows.unique_listen nm.row j2 row r2 hne hslot hs2 (hpres.state ▸ hl1) hl2 (hpres.ends ▸ hp)
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
              · rw [hpres.bound]; exact hrows.unique_listen j1 nm.row r1 row hne hs1 hslot hl1 (hpres.state ▸ hl2) (hpres.ends ▸ hp)
              · exact hrows.unique_listen j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 hp
          reopen_saved_sync := fun j rj c0 ha hftw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨h1, h2, h3, pre, prev, hSaved, hcs_eq, hrest, hrestSeat⟩ :=
                hrows.reopen_saved_sync nm.row row c0 ha0 (hpres.reopen ▸ hftw)
              refine ⟨by simpa only [hpres.state] using h1, h2, h3, pre, prev,
                by simpa only [hpres.reopen] using hSaved,
                by rw [hslot_id_eq]; exact hcs_eq, ?_, TcpLayerTopInv.ReopenSeatIss.of_eqs hrestSeat hpres.send hpres.reopen hpres.isn⟩
              have oldBody : TcpLayerTopTimersTickSlot.ReopenBody config key c0 prev
                  h3 row.settings row.reopen.prev_max row.ends
                  ((bufLaw laws).view row.recv_buffer.storage).length row.now.val := hrest
              have retimed := TcpLayerTopTimersTickSlot.reopenBody_now_mono oldBody hnow_ge
              have matched : SettingsMatch (entries c0.log) row' := by
                obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl, _⟩ :=
                  (hrm_row'_mpr c0 ha0.2.2.2).settings_sync
                exact ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl⟩
              change TcpLayerTopTimersTickSlot.ReopenBody config key c0 prev
                h3 row'.settings row'.reopen.prev_max row'.ends
                ((bufLaw laws).view row'.recv_buffer.storage).length row'.now.val
              rw [hpres.reopen, hpres.recv_buffer, hpres.ends]
              exact reopenBody_latest_settings retimed rfl matched
                hwf.keep_alive_ms hwf.user_timeout_ms
            · exact hrows.reopen_saved_sync j rj c0 ha0 hftw }
    · refine
        { rto_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := hnb.rto_floor nm.row row c0 ha0 (by rwa [← hpres.timer_retx])
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_retx, hpres.rtt]; exact hfl⟩
            · exact hnb.rto_floor j rj c0 ha0 hne
          persist_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := hnb.persist_floor nm.row row c0 ha0 (by rwa [← hpres.timer_persist])
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_persist]; exact hfl⟩
            · exact hnb.persist_floor j rj c0 ha0 hne
          persist_at_una := fun j rj c0 ha => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · unfold PersistWake
              rw [hpres.send, hpres.agreed, hpres.timer_persist]
              exact (hnb.persist_at_una nm.row row c0 ha0).clock_mono hclk_le
            · exact (hnb.persist_at_una j rj c0 ha0).clock_mono hclk_le
          time_wait_exact := fun j rj c0 ha htw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rw [hpres.timer_tw, htw_far]; exact hnb.time_wait_exact nm.row row c0 ha0 (hpres.state ▸ htw)
            · exact hnb.time_wait_exact j rj c0 ha0 htw
          time_wait_only := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.timer_tw, htw_far]; exact hnb.time_wait_only nm.row row hslot (hpres.state ▸ hne)
            · exact hnb.time_wait_only j rj hsj hne
          user_timeout_valid := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hwf.ut_valid hne
            · exact hnb.user_timeout_valid j rj hsj hne
          idle_positive_and_eligible := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hwf.idle_pos_elig hne
            · exact hnb.idle_positive_and_eligible j rj hsj hne
          idle_deadlines_exact := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hwf.idle_deadlines
            · exact hnb.idle_deadlines_exact j rj hsj
          rtt_min_floor := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.rtt_config]; exact hnb.rtt_min_floor nm.row row hslot
            · exact hnb.rtt_min_floor j rj hsj
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hw0 := hnb.timers_wake_eq nm.row row hslot
              have hw_set := hpres.timers_settled (by
                simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw0)
              simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw_set
            · exact hnb.timers_wake_eq j rj hsj }
    · refine
        { owed_conn_replies := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.owed_conn_replies nm.row row c0 ha0 hne with h1 | h2
              · exact Or.inl (hpres.owes_mono h1)
              · exact Or.inr (by rw [hpres.cold_deferred]; exact h2)
            · exact hdue.owed_conn_replies j rj c0 ha0 hne
          active_open_syn_due := fun j rj c0 ha hss hnx => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rw [hf_clk]
              rcases hdue.active_open_syn_due nm.row row c0 ha0 (hpres.state ▸ hss) (hpres.send ▸ hnx) with (h1 | h2) | ⟨hlt, hr | hfar⟩
              · exact Or.inl (Or.inl (hpres.owes_mono h1))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact h2))
              · exact Or.inr ⟨by rw [hpres.send]; exact hlt, Or.inl (by rw [hpres.timer_retx]; exact hr)⟩
              · exact Or.inr ⟨by rw [hpres.send]; exact hlt, Or.inr (by
                  have preserved : row'.rtt = row.rtt := hpres.rtt
                  rw [preserved]
                  omega)⟩
            · rw [hf_clk]
              exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
                (fun h => ⟨h.1, h.2.imp id (fun hfar => by omega)⟩)
          fin_queued_ready := fun j rj c0 ha hfq hum hbl hfree => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.fin_queued_ready nm.row row c0 ha0
                (hpres.send ▸ hfq) (hpres.send ▸ hum) (hpres.send_buffer ▸ hbl)
                (hpres.ecn_hold ▸ hfree) with h1 | h2
              · exact Or.inl (hpres.owes_mono h1)
              · exact Or.inr (by rw [hpres.cold_deferred]; exact h2)
            · exact hdue.fin_queued_ready j rj c0 ha0 hfq hum hbl hfree
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno_ack => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed nm.row row c0 idx rx ha0 hidx hna hno_ack
              refine ⟨by rw [hpres.state]; exact h1, by rw [hpres.state]; exact h2,
                by rw [hpres.state]; exact h3, ?_⟩
              rcases hdisj with ⟨ha1, ho1⟩ | ⟨ha1, hcd, hdef⟩ | ⟨hta, hlt⟩
              · exact Or.inl ⟨by rw [hpres.ack_owed]; exact ha1, hpres.owes_mono ho1⟩
              · exact Or.inr (Or.inl ⟨by rw [hpres.ack_owed]; exact ha1,
                  by rw [hpres.cold_deferred]; exact hcd,
                  by rw [hslot_id_eq, hf_clk]
                     exact hdef.imp ackDeferredBelow_append_left (fun hle => by omega)⟩)
              · exact Or.inr (Or.inr ⟨by rw [hpres.timer_ack]; exact hta, by rw [hpres.timer_ack]; exact hlt⟩)
            · obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno_ack
              refine ⟨h1, h2, h3, ?_⟩
              rcases hdisj with h | ⟨ha1, hcd, hdef⟩ | h
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨ha1, hcd, by rw [hf_clk]; exact hdef.imp ackDeferredBelow_append_left (fun hle => by omega)⟩)
              · exact Or.inr (Or.inr h)
          unacked_rto_armed := fun j rj c0 t0 ha heo => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed nm.row row c0 t0 ha0 heo
              refine ⟨by rw [hpres.send]; exact hlt, ?_⟩
              rcases hdisj with (ho | hcd) | hr | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
              · exact Or.inr (Or.inr (hfar.of_frame
                  (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                  (fun h => hpres.ecn_hold.trans h) hclk_le))
            · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
              refine ⟨hlt, ?_⟩
              rcases hdisj with h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (hfar.clock_mono hclk_le))
          unacked_retransmit_armed := fun j rj c0 ha hlt => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.unacked_retransmit_armed nm.row row c0 ha0 (hpres.send ▸ hlt) with hr | hfar | ⟨hq, ho | hcd⟩ | hl
              · exact Or.inl (by rw [hpres.timer_retx]; exact hr)
              · exact Or.inr (Or.inl (hfar.of_frame
                  (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                  (fun h => hpres.ecn_hold.trans h) hclk_le))
              · exact Or.inr (Or.inr (Or.inl ⟨by rw [hpres.send]; exact hq, Or.inl (hpres.owes_mono ho)⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨by rw [hpres.send]; exact hq,
                  Or.inr (by rw [hpres.cold_deferred]; exact hcd)⟩))
              · exact Or.inr (Or.inr (Or.inr (by rw [hpres.state]; exact hl)))
            · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
                (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
          zwp_armed := fun j rj c0 b ha hpw hpos => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨h1, h2⟩ := hdue.zwp_armed nm.row row c0 b ha0 hpw (hpres.send_buffer ▸ hpos)
              refine ⟨fun hu => ?_, fun hu => ?_⟩
              · rcases h1 (hpres.send ▸ hu) with (ho | hcd) | hp | ⟨hlt, hr⟩ | hfar
                · exact Or.inl (Or.inl (hpres.owes_mono ho))
                · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
                · exact Or.inr (Or.inl (by rw [hpres.timer_persist]; exact hp))
                · exact Or.inr (Or.inr (Or.inl ⟨by rw [hpres.send]; exact hlt, by rw [hpres.timer_retx]; exact hr⟩))
                · exact Or.inr (Or.inr (Or.inr (hfar.of_frame
                    (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                    (fun h => hpres.ecn_hold.trans h) hclk_le)))
              · rcases h2 (hpres.send ▸ hu) with (ho | hcd) | hr | hfar
                · exact Or.inl (Or.inl (hpres.owes_mono ho))
                · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
                · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
                · exact Or.inr (Or.inr (hfar.of_frame
                    (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                    (fun h => hpres.ecn_hold.trans h) hclk_le))
            · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hpos
              refine ⟨fun hu => ?_, fun hu => ?_⟩
              · rcases h1 hu with h | h | hrt_zwp | hfar
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl hrt_zwp))
                · exact Or.inr (Or.inr (Or.inr (hfar.clock_mono hclk_le)))
              · rcases h2 hu with h | h | hfar
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (hfar.clock_mono hclk_le))
          fin_queued_progress := fun j rj c0 ha hq => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.fin_queued_progress nm.row row c0 ha0 (hpres.send ▸ hq) with
                (ho | hcd) | hne | hp | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (by rw [hpres.send]; exact hne))
              · exact Or.inr (Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp hpres.timer_persist hpres.ecn_hold)))
              · exact Or.inr (Or.inr (Or.inr (by
                have preserved : row'.rtt = row.rtt := hpres.rtt
                rw [preserved]
                omega)))
            · rcases hdue.fin_queued_progress j rj c0 ha0 hq with h | h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (by omega)))
          unsent_progress := fun j rj c0 ha hft hns hpos hum => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.unsent_progress nm.row row c0 ha0
                (hpres.state ▸ hft) (hpres.state ▸ hns) (hpres.send_buffer ▸ hpos) (hpres.send ▸ hum) with
                (ho | hcd) | hp | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp hpres.timer_persist hpres.ecn_hold))
              · exact Or.inr (Or.inr (by
                have preserved : row'.rtt = row.rtt := hpres.rtt
                rw [preserved]
                omega))
            · rcases hdue.unsent_progress j rj c0 ha0 hft hns hpos hum with h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by omega))
          pending_reset_tracked := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hpres.owes_mono (hdue.pending_reset_tracked nm.row row hslot (hpres.reset ▸ hne))
            · exact hdue.pending_reset_tracked j rj hsj hne
          pending_report_pullable := fun j rj c0 ha hne => by
            rw [hf_rep]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · exact False.elim (hne ha0.2.2.2.no_pending_obl)
            · exact hdue.pending_report_pullable j rj c0 ha0 hne }
  refine ⟨hRel', ?_, ?_⟩
  · intro e he' ta hta
    rw [List.mem_singleton] at he'; subst he'
    simp only [r, tcpHostForm, HostCalls.form, ev, CallsEv.time, Option.some.injEq] at hta
    exact hta.symm
  · exact TcpLayerTopCloseLog.onTime_neutral config.receive_bytes key hneu rfl
      (hle_lat)

/-! ## Complete `Phase1Handshake.call_status` -/

theorem call_status_impl {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
:
    CallObl mem laws config key s l h now (.Status nm, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ans, hans, hcases⟩ := host_status_spec laws.rows s1 nm
  rcases hcases with ⟨row, ho, hgen, hne_cl, st, _, rfl⟩ | ⟨href, _⟩
  · obtain ⟨cs, _, hrows, hnb, _⟩ := hRel.witness
    obtain ⟨n, hn, _⟩ := hrows.count_ok
    have hlt : nm.row.val < n.val := by
      by_contra hge
      have hnone := laws.rows.2.2.1 s.rows n nm.row hn (by omega)
      rw [ho] at hnone; cases ok_inj hnone
    have hslot : SlotSome mem s nm.row row := ⟨n, hn, hlt, ho⟩
    have hwf_i := hrows.slot_wf nm.row row hslot
    have hnm_eq : slotRecordId nm.row row = tcpNameId nm := by
      unfold slotRecordId; rw [hgen]
    have hcall : (tcpHostApi mem).call s now (.Status nm, data, out) =
        ok ((.Status st, out), s1) :=
      tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1, hans, bind_ok])
    have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
    have hstep_stat : RowStepOk row row ((tcpHostForm config.receive_bytes key).clock l now) :=
      { preserves := settingPreserves_refl row
        reports_urg_rem := rfl, retrans_probe := rfl, has_rx_ack := rfl, last_rx_ack := rfl,
        ecn_ece := rfl, ecn_cwr := rfl, ecn_red := rfl, ecn_th := rfl, karn_eq := rfl,
        probe_ans_eq := rfl, probes_le := Nat.le_refl _, probe_clear := id,
        last_heard_ok := fun hon => Or.inr ⟨hon, rfl⟩,
        ka_from_ok := fun hon => Or.inr ⟨hon, rfl⟩,
        out_sync := fun hft hlt hon => by
          rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩
          exact (hm.retrans_sync hft hlt).2.1 hon,
        r1_adv_reports := fun _ h => h,
        cold_mask_sound := hrows.cold_mask_sound nm.row row hslot,
        ack_delay_le := hwf_i.2.2.2.2.2.2.2.2.1,
        challenge_le := hwf_i.2.2.2.2.2.2.2.2.2.1,
        keep_alive_ms := hwf_i.2.2.2.2.2.2.2.2.2.2.1,
        user_timeout_ms := hwf_i.2.2.2.2.2.2.2.2.2.2.2.1,
        idle_off_iff := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.1,
        listen_wake := fun hlis => (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis).1,
        idle_times_le := fun hft => by
          rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t1, _, t2, t3, _⟩
          exact ⟨t1, t2, t3⟩,
        idle_deadlines := hnb.idle_deadlines_exact nm.row row hslot,
        ut_valid := hnb.user_timeout_valid nm.row row hslot,
        idle_pos_elig := hnb.idle_positive_and_eligible nm.row row hslot,
        syn_opts_ok := fun _ => ⟨rfl, rfl⟩,
        retrans_r2_syn := rfl }
    obtain ⟨hRel', hAt, hOT⟩ := step_status_or_setting_conn (s' := s1)
      (xs := [.above (.call (.Status nm, data, out)), .up (.answer (.Status st, out))])
      now eff nm.row row row .status hRel heff hslot hne_cl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
      (fun j => by by_cases hji : j = nm.row <;> simp [hji, s1, ho])
      hstep_stat
      (Nat.le_refl _) (Nat.le_trans (hRel.clock_inv.row_now_le nm.row row hslot) hclk_le)
      trivial
      (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h1
        · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h2
        · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h3
        · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h4
        · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h5
        · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h6 hne
        · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h7
        · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h8
        · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h9)
      (fun tr prior => settingsReads_snoc_other rfl (by simp [Entry.setting, UserCall.isSetting]) prior)
      (by simp [tookBelow])
      (by simp [tookAbove, tcpReading, hnm_eq, UserCall.toAsk])
      (by simp only [ups, HostEv.up, Tagged.up, TcpProtoSpec.Ev.up, tcpReading]; exact .cons ⟨_, rfl⟩ .nil)
      (by simp [downs])
    exact ⟨(.Status st, out), s1, _, hcall, hRel', hAt, hOT⟩
  · exact call_status_refused now nm data out hRel href

/-! ## Complete `Phase1Handshake.call_set` -/

theorem call_set_impl {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
:
    CallObl mem laws config key s l h now (.Set nm setting, data, out) := by
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s.rows nm.row
  cases o with
  | none =>
    exact call_set_refused now nm setting data out hRel (Or.inl ho)
  | some row =>
    by_cases hbad : row.generation ≠ nm.generation ∨ row.state = .Closed
    · exact call_set_refused now nm setting data out hRel (Or.inr ⟨row, ho, hbad⟩)
    · push Not at hbad
      obtain ⟨hgen, hne_cl⟩ := hbad
      obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
      let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
      obtain ⟨cs, _, hrows, hnb, _⟩ := hRel.witness
      obtain ⟨n, hn, _⟩ := hrows.count_ok
      have hlt : nm.row.val < n.val := by
        by_contra hge
        have hnone := laws.rows.2.2.1 s.rows n nm.row hn (by omega)
        rw [ho] at hnone; cases ok_inj hnone
      have hslot : SlotSome mem s nm.row row := ⟨n, hn, hlt, ho⟩
      have hwf_i := hrows.slot_wf nm.row row hslot
      have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
      have hnow_row_le : row.now.val ≤ eff.val := Nat.le_trans (hRel.clock_inv.row_now_le nm.row row hslot) hclk_le
      let i_now : U64 := if eff > row.now then eff else row.now
      have hi_now_eq : (if eff > row.now then ok eff else ok row.now) = ok i_now := by
        dsimp only [i_now]; split <;> rfl
      have hnow_ge : row.now.val ≤ i_now.val := by
        dsimp only [i_now]; split <;> scalar_tac
      have hnow_le : i_now.val ≤ eff.val := by
        dsimp only [i_now]; split <;> scalar_tac
      have heff_le_now : eff.val ≤ i_now.val := by
        dsimp only [i_now]; split <;> scalar_tac
      have ht_eq_eff : (tcpHostForm config.receive_bytes key).clock l now = eff.val := by
        rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
      let row_now : conn.Conn Bf Rn := { row with now := i_now }
      obtain ⟨row1, happly, hwf1, hreads1⟩ := apply_setting_wf
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row_now setting
        (hrows.cold_mask_sound nm.row row hslot)
        hwf_i.2.2.2.2.2.2.2.2.1
        hwf_i.2.2.2.2.2.2.2.2.2.1
        hwf_i.2.2.2.2.2.2.2.2.2.2.1
        hwf_i.2.2.2.2.2.2.2.2.2.2.2.1
        hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun hlis => (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis).1)
        (hnb.timers_wake_eq nm.row row hslot)
        (fun hft => by
          rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with ⟨_, a2, _⟩
          exact a2)
        (fun hft => by
          rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t2, _⟩
          exact Nat.le_trans t2 hnow_ge)
        (fun hft => by
          rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t1, _, t2, t3, _⟩
          exact ⟨Nat.le_trans t1 hnow_ge, Nat.le_trans t2 hnow_ge, Nat.le_trans t3 hnow_ge⟩)
        (fun hft hlt hon => by
          rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩
          exact (hm.retrans_sync hft hlt).2.1 hon)
        (hnb.idle_deadlines_exact nm.row row hslot)
        (hnb.user_timeout_valid nm.row row hslot)
        (fun hne =>
          let ⟨he, ta, hta, hlt'⟩ := hnb.idle_positive_and_eligible nm.row row hslot hne
          ⟨he, ta, Nat.le_trans hta hnow_ge, hlt'⟩)
      have hset_res : Tcp.host_set mem s1 eff nm setting = ok (.Taken, { s1 with rows := back (some row1) }) := by
        unfold Tcp.host_set
        have hmut1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s1.rows nm.row = ok (some row, back) := hmut
        have hne_gen : (row.generation != nm.generation) = false := by simp [hgen]
        rw [hmut1, bind_ok]
        simp only [uncurry_apply_pair]
        cases hst : row.incarnation.state with
        | Closed => exact absurd hst hne_cl
        | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          simp only [hst, bind_ok, hne_gen, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          simp only [hi_now_eq, bind_ok, show ({ row with now := i_now } : conn.Conn Bf Rn) = row_now from rfl, happly]
      have hcall : (tcpHostApi mem).call s now (.Set nm setting, data, out) =
          ok ((.Taken, out), { s1 with rows := back (some row1) }) :=
        tcpHostApi_call_eq (by
          unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
          have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
          rw [hs1, hset_res, bind_ok]; simp only [uncurry_apply_pair])
      obtain ⟨hcnt', hrow'⟩ := laws.rows.2.1 s.rows nm.row row back hmut row1
      have hrow1_now : row1.now = i_now := hwf1.preserves.now
      have hnm_eq : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [hgen]
      have hr2s_fix : row1.retrans.r2_syn_ms = row.retrans.r2_syn_ms :=
        hwf1.preserves.retrans_r2_syn
      have hstep1 : RowStepOk row row1 ((tcpHostForm config.receive_bytes key).clock l now) :=
        rowStepOk_of_settingWf (by simpa [row_now, hrow1_now] using hwf1)
          (by rw [ht_eq_eff, hrow1_now]; exact heff_le_now)
      have hdispatch_rfc : ∀ (uc : UserCall),
          IsStatusOrSetting uc →
          uc ≠ .status →
          uc.toAsk = tcpSettingAsk setting →
          (∀ (tr : List (Entry Msg)),
            SettingsMatch tr row →
            SettingsMatch (tr ++ [.user ((tcpHostForm config.receive_bytes key).clock l now) uc]) row1) →
          CallObl mem laws config key s l h now (.Set nm setting, data, out) := by
        intro uc huc hne_stat htoask hsyn
        obtain ⟨hRel', hAt, hOT⟩ := step_status_or_setting_conn
          (s' := { s1 with rows := back (some row1) })
          (xs := [.above (.call (.Set nm setting, data, out)), .up (.answer (.Taken, out))])
          now eff nm.row row row1 uc hRel heff hslot hne_cl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hcnt' hrow' hstep1
          (by rw [hrow1_now]; exact hnow_ge) (by rw [hrow1_now]; exact hnow_le)
          huc hsyn (fun tr prior => settingsReads_snoc_setting hreads1 htoask prior)
          (by simp [tookBelow])
          (by simp [tookAbove, tcpReading, hnm_eq, htoask])
          (by
            have hup_uc : (HostEv.conn (Message := Msg) (slotRecordId nm.row row)
                ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes key).clock l now) uc)⟩).up =
                [.user (slotRecordId nm.row row) .taken] := by
              cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc
              · exact absurd rfl hne_stat
              all_goals rfl
            rw [hup_uc]
            simp only [ups, tcpReading]
            exact .cons ⟨_, rfl⟩ .nil)
          (by simp [downs])
        exact ⟨(.Taken, out), { s1 with rows := back (some row1) }, _, hcall, hRel', hAt, hOT⟩
      have hdispatch_typed (uc : UserCall)
          (other : match uc with
            | .setTimestampOffer _ | .setEcnOffer _ | .setAckDelay _
            | .setChallengeLimit _ | .setChallengeInterval _ => True
            | _ => False)
          (ask : uc.toAsk = tcpSettingAsk setting)
          (preserved : row1.nagle = row.nagle ∧ row1.settings.algorithm = row.settings.algorithm ∧
            row1.settings.r2_ms = row.settings.r2_ms ∧ row1.user_timeout_ms = row.user_timeout_ms ∧
            row1.keep_alive_ms = row.keep_alive_ms ∧ row1.settings.reports = row.settings.reports ∧
            row1.tos = row.tos ∧ row1.hop_limit = row.hop_limit) :
          CallObl mem laws config key s l h now (.Set nm setting, data, out) := by
        apply hdispatch_rfc uc
        · cases uc <;> first | contradiction | trivial
        · cases uc <;> first | contradiction | exact fun eq => nomatch eq
        · exact ask
        · intro tr prior
          obtain ⟨nagle, cubic, r2, userTimeout, keepAlive, reports, tos, ttl⟩ :=
            setting_observations_snoc tcpEndpointConfig tr _ uc other
          obtain ⟨hnagle, hcubic, hr2, huserTimeout, hkeepAlive, hreports, htos, httl⟩ := preserved
          unfold SettingsMatch at prior ⊢
          rw [nagle, cubic, r2, userTimeout, keepAlive, reports, tos, ttl,
            hnagle, hcubic, hr2, huserTimeout, hkeepAlive, hreports, htos, httl]
          exact prior
      have hdispatch_local :
          tcpSettingAsk setting = .setLocal →
          (row1.nagle = row.nagle ∧ row1.settings.algorithm = row.settings.algorithm ∧
           row1.settings.r2_ms = row.settings.r2_ms ∧ row1.user_timeout_ms = row.user_timeout_ms ∧
           row1.keep_alive_ms = row.keep_alive_ms ∧ row1.settings.reports = row.settings.reports ∧
           row1.tos = row.tos ∧ row1.hop_limit = row.hop_limit ∧
           row1.idle = row.idle ∧ row1.last_heard = row.last_heard ∧
           row1.keep_alive_from = row.keep_alive_from ∧ row1.outstanding_since = row.outstanding_since ∧
           row1.probes_unanswered = row.probes_unanswered ∧ row1.retrans.r1_advised = row.retrans.r1_advised) →
          CallObl mem laws config key s l h now (.Set nm setting, data, out) := by
        intro hask hleq
        obtain ⟨hRel', hAt, hOT⟩ := step_local_setting
          (s' := { s1 with rows := back (some row1) })
          now eff nm setting data out row row1
          hRel heff hslot hgen hne_cl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hcnt' hrow' (by simpa [row_now, hrow1_now] using hwf1)
          (by rw [hrow1_now]; exact hnow_ge) (by rw [hrow1_now]; exact hnow_le)
          hask hleq hr2s_fix (settingReadsStep_local hreads1 hask)
        exact ⟨(.Taken, out), { s1 with rows := back (some row1) }, _, hcall, hRel', hAt, hOT⟩
      have hfar_val : seq.FAR.val = U64.max := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
      cases setting with
      | Nagle on =>
        exact hdispatch_rfc (.setNagle on) trivial (by simp) rfl (fun tr ⟨_, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ on rfl, hwf1.nagle_eq]; cases on <;> rfl
          · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
          · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
            exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
          · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
          · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | Cubic on =>
        exact hdispatch_rfc (.setCubic on) trivial (by simp) rfl (fun tr ⟨h1, _, h3, h4, h5, h6, h7, h8, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ on rfl, hwf1.cubic_eq]; cases on <;> rfl
          · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
            exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
          · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
          · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | R2Ms ms =>
        have hr2_ms_eq : row1.settings.r2_ms = ms := hwf1.r2_eq
        exact hdispatch_rfc (.setR2 (if ms.val = U64.max then none else some (.elapsed ms.val))) trivial (by simp) rfl
          (fun tr ⟨h1, h2, _, h4, h5, h6, h7, h8, h9⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
            · simp only [r2Now, settingsNow, Settings.read]
              rw [lastCall_snoc_some tr _ _ _ (if ms.val = U64.max then none else some (.elapsed ms.val)) rfl,
                hr2_ms_eq]
              by_cases hfar : ms = seq.FAR
              · simp [hfar, hfar_val, r2AboveR1]
              · have hne : ms.val ≠ U64.max := fun hv => hfar (UScalar.eq_of_val_eq (by rw [hv, hfar_val]))
                simp [hne, hfar, r2AboveR1, tcpEndpointConfig]
            · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
            · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
            · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
              exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
            · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
            · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
            · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | UserTimeoutMs ms =>
        obtain ⟨hut_iff, hut_fin⟩ := hwf1.ut_ms_set ms rfl
        exact hdispatch_rfc (.setUserTimeout (if ms.val = U64.max then none else some (tcpClampIdleMs ms.val))) trivial (by simp) rfl
          (fun tr ⟨h1, h2, h3, _, h5, h6, h7, h8, h9⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
            · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
            · simp only [userTimeoutNow, settingsNow, Settings.read]
              rw [lastCall_snoc_some tr _ _ _ (if ms.val = U64.max then none else some (tcpClampIdleMs ms.val)) rfl]
              by_cases hfar : ms = seq.FAR
              · have h1f := hut_iff.mpr hfar
                simp [h1f, hfar, hfar_val]
              · have hne : ms.val ≠ U64.max := fun hv => hfar (UScalar.eq_of_val_eq (by rw [hv, hfar_val]))
                have h1ne : row1.user_timeout_ms ≠ seq.FAR := fun hf => hfar (hut_iff.mp hf)
                simp [hne, h1ne, hut_fin hfar]
            · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
            · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
              exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
            · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
            · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
            · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | KeepAliveMs ms =>
        obtain ⟨hka_iff, hka_fin⟩ := hwf1.ka_ms_set ms rfl
        by_cases hmax : ms.val = U64.max
        · have hfar : ms = seq.FAR := UScalar.eq_of_val_eq (by rw [hmax, hfar_val])
          have h1f := hka_iff.mpr hfar
          exact hdispatch_rfc (.setKeepAlive false U64.max) trivial (by simp) (by simp [tcpSettingAsk, hmax, UserCall.toAsk])
            (fun tr ⟨h1, h2, h3, h4, _, _, h7, h8, h9⟩ => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
              · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
              · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
              · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
              · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ (false, U64.max) rfl, h1f]; simp
              · intro hne; exact False.elim (hne h1f)
              · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
              · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
              · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
        · have hfar : ms ≠ seq.FAR := fun hf => hmax (by rw [hf, hfar_val])
          have h1ne : row1.keep_alive_ms ≠ seq.FAR := fun hf => hfar (hka_iff.mp hf)
          exact hdispatch_rfc (.setKeepAlive true (tcpClampIdleMs ms.val)) trivial (by simp) (by simp [tcpSettingAsk, hmax, UserCall.toAsk])
            (fun tr ⟨h1, h2, h3, h4, _, _, h7, h8, h9⟩ => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
              · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
              · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
              · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
              · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ (true, tcpClampIdleMs ms.val) rfl]; simp [h1ne]
              · intro _; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ (true, tcpClampIdleMs ms.val) rfl]; exact (hka_fin hfar).symm
              · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
              · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
              · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | Reports on =>
        exact hdispatch_rfc (.setReports on) trivial (by simp) rfl (fun tr ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
          · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
            exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ on rfl, hwf1.reports_en_eq]; cases on <;> rfl
          · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
          · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | Tos v =>
        exact hdispatch_rfc (.setDiffserv (v.val / 4)) trivial (by simp) rfl (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
          · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
            exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
          · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ (v.val / 4) rfl, hwf1.tos_eq]; exact (tos_mask_div4 v).symm
          · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | HopLimit hl =>
        cases hl with
        | Default =>
          exact hdispatch_rfc (.setTtl 64) trivial (by simp) rfl (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
            · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
            · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
            · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
            · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
              exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
            · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
            · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
            · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_some tr _ (.setTtl 64) _ (64 : Nat) rfl, hwf1.hop_limit_eq]; rfl)
        | Set v =>
          by_cases hv : v = 0#u8
          · have hrow1_eq : row1 = row_now := by
              unfold conn.Conn.apply_setting conn.Conn.set_hop_limit at happly
              simp only [hv, ↓reduceIte, bind_ok] at happly
              exact (ok_inj happly).symm
            exact hdispatch_local (by simp [tcpSettingAsk, hv]) (by rw [hrow1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          · have hv0 : v.val ≠ 0 := fun h0 => hv (UScalar.eq_of_val_eq h0)
            exact hdispatch_rfc (.setTtl v.val) trivial (by simp) (by simp [tcpSettingAsk, hv0, UserCall.toAsk])
              (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => by
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
                · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
                · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
                · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h => by cases h)]; exact h4
                · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]; exact h5
                · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h => by cases h)]
                  exact h6 (hwf1.ka_ms_other (fun _ h => by cases h) ▸ hne)
                · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
                · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
                · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_some _ _ _ _ v.val rfl, hwf1.hop_limit_eq]; simp [hv])
      | R1Ms _ =>
        have hrow1_eq : row1 = row_now := by
          unfold conn.Conn.apply_setting at happly; exact (ok_inj happly).symm
        exact hdispatch_local rfl (by rw [hrow1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      | Timestamps on =>
        exact hdispatch_typed (.setTimestampOffer on) trivial rfl
          ⟨hwf1.nagle_eq, hwf1.cubic_eq, hwf1.r2_eq,
            hwf1.ut_ms_other (fun _ eq => nomatch eq),
            hwf1.ka_ms_other (fun _ eq => nomatch eq),
            hwf1.reports_en_eq, hwf1.tos_eq, hwf1.hop_limit_eq⟩
      | Ecn on =>
        exact hdispatch_typed (.setEcnOffer on) trivial rfl
          ⟨hwf1.nagle_eq, hwf1.cubic_eq, hwf1.r2_eq,
            hwf1.ut_ms_other (fun _ eq => nomatch eq),
            hwf1.ka_ms_other (fun _ eq => nomatch eq),
            hwf1.reports_en_eq, hwf1.tos_eq, hwf1.hop_limit_eq⟩
      | AckDelayMs ms =>
        apply hdispatch_typed (.setAckDelay (min ms.val 200)) trivial rfl
        rw [(apply_setting_ackDelay_readback _ _ _ _ _ _).1] at happly
        obtain rfl := ok_inj happly
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | ChallengeAckLimit limit =>
        apply hdispatch_typed (.setChallengeLimit limit.val) trivial rfl
        rw [(apply_setting_challengeLimit_readback _ _ _ _ _ _).1] at happly
        obtain rfl := ok_inj happly
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | ChallengeAckIntervalMs ms =>
        apply hdispatch_typed (.setChallengeInterval (if ms.val = 0 then 1 else ms.val)) trivial rfl
        rw [(apply_setting_challengeInterval_readback _ _ _ _ _ _).1] at happly
        obtain rfl := ok_inj happly
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem challenge_policy_default :
    conn.Settings.DEFAULT.challenge_limit.val =
        challengeLimitNow tcpEndpointConfig ([] : List (Entry Msg)) ∧
      conn.Settings.DEFAULT.challenge_interval_ms.val =
        challengeIntervalNow tcpEndpointConfig ([] : List (Entry Msg)) := by
  unfold conn.Settings.DEFAULT challengeLimitNow challengeIntervalNow
    conn.DEFAULT_CHALLENGE_LIMIT conn.DEFAULT_CHALLENGE_INTERVAL_MS
  exact ⟨rfl, rfl⟩

/-- Setting a challenge limit preserves the live count bound after native clamping. -/
theorem set_challenge_limit_sync {B E M : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} (cfg : EndpointConfig) (localCfg : LocalConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (limit : U32)
    (run : conn.Conn.apply_setting bR bM eR eM row (.ChallengeAckLimit limit) = ok row')
    (interval : row.settings.challenge_interval_ms.val = challengeIntervalNow cfg tr)
    (used : row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince localCfg a tr
      row.incarnation.challenge.window_ms.val) :
    let tr' := tr ++ [.user t (.setChallengeLimit limit.val)]
    row'.settings.challenge_limit.val = challengeLimitNow cfg tr' ∧
      row'.settings.challenge_interval_ms.val = challengeIntervalNow cfg tr' ∧
      row'.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince localCfg a tr'
        row'.incarnation.challenge.window_ms.val := by
  have facts := apply_setting_challengeLimit_readback bR bM eR eM row limit
  rw [facts.1] at run
  obtain rfl := ok_inj run
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold challengeLimitNow settingsNow
    rw [Settings.read_append]
    rfl
  · unfold challengeIntervalNow settingsNow at interval ⊢
    rw [Settings.read_append]
    exact interval
  · rw [facts.2, TcpLayerTopDataRfcRx.challengeCountSince_snoc]
    exact (Nat.min_le_left _ _).trans used

/-- Setting a challenge interval preserves the count and changes the effective interval. -/
theorem set_challenge_interval_sync {B E M : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} (cfg : EndpointConfig) (localCfg : LocalConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (ms : U64)
    (run : conn.Conn.apply_setting bR bM eR eM row (.ChallengeAckIntervalMs ms) = ok row')
    (limit : row.settings.challenge_limit.val = challengeLimitNow cfg tr)
    (used : row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince localCfg a tr
      row.incarnation.challenge.window_ms.val) :
    let tr' := tr ++ [.user t (.setChallengeInterval (if ms.val = 0 then 1 else ms.val))]
    row'.settings.challenge_limit.val = challengeLimitNow cfg tr' ∧
      row'.settings.challenge_interval_ms.val = challengeIntervalNow cfg tr' ∧
      row'.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince localCfg a tr'
        row'.incarnation.challenge.window_ms.val := by
  have facts := apply_setting_challengeInterval_readback bR bM eR eM row ms
  rw [facts.1] at run
  obtain rfl := ok_inj run
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold challengeLimitNow settingsNow at limit ⊢
    rw [Settings.read_append]
    exact limit
  · rw [facts.2]
    unfold challengeIntervalNow settingsNow
    rw [Settings.read_append]
    change max 1 ms.val = max 1 (if ms.val = 0 then 1 else ms.val)
    split <;> simp_all
  · rw [TcpLayerTopDataRfcRx.challengeCountSince_snoc]
    exact used

#print axioms mem_proj_time

#print axioms mem_rxs_event

#print axioms lastKeepAliveTime_mem

end TcpLayerTopHandshakeStatusSet
