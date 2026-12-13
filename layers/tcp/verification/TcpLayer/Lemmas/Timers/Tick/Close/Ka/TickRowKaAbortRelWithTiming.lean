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
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Abort.Helpers
import TcpLayer.Lemmas.Close.Abort.Records.PathLimitGe32OfRoom
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Close.User.Rfc2.RangeFilterSnoc
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.CloseRfc.EndpointSnocKaAbortRst
import TcpLayer.Lemmas.Timers.Tick.Close.Inc
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickFrameLog
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRelCalm
open TcpLayerTopTimersTickReads
open TcpLayerTopTimersTickRow
open TcpLayerTopTimersCloseRfc
open TcpLayerTopCloseAbort
open TcpLayerTopCloseUserRfc
open TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseUserRfc2 (abortRstMore)
open TcpLayerTopRecoverable (total extendLast)
open TcpLayerTopTimersTickShared (proj_entries_dropLast_of_getLast_received)
open TcpLayerTopHandshakeReclaim
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickCloseKa

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem parseOptions_timestamps_len : ∀ n bs os, bs.length ≤ n →
    TcpProtoSpec.parseOptions bs = .ok os →
    (∃ v e, TcpProtoSpec.TcpOption.timestamps v e ∈ os) →
    10 ≤ bs.length
  | _, [], os, _, hpo, ⟨v, e, hmem⟩ => by
      simp [TcpProtoSpec.parseOptions] at hpo; subst hpo; cases hmem
  | _, [k], os, _, hpo, ⟨v, e, hmem⟩ => by
      unfold TcpProtoSpec.parseOptions at hpo
      split_ifs at hpo <;> simp at hpo
      all_goals subst hpo; cases hmem
  | 0, _ :: _ :: _, _, hlen, _, _ => by simp at hlen
  | n + 1, k :: l :: body, os, hlen, hpo, hmem => by
      unfold TcpProtoSpec.parseOptions at hpo
      by_cases heol : k = TcpProtoSpec.kindEol
      · simp only [heol, ↓reduceIte] at hpo
        split_ifs at hpo; simp at hpo
        subst hpo; obtain ⟨_, _, hm⟩ := hmem; cases hm
      · simp only [heol, ↓reduceIte] at hpo
        by_cases hnop : k = TcpProtoSpec.kindNop
        · simp only [hnop, ↓reduceIte] at hpo
          have hrec := parseOptions_timestamps_len n (l :: body) os (by simp at hlen ⊢; omega) hpo hmem
          simp at hrec ⊢; omega
        · simp only [hnop, ↓reduceIte] at hpo
          split at hpo
          · cases hpo
          · rename_i hbad
            split at hpo
            · cases hpo
            · rename_i hwl
              cases hnext : TcpProtoSpec.parseOptions (body.drop (l.toNat - 2)) with
              | error err => simp [hnext] at hpo
              | ok os' =>
                simp only [hnext, Except.ok.injEq] at hpo
                subst hpo
                obtain ⟨v, e, hm⟩ := hmem
                rcases List.mem_cons.mp hm with hhead | htail
                · have hk : k = TcpProtoSpec.kindTimestamps := by
                    unfold TcpProtoSpec.decodeOption at hhead
                    split_ifs at hhead with h1 h2 h3 h4 h5
                    exact h5
                  subst hk
                  have hl10 : l.toNat = 10 := by
                    simp [TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule,
                      TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindMss,
                      TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted] at hwl
                    exact hwl
                  simp only [List.length_cons]
                  omega
                · have hlen' : (body.drop (l.toNat - 2)).length ≤ n := by
                    rw [List.length_drop]; simp at hlen; omega
                  have hrec := parseOptions_timestamps_len n (body.drop (l.toNat - 2)) os' hlen' hnext ⟨v, e, htail⟩
                  rw [List.length_drop] at hrec
                  simp only [List.length_cons]
                  omega

private theorem encodes_timestamps_len {net : Network} {seg : TcpProtoSpec.Segment} {bs : TcpProtoSpec.Bytes}
    (henc : TcpProtoSpec.Encodes net seg bs) (hts : !seg.tsValues.isEmpty = true) :
    32 ≤ bs.length := by
  have hdec := henc.1
  unfold TcpProtoSpec.decode at hdec
  by_cases h1 : bs.length < TcpProtoSpec.fixedHeaderLen
  · simp [h1] at hdec
  · simp only [h1, ↓reduceIte] at hdec
    by_cases h2 : TcpProtoSpec.maxSegmentLen net < bs.length
    · simp [h2] at hdec
    · simp only [h2, ↓reduceIte] at hdec
      by_cases h3 : (TcpProtoSpec.parseHeader bs).dataOffset < 5
      · simp [h3] at hdec
      · simp only [h3, ↓reduceIte] at hdec
        by_cases h4 : bs.length < 4 * (TcpProtoSpec.parseHeader bs).dataOffset
        · simp [h4] at hdec
        · simp only [h4, ↓reduceIte] at hdec
          by_cases h5 : TcpProtoSpec.checksumOk net bs = true
          · simp only [h5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
            cases hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea bs) with
            | error err => simp [hpo] at hdec
            | ok os =>
              simp only [hpo, Except.ok.injEq] at hdec
              subst hdec
              have hne : (TcpProtoSpec.Segment.tsValues
                  { header := TcpProtoSpec.parseHeader bs, options := os,
                    data := TcpProtoSpec.payload bs }).isEmpty = false := by
                simpa using hts
              obtain ⟨⟨v, e⟩, hmem⟩ := List.exists_mem_of_ne_nil
                (TcpProtoSpec.Segment.tsValues
                  { header := TcpProtoSpec.parseHeader bs, options := os,
                    data := TcpProtoSpec.payload bs })
                (by intro hnil; simp [hnil] at hne)
              unfold TcpProtoSpec.Segment.tsValues at hmem
              obtain ⟨opt, hopt_mem, hopt_eq⟩ := List.mem_filterMap.mp hmem
              have hts_mem : ∃ v' e', TcpProtoSpec.TcpOption.timestamps v' e' ∈ os := by
                cases opt with
                | timestamps v' e' => exact ⟨v', e', hopt_mem⟩
                | _ => simp at hopt_eq
              have hoa := parseOptions_timestamps_len (TcpProtoSpec.optionArea bs).length
                (TcpProtoSpec.optionArea bs) os (Nat.le_refl _) hpo hts_mem
              have hoa_le : (TcpProtoSpec.optionArea bs).length ≤
                  TcpProtoSpec.headerLen bs - TcpProtoSpec.fixedHeaderLen := by
                unfold TcpProtoSpec.optionArea
                rw [List.length_take]
                exact Nat.min_le_left _ _
              have hhl : TcpProtoSpec.headerLen bs = 4 * (TcpProtoSpec.parseHeader bs).dataOffset := rfl
              have hfh : TcpProtoSpec.fixedHeaderLen = 20 := rfl
              omega
          · have h5f : TcpProtoSpec.checksumOk net bs = false := Bool.eq_false_iff.mpr h5
            simp [h5f] at hdec

private theorem pathLimit_le_initial (cfg : TcpProtoSpec.LocalConfig) (p : List TcpProtoSpec.Event) :
    TcpProtoSpec.pathLimit cfg p ≤ cfg.initialPathLimit := by
  unfold TcpProtoSpec.pathLimit
  suffices h : ∀ (xs : List TcpProtoSpec.Event) (acc : Nat), acc ≤ cfg.initialPathLimit →
      xs.foldl (fun limit e => match e with
        | .pathMtuReduced _ n => min limit n
        | .pathMtuConfirmed _ n => min cfg.initialPathLimit n
        | _ => limit) acc ≤ cfg.initialPathLimit from h p cfg.initialPathLimit (Nat.le_refl _)
  intro xs
  induction xs with
  | nil => intro acc h; exact h
  | cons e rest ih =>
    intro acc h
    apply ih
    cases e <;> dsimp only <;> omega

private theorem withPrefixAux_split : ∀ (acc xs : List TcpProtoSpec.Event) (p1 : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event),
    (p1, e) ∈ TcpProtoSpec.withPrefixAux acc xs → ∃ suf, acc ++ xs = p1 ++ e :: suf
  | _, [], _, _, h => by simp [TcpProtoSpec.withPrefixAux] at h
  | acc, a :: rest, p1, e, h => by
      simp only [TcpProtoSpec.withPrefixAux, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | htail
      · exact ⟨rest, rfl⟩
      · obtain ⟨suf, hsuf⟩ := withPrefixAux_split (acc ++ [a]) rest p1 e htail
        exact ⟨suf, by simpa [List.append_assoc] using hsuf⟩

private theorem withPrefixAux_append : ∀ (acc p q : List TcpProtoSpec.Event),
    TcpProtoSpec.withPrefixAux acc (p ++ q) =
      TcpProtoSpec.withPrefixAux acc p ++ TcpProtoSpec.withPrefixAux (acc ++ p) q
  | acc, [], q => by simp [TcpProtoSpec.withPrefixAux]
  | acc, a :: rest, q => by
      simp only [List.cons_append, TcpProtoSpec.withPrefixAux]
      rw [withPrefixAux_append (acc ++ [a]) rest q]
      simp [List.append_assoc]

private theorem mem_withPrefixAux_of_split : ∀ (acc pre : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) (suf : List TcpProtoSpec.Event),
    (acc ++ pre, e) ∈ TcpProtoSpec.withPrefixAux acc (pre ++ e :: suf)
  | acc, [], e, suf => by simp [TcpProtoSpec.withPrefixAux]
  | acc, a :: rest, e, suf => by
      simp only [List.cons_append, TcpProtoSpec.withPrefixAux, List.mem_cons]
      right
      simpa [List.append_assoc] using mem_withPrefixAux_of_split (acc ++ [a]) rest e suf

private theorem mem_withPrefix_of_split (pre : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) (suf : List TcpProtoSpec.Event) :
    (pre, e) ∈ TcpProtoSpec.withPrefix (pre ++ e :: suf) := by
  simpa [TcpProtoSpec.withPrefix] using mem_withPrefixAux_of_split [] pre e suf

private theorem sndStep_synAcked_mono (a : Agreed) (st : TcpProtoSpec.SndState)
    (pe : List TcpProtoSpec.Event × TcpProtoSpec.Event) (h : st.synAcked = true) :
    (TcpProtoSpec.sndStep a st pe).synAcked = true := by
  cases hev : pe.2 with
  | sent t =>
    simp only [TcpProtoSpec.sndStep, hev]
    split
    · exact h
    · cases st.iss with
      | none => split_ifs <;> exact h
      | some _ => exact h
  | received r =>
    simp only [TcpProtoSpec.sndStep, hev]
    split_ifs <;> simp [h]
  | _ => simp [TcpProtoSpec.sndStep, hev, h]

private theorem foldl_sndStep_synAcked_mono (a : Agreed)
    (L : List (List TcpProtoSpec.Event × TcpProtoSpec.Event))
    (st : TcpProtoSpec.SndState) (h : st.synAcked = true) :
    (L.foldl (TcpProtoSpec.sndStep a) st).synAcked = true := by
  induction L generalizing st with
  | nil => exact h
  | cons pe rest ih => exact ih _ (sndStep_synAcked_mono a st pe h)

private theorem keepAlivesUnanswered_pos_synAcked {a : Agreed} {p : List TcpProtoSpec.Event}
    (h : 0 < TcpProtoSpec.keepAlivesUnanswered a p) :
    (TcpProtoSpec.sndState a p).synAcked = true := by
  have hex : ∃ p1 x, (p1, TcpProtoSpec.Event.sent x) ∈ TcpProtoSpec.withPrefix p ∧
      TcpProtoSpec.keepAliveForm (TcpProtoSpec.sndState a p1) x.seg = true := by
    unfold TcpProtoSpec.keepAlivesUnanswered at h
    suffices hsuf : ∀ (L : List (List TcpProtoSpec.Event × TcpProtoSpec.Event)) (n : Nat),
        0 < L.foldl (fun n pe => match pe.2 with
          | .sent x => if TcpProtoSpec.keepAliveForm (TcpProtoSpec.sndState a pe.1) x.seg then n + 1 else n
          | .received r => if r.d.action == .process then 0 else n
          | _ => n) n →
        0 < n ∨ ∃ p1 x, (p1, TcpProtoSpec.Event.sent x) ∈ L ∧
          TcpProtoSpec.keepAliveForm (TcpProtoSpec.sndState a p1) x.seg = true by
      rcases hsuf (TcpProtoSpec.withPrefix p) 0 h with h0 | h1
      · omega
      · exact h1
    intro L
    induction L with
    | nil => intro n hn; exact Or.inl hn
    | cons pe rest ih =>
      intro n hn
      rcases ih _ hn with hstep | ⟨p1, x, hmem, hka⟩
      · cases hev : pe.2 with
        | sent x =>
          simp only [hev] at hstep
          by_cases hka : TcpProtoSpec.keepAliveForm (TcpProtoSpec.sndState a pe.1) x.seg = true
          · exact Or.inr ⟨pe.1, x, by cases pe; simp at hev; subst hev; exact List.mem_cons_self, hka⟩
          · simp only [hka] at hstep; exact Or.inl hstep
        | received r =>
          simp only [hev] at hstep
          split_ifs at hstep
          · omega
          · exact Or.inl hstep
        | _ => simp only [hev] at hstep; exact Or.inl hstep
      · exact Or.inr ⟨p1, x, List.mem_cons_of_mem _ hmem, hka⟩
  obtain ⟨p1, x, hmem, hka⟩ := hex
  have hsyn1 : (TcpProtoSpec.sndState a p1).synAcked = true := by
    unfold TcpProtoSpec.keepAliveForm at hka
    simp only [Bool.and_eq_true] at hka
    exact hka.1.1.1.1.1.1.1.1
  obtain ⟨suf, hsuf⟩ := withPrefixAux_split [] p p1 (.sent x) hmem
  simp only [List.nil_append] at hsuf
  rw [hsuf]
  unfold TcpProtoSpec.sndState TcpProtoSpec.withPrefix
  rw [withPrefixAux_append, List.foldl_append]
  exact foldl_sndStep_synAcked_mono a _ _ hsyn1

private theorem agreedOk_tsOk_exists_sent_ts {v : IpVersion} {r : Nat} {a : Agreed}
    {p : List TcpProtoSpec.Event}
    (hOk : ∀ pe ∈ TcpProtoSpec.withPrefix p, TcpProtoSpec.AgreedOk v r (pe.1 ++ [pe.2]) a)
    (hest : TcpProtoSpec.established a p = true)
    (hts : a.tsOk = true)
    (hcross : TcpProtoSpec.crossingSyns p = true → TcpProtoSpec.crossingOptionsSettled p = true) :
    ∃ p1 x, (p1, TcpProtoSpec.Event.sent x) ∈ TcpProtoSpec.withPrefix p ∧ !x.seg.tsValues.isEmpty = true := by
  have hpeer : (TcpProtoSpec.peerSyn p).isSome = true := by
    unfold TcpProtoSpec.established at hest
    exact (Bool.and_eq_true _ _ |>.mp hest).1
  have hsyn_ack : (TcpProtoSpec.sndState a p).synAcked = true := by
    unfold TcpProtoSpec.established at hest
    exact (Bool.and_eq_true _ _ |>.mp hest).2
  have hours_ne : TcpProtoSpec.ourSyns p ≠ [] := by
    intro hnil
    have hst := sndState_init_of_ourSyns_nil a p hnil
    rw [hst] at hsyn_ack
    exact Bool.noConfusion hsyn_ack
  have hseen : TcpProtoSpec.handshakeSeen p = true := by
    unfold TcpProtoSpec.handshakeSeen
    cases h : TcpProtoSpec.ourSyns p with
    | nil => exact absurd h hours_ne
    | cons _ _ => simp [hpeer]
  have hp_ne : p ≠ [] := by
    intro hnil; subst hnil; exact hours_ne (by simp [TcpProtoSpec.ourSyns, TcpProtoSpec.txs])
  have hag : TcpProtoSpec.AgreedOk v r p a := by
    rcases List.eq_nil_or_concat p with rfl | ⟨q, e, rfl⟩
    · exact absurd rfl hp_ne
    · rw [List.concat_eq_append] at hOk ⊢
      exact hOk (q, e) (mem_withPrefix_of_split q e [])
  have hagTs := (hag.2 hseen).2
  have hours_ts : (TcpProtoSpec.ourSyns p).any (fun o => !o.tsValues.isEmpty) = true := by
    cases hc : TcpProtoSpec.crossingSyns p with
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hts, Bool.true_eq_false, false_and,
        false_or, true_and] at hagTs
      exact hagTs.2
    | true =>
      have hset := hcross hc
      simp only [hc, ↓reduceIte] at hagTs
      by_cases hboth : ((TcpProtoSpec.peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
          (TcpProtoSpec.ourSyns p).any (fun o => !o.tsValues.isEmpty)) = true
      · exact (Bool.and_eq_true _ _ |>.mp hboth).2
      · simp only [hboth, ↓reduceIte, hset, hts] at hagTs
        exact Bool.noConfusion hagTs
  obtain ⟨seg, hseg_mem, hseg_ts⟩ := List.any_eq_true.mp hours_ts
  unfold TcpProtoSpec.ourSyns at hseg_mem
  have hseg_tx := (List.mem_filter.mp hseg_mem).1
  obtain ⟨x, hx_mem, hx_eq⟩ := List.mem_map.mp hseg_tx
  subst hx_eq
  unfold TcpProtoSpec.txs at hx_mem
  obtain ⟨ev', hev'_mem, hev'_eq⟩ := List.mem_filterMap.mp hx_mem
  have hx_ev : TcpProtoSpec.Event.sent x ∈ p := by
    cases ev' with
    | sent y =>
      cases hev'_eq
      exact hev'_mem
    | _ => cases hev'_eq
  obtain ⟨p1, suf1, hp_eq⟩ := List.append_of_mem hx_ev
  refine ⟨p1, x, ?_, hseg_ts⟩
  rw [hp_eq]
  exact mem_withPrefix_of_split p1 (.sent x) suf1

private theorem mmsSFor_le_initial {net : Network} {cfg : TcpProtoSpec.LocalConfig} {a : Agreed}
    {p p1 : List TcpProtoSpec.Event} {x : Tx}
    (hOk : ∀ pe ∈ TcpProtoSpec.withPrefix p, TcpProtoSpec.EventOk net cfg a pe)
    (hmem : (p1, TcpProtoSpec.Event.sent x) ∈ TcpProtoSpec.withPrefix p) :
    TcpProtoSpec.mmsSFor (cfg.pathVersion net.version) p1 x ≤ (cfg.pathVersion net.version).initialPathLimit := by
  unfold TcpProtoSpec.mmsSFor
  cases hpl : x.pathProbeLimit with
  | none => exact pathLimit_le_initial _ _
  | some limit =>
    dsimp only
    by_cases hauth : TcpProtoSpec.probeAuthorized p1 x limit = true
    · simp only [hauth, ↓reduceIte]
      unfold TcpProtoSpec.probeAuthorized at hauth
      cases hlast : p1.getLast? with
      | none => simp [hlast] at hauth
      | some ev =>
        simp only [hlast, Option.any_some] at hauth
        cases ev with
        | pathProbeRequested t seq n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hauth
          obtain ⟨_, rfl⟩ := hauth
          obtain ⟨pre1, hpre1⟩ := List.getLast?_eq_some_iff.mp hlast
          obtain ⟨suf, hsuf⟩ := withPrefixAux_split [] p p1 (.sent x) hmem
          simp only [List.nil_append] at hsuf
          have hp_eq : p = pre1 ++ TcpProtoSpec.Event.pathProbeRequested t seq n :: (.sent x :: suf) := by
            rw [hsuf, hpre1]; simp [List.append_assoc]
          have hmem_pr : (pre1, TcpProtoSpec.Event.pathProbeRequested t seq n) ∈ TcpProtoSpec.withPrefix p := by
            rw [hp_eq]; exact mem_withPrefix_of_split pre1 (.pathProbeRequested t seq n) _
          exact (hOk _ hmem_pr).2.2.2.2.2.2.2.2.1
        | _ => simp at hauth
    · simp only [hauth, Bool.false_eq_true, ↓reduceIte]
      exact pathLimit_le_initial _ _

/-- **The keep-alive probe-limit active-RST abort of a row tick.** -/
theorem tick_row_ka_abort_rel_with_timing
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (oldDue : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hntw : ¬ (row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.tw_at_far = true))))
    (noOrphan : TcpEffect.isFinWait2Due row now ≠ true)
    (hka_due : KeepAliveAbortDue row now) :
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv deviceMtu mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val := by
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  have hidle_exact :
      row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
      (row.incarnation.idle = conn.Idle.Off →
        row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR) ∧
      (row.incarnation.idle = conn.Idle.On →
        row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
        row.incarnation.user_timeout_at.val = userTimeoutDeadline row) := by
    obtain ⟨e1, _, e3, e4, -⟩ := hS.idle_deadlines_exact
    exact ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩
  obtain ⟨hidle_on, hka_eq, helig, hft, hnot_tw, hms, hmax, howed, hut_far, _⟩ :=
    keepAliveAbortRow_info row now hka_due hidle_exact
  have hlive : row.state ≠ .Closed := fun h0 => by
    rw [show row.state = row.incarnation.state from rfl] at h0
    rw [h0] at hft; exact hft
  rw [output_tick_bumped] at hrun
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := tick_premises hS hft
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row now p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  dsimp only at hspec
  obtain ⟨row', htick, _, _, _, hwk⟩ := hspec
  rw [hrun] at htick
  have h1 : row1 = row' := ok_inj htick
  subst h1
  obtain ⟨closed, rowI, hidl, hct, _⟩ := hwk
    ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl hwake), hntw, noOrphan⟩
  let bumpedRow : conn.Conn Bf Rn :=
    { ({ row with now := if row.now.val < now.val then now else row.now } : conn.Conn Bf Rn) with
      owes := true }
  obtain ⟨closed', rowI', hI, hct', hcf'⟩ := idle_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    bumpedRow now p1 (by simpa [bumpedRow, keepAliveDeadline, userTimeoutDeadline] using p10)
  have hpair_res : (closed, rowI) = (closed', rowI') := ok_inj (hidl.symm.trans hI)
  obtain ⟨hcc, hrr⟩ := Prod.mk.inj hpair_res
  subst hcc
  subst hrr
  have hka_bumped : KeepAliveAbortDue bumpedRow now := hka_due
  have hct1 : closed = true := by
    cases hc : closed
    · exfalso
      obtain ⟨⟨_, _, hn3⟩, _⟩ := hcf' hc
      exact hn3 hka_bumped
    · rfl
  have hrow1 : row1 = rowI := hct hct1
  subst hrow1
  obtain ⟨hbranch, rs, hrs, hrow⟩ := hct' hct1
  obtain ⟨rs0, hrs0, _, hftw0⟩ := reopenState_none_total
  have hrs_eq : rs = rs0 := hrs.symm.trans hrs0
  subst hrs_eq
  have hka_detail : row1.reports.close = conn.CloseReport.Aborted ∧
      ∃ w tv : U32,
        w.val = (if row.incarnation.send.iss.val < row.incarnation.send.max.val
          then row.incarnation.send.max.val % 4294967296 else 0) ∧
        UInt32.ofNat tv.val = UInt32.ofNat bumpedRow.now.val + UInt32.ofNat row.send_cold.ts_offset.val ∧
        row1.reset = conn.Reset.Owed row.incarnation.ends w (row.settings.tos &&& 252#u8)
          row.settings.hop_limit
          (match row.incarnation.agreed.stamps with | .On => true | .Off => false)
          (match row.incarnation.agreed.stamps with | .On => tv | .Off => 0#u32)
          0#u32 := by
    rcases hbranch with ⟨hut_or_far, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hrc, hw_ex⟩
    · exfalso
      rcases hut_or_far with ⟨_, _, hlt, _, _, _, _, _⟩ | ⟨_, _, _, _, _, huna_lt, _⟩
      · rw [show bumpedRow.incarnation.user_timeout_at = seq.FAR from hut_far] at hlt
        exact absurd hlt (lt_irrefl _)
      · rw [show bumpedRow.incarnation.send.max = bumpedRow.incarnation.send.una from hmax] at huna_lt
        exact absurd huna_lt (lt_irrefl _)
    · exact ⟨hrc, hw_ex⟩
  obtain ⟨hclose_rep, w, tv, hwv, htvv, hreset_eq⟩ := hka_detail
  have hst : row1.state = .Closed := by rw [hrow]
  have hpend : row1.reports.pending = true := by rw [hrow]
  have hbound : row1.bound = row.bound := by rw [hrow]
  have hclk : row1.now.val ≤ s.clock.val := by
    rw [hrow]; exact bumped_le hnow (hRel.clock_inv.row_now_le at_ row hslot)
  have hbumped_now : bumpedRow.now.val = now.val := by
    have h1 := hRel.clock_inv.row_now_le at_ row hslot
    rw [hnow] at h1
    change (if row.now.val < now.val then now else row.now).val = now.val
    split_ifs <;> omega
  -- Extract record & RFC state of `row` before the close
  set nm := slotRecordId at_ row
  have hft4 := hS.slot_wf.connected
  obtain ⟨_, a2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, inc, hlast, hrmi, _⟩ := hft4 hft
  obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
  have hnm : nm ∈ names (toHostLog l) := hrmi.in_names
  have hmem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨net, hnet, hinc_mem_own, htr0⟩ := (hR.1 _ hnm).2.2.2.2.2.2.2.2 inc hmem
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = now.val := by
    rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ now.val := by
    rw [← hnow]; exact hci.host_time_le
  have htimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
  have hpair_eq := hrmi.pair_eq hft
  have hnet_info := network_of_endsToPair hpair_eq
  have hnet_eq : net = (match row.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
    rw [hnet_info.network_eq] at hnet; exact Option.some.inj hnet.symm
  -- Sequence number and timestamps for `<SEQ=SND.NXT><CTL=RST>`
  have hw_eq_nxt : UInt32.ofNat w.val = (sndState inc.agreed inc.proto).nxt := by
    by_cases hgt : row.send.iss.val < row.send.max.val
    · simp only [hgt, ↓reduceIte] at hwv
      have hsnd := hrmi.snd_sync hft hgt
      rw [hwv, hsnd.2.2.1]
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (row.send.max.val % 4294967296) % 4294967296 = row.send.max.val % 4294967296
      exact Nat.mod_mod _ _
    · simp only [hgt, ↓reduceIte] at hwv
      have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnosyn := (hrmi.unsent_syn_no_syns hft heq_im).1
      rw [hwv, sndState_init_of_ourSyns_nil inc.agreed inc.proto hnosyn]
      rfl
  set ts_p : Bool := match row.agreed.stamps with | .On => true | .Off => false
  set ts_v : U32 := match row.agreed.stamps with | .On => tv | .Off => 0#u32
  set ts_e : U32 := 0#u32
  set ts_opt : Option (UInt32 × UInt32) :=
    match row.agreed.stamps with
    | .On => some (UInt32.ofNat tv.val, UInt32.ofNat ts_e.val)
    | .Off => none
  have hts_val : ∀ tv0 te0, ts_opt = some (tv0, te0) →
      tv0 = (tcpLocalConfigOf config.receive_bytes deviceMtu key).tsValue net
        inc.pair.localSocket.port inc.pair.remoteSocket.port now.val := by
    intro tv0 te0 hts_eq
    cases hstmp : row.agreed.stamps with
    | Off => simp [ts_opt, hstmp] at hts_eq
    | On =>
      simp only [ts_opt, hstmp, Option.some.injEq, Prod.mk.injEq] at hts_eq
      obtain ⟨rfl, -⟩ := hts_eq
      have hoff := hRows.ts_offset_sync at_ row hslot hft (Or.inl hstmp)
      dsimp only at hoff
      have hoff' : row.send_cold.ts_offset.val =
          tcpTsOffset key net inc.pair.localSocket.port inc.pair.remoteSocket.port % 4294967296 := by
        rw [← hnet_info.local_port, ← hnet_info.remote_port] at hoff
        cases hnw : row.ends.network with
        | V4 l0 r0 => simp only [hnw] at hoff hnet_eq; rw [hnet_eq]; exact hoff
        | V6 l0 r0 => simp only [hnw] at hoff hnet_eq; rw [hnet_eq]; exact hoff
      apply UInt32.toNat_inj.mp
      rw [htvv, UInt32.toNat_add, LocalConfig.tsValue]
      simp only [tcpLocalConfigOf, id, Nat.zero_add, UInt32.toNat_ofNat', hbumped_now, hoff']
      omega
  have hts_clk : ts_opt.isSome = true →
      TsClockOk (tcpLocalConfigOf config.receive_bytes deviceMtu key).clock 0
        (bytesSent (proj (entries inc.log))) mslMs := by
    intro hsome
    cases hstmp : row.agreed.stamps with
    | Off => simp [ts_opt, hstmp] at hsome
    | On => exact tsClockOk_of_ts_sync config.receive_bytes key inc.proto (hrmi.ts_sync hft hstmp).2.2.2.1
  have hrto_far : row.incarnation.rtt.rto.val ≤ seq.FAR.val :=
    Nat.le_trans p9 (by rw [seq.FAR_val]; decide)
  obtain ⟨heo, hka_on, hut_none, hprobes, hrto_elapsed, habMay, hla0, htw0, -⟩ :=
    keep_alive_abort_due_true_rfc now hrmi hka_due hidle_on hka_eq helig hft hnot_tw hms hmax howed
      a2 (by rw [hmax]) (by rw [hmax]; omega) hS.slot_wf.keep_alive_probes_ok.1 hrto_far
  have hpl_ts : ts_opt.isSome = true →
      32 ≤ pathLimit ((tcpLocalConfigOf config.receive_bytes deviceMtu key).pathVersion net.version)
        (proj (entries inc.log)) := by
    intro hsome
    cases hstmp : row.agreed.stamps with
    | Off => simp [ts_opt, hstmp] at hsome
    | On =>
      have hne_ss : row.state ≠ .SynSent := by
        rcases helig with hs | hs | hs <;> intro h0 <;> rw [show row.state = row.incarnation.state from rfl, hs] at h0 <;> cases h0
      have hph_sync : TcpProtoSpec.phase inc.agreed inc.proto = .synchronized := by
        rw [hrmi.phase_eq]
        rcases helig with hs | hs | hs <;> simp [rowPhase, conn.Conn.state, hs]
      have hpeer : (TcpProtoSpec.peerSyn inc.proto).isSome = true := by
        unfold TcpProtoSpec.phase at hph_sync
        cases hp : (TcpProtoSpec.peerSyn inc.proto).isSome with
        | true => rfl
        | false =>
          have hest_f : TcpProtoSpec.established inc.agreed inc.proto = false := by
            simp [TcpProtoSpec.established, hp]
          simp only [hest_f, hp, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hph_sync
          split_ifs at hph_sync
      have hsyn_ack : (TcpProtoSpec.sndState inc.agreed inc.proto).synAcked = true :=
        keepAlivesUnanswered_pos_synAcked (Nat.lt_of_lt_of_le (by decide : 0 < 2) hprobes)
      have hest : TcpProtoSpec.established inc.agreed inc.proto = true := by
        simp [TcpProtoSpec.established, hpeer, hsyn_ack]
      have hags := hrmi.agreed_sync hft hne_ss
      have hOk := htr0.events_ok
      obtain ⟨p1, x1, hx1_mem, hx1_ts⟩ := agreedOk_tsOk_exists_sent_ts
        (fun pe hpe => (hOk pe hpe).1) hest
        (by simpa [conn.Conn.agreed, hstmp] using hags.2.2.2.1)
        (hags.2.2.2.2.2 hest)
      have hSendOk : TcpProtoSpec.SendOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key)
          inc.agreed p1 x1 := (hOk (p1, .sent x1) hx1_mem).2.2.2.2.2.2
      have h32 : 32 ≤ x1.bytes.length := encodes_timestamps_len hSendOk.1 hx1_ts
      have hmms_le : x1.bytes.length + x1.loc.ipOptionSize ≤
          TcpProtoSpec.mmsSFor ((tcpLocalConfigOf config.receive_bytes deviceMtu key).pathVersion net.version) p1 x1 :=
        hSendOk.2.2.2.2.1
      have hinit_le := mmsSFor_le_initial hOk hx1_mem
      have hdev : 32 ≤ tcpDeviceMms net.version deviceMtu.val := by
        have hpl := tcpLocalConfigOf_path_limits config.receive_bytes deviceMtu key
        cases hv : net.version with
        | v4 =>
          have h1 := hpl.1; simp only [TcpProtoSpec.pathLimit, List.foldl_nil] at h1
          rw [hv] at hmms_le hinit_le; omega
        | v6 =>
          have h1 := hpl.2; simp only [TcpProtoSpec.pathLimit, List.foldl_nil] at h1
          rw [hv] at hmms_le hinit_le; omega
      exact pathLimit_ge_32_of_room config.receive_bytes key net inc.proto hdev hrmi.path_room
  have hends_inc := hostReads_entries_ends_match_pair hR hnm inc hmem
  have hph_ne_start : phase inc.agreed inc.proto ≠ .start := by
    rw [hrmi.phase_eq]
    rcases helig with hs | hs | hs <;> simp [rowPhase, hs]
  have hports : ∀ pe ∈ (proj (entries inc.log)).filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
      pe = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) :=
    fun pe hpe => hostReads_proto_ports_match_pair hR hnm inc hmem hph_ne_start pe hpe
  have hlocal : (∀ y n, Entry.sent y n ∈ entries inc.log → n.localAddress = net.localAddress) ∧
      (∀ y n, Entry.received y n ∈ entries inc.log → n.localAddress = net.localAddress) := by
    have hnet_la : net.localAddress = inc.pair.localSocket.address := by
      rw [hnet_eq]; exact hnet_info.network_local
    refine ⟨fun y n hy => ?_, fun y n hy => ?_⟩
    · rw [hnet_la]; exact ((hends_inc _ hy).1 y n rfl).2.2
    · rw [hnet_la]; exact ((hends_inc _ hy).2 y n rfl).2.2
  set tx : Tx := abortRstTx net inc.pair.localSocket.port inc.pair.remoteSocket.port
    (sndState inc.agreed inc.proto).nxt now.val ts_opt
  set more : SendMore := abortRstMore net tcpEndpointConfig (entries inc.log)
  have htxf := abortRstTx_fields net inc.pair.localSocket.port inc.pair.remoteSocket.port
    (sndState inc.agreed inc.proto).nxt now.val ts_opt
  have hrst_tx : tx.seg.header.flags.rst = true := by rw [htxf.2.2.2.2.1]; decide
  have hsyn_tx : tx.seg.header.flags.syn = false := by rw [htxf.2.2.2.2.1]; decide
  obtain ⟨htr', hno', _, hNoReplies, hNoAbort, hret', hact'⟩ :=
    endpointTraceUntimed_and_noPending_append_ka_abort_rst
      (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened inc.pair.localSocket.port inc.pair.remoteSocket.port
      now.val ts_opt rfl htr0 hrmi.no_pending_obl htimes hrmi.not_ended hrmi.not_awaiting_rst
      hrmi.not_pending_abort hrmi.no_owed_rst hla0 htw0 habMay heo hka_on hut_none hprobes
      hrto_elapsed hports hlocal hts_val hts_clk hpl_ts
  -- Call-layer events & host-layer projection
  let es : List (CallsEv Msg) :=
    [.keepAliveAbortOwe now.val nm inc.pair tx more, .queueReport nm now.val .aborted]
  let E : List (Entry Msg) :=
    [.keepAliveExpired now.val, .sent tx more, .wire (.closed now.val .abort), .report now.val .aborted]
  let x1 : Tagged Msg := ⟨none, none, .entry (.keepAliveExpired now.val)⟩
  let x2 : Tagged Msg := ⟨some inc.pair, none, .entry (.sent tx more)⟩
  let x3 : Tagged Msg := ⟨some inc.pair, none, .entry (.wire (.closed now.val .abort))⟩
  let x4 : Tagged Msg := ⟨none, none, .entry (.report now.val .aborted)⟩
  let xs : List (Tagged Msg) := [x1, x2, x3, x4]
  have htx_upd : { tx with t := now.val } = tx := rfl
  have hes_host : toHostLog es = xs.map (HostEv.conn nm) := by
    simp [es, xs, x1, x2, x3, x4, toHostLog, htx_upd]
  have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ xs.map (HostEv.conn nm) := by
    rw [toHostLog_append, hes_host]
  have hxs_ev : xs.map (·.ev) = E.map Ev.entry := rfl
  set inc' := extendMany inc (E.map Ev.entry)
  have hent' : entries inc'.log = entries inc.log ++ E := by
    rw [extendMany_log, TcpLayerTopRecoverable.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry]
  have hprojE : proj E = [.sent tx, .closed now.val .abort] := rfl
  have hproto' : inc'.proto = inc.proto ++ [.sent tx, .closed now.val .abort] := by
    unfold Conn.proto
    rw [hent', show proj (entries inc.log ++ E) = proj (entries inc.log) ++ proj E from List.filterMap_append, hprojE]
  have hE_time : ∀ x ∈ xs, x.ev.time = some now.val := by
    intro x hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  have hE_open : ∀ x ∈ xs, x.ev.openCall = none := by
    intro x hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  have htx_ends : ∀ lp rp la, (Ev.entry (.sent tx more) : Ev Msg).ends = some (lp, rp, la) →
      lp = inc.pair.localSocket.port ∧ rp = inc.pair.remoteSocket.port ∧ la = inc.pair.localSocket.address := by
    intro lp rp la he
    simp only [Ev.ends, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨htxf.1, htxf.2.1, by simp [more, abortRstMore, hnet_eq]; exact hnet_info.network_local⟩
  have hE_tag : ∀ x ∈ xs, TagOk inc.pair x := by
    intro x hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact tagOk_none inc.pair (.keepAliveExpired now.val) rfl rfl rfl
    · exact tagOk_some_nonopen inc.pair (.sent tx more) htx_ends rfl
    · exact tagOk_some_nonopen inc.pair (.wire (.closed now.val .abort)) (fun _ _ _ h => by cases h) rfl
    · exact tagOk_none inc.pair (.report now.val .aborted) rfl rfl rfl
  have hE_evok : ∀ x ∈ xs, ∀ (cs₀ : Nat → List (Inc Msg)) P,
      EvOk (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsSAtOpen cs₀ P (HostEv.conn nm x) (tcpLocalConfigOf config.receive_bytes deviceMtu key).dropListenSynFin := by
    intro x hx cs₀ P
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> trivial
  have hfresh' : nextStart inc'.toConn = .fresh := by
    unfold nextStart
    rw [show inc'.toConn.proto = inc.proto ++ [.sent tx, .closed now.val .abort] from hproto',
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  have hend' : ended inc'.proto = true := by
    rw [hproto', show inc.proto ++ [.sent tx, .closed now.val .abort] = (inc.proto ++ [.sent tx]) ++ [.closed now.val .abort] by simp]
    exact ended_snoc_closed _ _ _
  have hiss' : (sndState inc.agreed inc'.proto).iss = (sndState inc.agreed inc.proto).iss := by
    rw [hproto', show inc.proto ++ [.sent tx, .closed now.val .abort] = (inc.proto ++ [.sent tx]) ++ [.closed now.val .abort] by simp,
      sndState_snoc_closed]
    unfold sndState; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [sndStep, hrst_tx]
  have hok' : inc'.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) := by
    refine ⟨net, hnet, fun e he => ?_, ?_⟩
    · simp only [inc', extendMany] at he
      rw [List.mem_append] at he
      rcases he with h_old | h_new
      · exact hinc_mem_own e h_old
      · simp only [E, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h_new
        rcases h_new with rfl | rfl | rfl | rfl <;> trivial
    · rw [hent']
      refine htr'.cookie_eq ?_
      show inc.own.any Ev.isRebuilt = (inc.own ++ E.map Ev.entry).any Ev.isRebuilt
      exact (TcpLayerCookie.any_isRebuilt_append (fun _ m => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; rfl)).symm
  have hre' : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (pre ++ [inc']) := by
    have hrec_nm := hR.1 nm hnm
    rw [hcs] at hrec_nm
    apply TcpLayerTopTimersTickReads.incReopens_extendMany hrec_nm.2.2.2.1 hrec_nm.2.1 hrec_nm.2.2.1
    · intro ev hev r h
      rw [TcpLayerTopTimersTickCloseInc.entries_map_entry, hprojE] at hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl <;> cases h
    · intro t0 hm
      rw [TcpLayerTopTimersTickCloseInc.entries_map_entry, hprojE] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h <;> cases h
    · exact hiss'
    · intro net0 hnet0
      have hnet_eq0 : net0 = net := Option.some.inj (hnet0.symm.trans hnet)
      subst hnet_eq0
      rw [show inc'.proto = proj (entries inc.log ++ E) from by unfold Conn.proto; rw [hent']]
      exact htr'.2.2.2.2.1
  have afterEnd (ys : List (Tagged Msg)) (endedRecord : ended (extendMany inc (ys.map (·.ev))).proto = true) :
      (stateOf (pre ++ [extendMany inc (ys.map (·.ev))]) (total pre + inc.own.length + ys.length)
        (awaitsAt nm (toHostLog l))).tcbs = [] := by
    simpa only [extendMany, List.length_append, List.length_map, Nat.add_assoc] using
      stateOf_ended_tcbs_empty pre (extendMany inc (ys.map (·.ev))) _ endedRecord
  have expiryProto : (extendLast inc x1.ev).proto = inc.proto := by
    show proj (entries (extendLast inc (.entry (.keepAliveExpired now.val))).log) = _
    rw [entries_extendLast_entry, TcpLayerTopDataRfc.proj_append]
    rw [show proj ([Entry.keepAliveExpired now.val] : List (Entry Msg)) = [] from rfl,
      List.append_nil]
    rfl
  have htcb : ∀ ys, ys <+: xs → ys ≠ [] → ∀ p,
      p ∈ (stateOf (pre ++ [extendMany inc (ys.map (·.ev))]) (total pre + inc.own.length + ys.length)
        (awaitsAt nm (toHostLog l))).tcbs →
      p ∈ (stateOf (pre ++ [inc]) (total pre + inc.own.length) (awaitsAt nm (toHostLog l))).tcbs := by
    intro ys hys hne_ys p hp
    cases ys with
    | nil => exact absurd rfl hne_ys
    | cons a ys1 =>
      cases ys1 with
      | nil =>
        obtain ⟨tail, htail⟩ := hys
        simp only [xs, List.cons_append, List.nil_append, List.cons.injEq] at htail
        obtain ⟨rfl, -⟩ := htail
        have h1 : extendMany inc ([x1].map (·.ev)) = extendLast inc x1.ev := rfl
        rw [h1] at hp
        exact stateOf_same_proto_tcbs pre inc x1.ev _ expiryProto hrmi.not_ended
          (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (hnoR := fun _ h => by cases h) p (by simpa using hp)
      | cons b ys2 =>
        cases ys2 with
        | nil =>
          obtain ⟨tail, htail⟩ := hys
          simp only [xs, List.cons_append, List.nil_append, List.cons.injEq] at htail
          obtain ⟨rfl, rfl, -⟩ := htail
          set inc1 := extendLast inc x1.ev
          have h12 : extendMany inc ([x1, x2].map (·.ev)) = extendLast inc1 x2.ev := by
            simp [extendMany, extendLast, inc1]
          have hlen1 : inc1.own.length = inc.own.length + 1 := by simp [inc1, extendLast]
          rw [h12, show total pre + inc.own.length + ([x1, x2] : List (Tagged Msg)).length =
            total pre + inc1.own.length + 1 by simp [hlen1]; omega] at hp
          have hp1 := stateOf_snoc_abortRst_tcbs pre inc1 tx more (awaitsAt nm (toHostLog l))
            hsyn_tx hrst_tx (by rw [show inc1.proto = inc.proto from expiryProto]; exact hrmi.not_ended) (by rw [show inc1.proto = inc.proto from expiryProto]; exact hrmi.not_awaiting_rst) p hp
          exact stateOf_same_proto_tcbs pre inc x1.ev _ expiryProto hrmi.not_ended
            (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (hnoR := fun _ h => by cases h) p (by simpa [hlen1, Nat.add_assoc] using hp1)
        | cons c0 ys3 =>
          cases ys3 with
          | nil =>
            obtain ⟨tail, htail⟩ := hys
            simp only [xs, List.cons_append, List.nil_append, List.cons.injEq] at htail
            obtain ⟨rfl, rfl, rfl, -⟩ := htail
            exfalso
            let ext := extendMany inc ([x1, x2, x3].map (·.ev))
            have hend3 : ended ext.proto = true := by
              have hp3 : ext.proto = (inc.proto ++ [.sent tx]) ++ [.closed now.val .abort] := by
                show proj (entries (inc.carried ++ (inc.own ++ [x1.ev, x2.ev, x3.ev]))) = _
                rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
                simp [proj, List.filterMap_append, Entry.event?, x1, x2, x3, List.append_assoc]
                rfl
              rw [hp3]; exact ended_snoc_closed _ _ _
            rw [afterEnd [x1, x2, x3] hend3] at hp
            cases hp
          | cons d ys4 =>
            cases ys4 with
            | nil =>
              obtain ⟨tail, htail⟩ := hys
              simp only [xs, List.cons_append, List.nil_append, List.cons.injEq] at htail
              obtain ⟨rfl, rfl, rfl, rfl, -⟩ := htail
              exfalso
              change _ ∈ (stateOf (pre ++ [extendMany inc (xs.map (·.ev))])
                (total pre + inc.own.length + xs.length) (awaitsAt nm (toHostLog l))).tcbs at hp
              rw [afterEnd xs (by rw [hxs_ev]; exact hend')] at hp
              cases hp
            | cons _ _ =>
              exfalso
              have hlen_le := hys.length_le
              simp [xs] at hlen_le
              omega
  have ordinary : ∀ x ∈ xs, ∀ u, x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro x hx u
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [x1, x2, x3, x4]
  have context : inc'.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l ++ xs.map (HostEv.conn nm)) (csAppend cs nm pre inc (E.map Ev.entry)) nm inc')
      (hostHandedOff (toHostLog l ++ xs.map (HostEv.conn nm)) (csAppend cs nm pre inc (E.map Ev.entry)) nm inc') := by
    have reads := hR.1 nm hnm
    have count : (subLog nm (toHostLog l)).length = total pre + inc.own.length := by
      have len := congrArg List.length reads.ownEvents
      rw [hcs] at len
      simpa [total] using len
    refine TcpLayerTopRecoverable.incOk_extendOwn_no_receive (evs := E.map Ev.entry) hcs
      (by simp [csAppend, inc']) reads rfl rfl rfl rfl rfl
      (by intro r m; simp [E, entries]) hRows.handOffs_complete ?_ ?_ hok'
    · intro j donor x u y outside found closes _
      rw [List.getElem?_append_right outside] at found
      obtain ⟨tag, member, same⟩ := List.mem_map.mp (List.mem_of_getElem? found)
      obtain rfl := (HostEv.conn.inj same).2
      exact (ordinary tag member u closes).elim
    · intro j n
      by_cases named : n = nm
      · subst n
        rw [show csAppend cs nm pre inc (E.map Ev.entry) nm = pre ++ [inc'] by simp [csAppend, inc'], hcs]
        unfold inc'
        apply current_key_extendMany
        rw [← count]
        exact TcpLayerTopRecoverable.subLog_take_length_le nm (toHostLog l) j
      · simp [csAppend, named]
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) (csAppend cs nm pre inc (E.map Ev.entry)) (tcpCookieTags cookieKey) := by
    rw [hhost_eq]
    have h1 := hostReads_append_entries hR hnm hcs xs hhost_t hE_time hE_tag hE_open hE_evok
      (notRebuilt := fun x hx en h => by
        have inEvs : x.ev ∈ xs.map (·.ev) := List.mem_map_of_mem hx
        rw [hxs_ev, h] at inEvs
        simp at inEvs)
      (fun _ => by rw [hxs_ev]; exact hfresh') htcb
      hRows.handOffs_complete ordinary
      (by rw [hxs_ev]; exact TcpLayerTopRecoverable.HandoffIssChange.of_eq hiss')
      (by rw [hxs_ev]; exact context) (by rw [hxs_ev]; exact hre')
    simpa only [hxs_ev] using h1
  -- SlotUpdate & Frame
  let s' : Tcp M Bf Rn Rw Ow := raiseFlags row1 { s with rows := back (some row1) }
  have hup : SlotUpdate mem s s' at_ row1 := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hcases := slot_cases hup hslot
  have hother_slot : ∀ j r, j ≠ at_ → SlotSome mem s j r → slotRecordId j r ≠ nm := fun j r hj _ heq =>
    hj (slotRecordId_eq_iff heq)
  have hrow_at : ∀ r, SlotSome mem s at_ r → r = row := fun r hs => by
    obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr2⟩ := hslot
    exact Option.some.inj (ok_inj (hr1.symm.trans hr2))
  have hnew_slot : ∀ j r, SlotSome mem s j r → j ≠ at_ → SlotSome mem s' j r :=
    fun j r hs hj => (hcases j r).2 (Or.inr ⟨hj, hs⟩)
  set cs' := csAppend cs nm pre inc (E.map Ev.entry)
  have hcs'_ne : ∀ n, n ≠ nm → cs' n = cs n := fun n hn => by simp [cs', csAppend, hn]
  have hcs'_nm : cs' nm = pre ++ [inc'] := by simp [cs', csAppend, inc']
  have hgen1 : row1.generation = row.generation := by rw [hrow]
  have hends1 : row1.ends = row.ends := by rw [hrow]
  have hid : slotRecordId at_ row1 = nm := by simp only [nm, slotRecordId, hgen1]
  have hslot1 : SlotInv laws config key cookieKey deviceMtu cs' (l ++ es) s'.clock s'.reports_owed s'.advice_owed at_ row1 := by
    refine slotInv_after_discard (now := now)
      (reports := { row.reports with close := .Aborted, pending := true }) row1.reset hS hft ?_ ?_
    · conv_lhs => rw [hrow]
      rw [hclose_rep, ← hrs0, conn.ReopenState.NONE_eq]
      rfl
    · rw [hup.clock]
      exact hclk
  have hxopen : ∀ x ∈ xs, x.ev.isOpen = false := by
    intro x hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  have hxtime : ∀ x ∈ xs, x.ev.time = some s.clock.val := by
    intro x hx; rw [hnow]; exact hE_time x hx
  have hsilent : ∀ e ∈ es, e.below = [] ∧ e.above = [] ∧ e.up = [] ∧ e.down = [] := by
    intro e he
    simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have htime : ∀ e ∈ es, e.time = some s.clock.val := by
    intro e he
    simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> (rw [hnow]; rfl)
  have hL : toHostLog (l ++ es) = toHostLog l ++ xs.map (HostEv.conn nm) := hhost_eq
  have hnames : ∀ n, n ∈ names (toHostLog (l ++ es)) → n ∈ names (toHostLog l) := by
    intro n hn
    rw [hL, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
    rcases hn with hn | hn
    · exact hn
    · rw [names_conns hn]; exact hnm
  -- HostQueueInv
  obtain ⟨ost, host, hq1, hq2, hq3, hq4, hq5⟩ := hq.owed_match
  have host' : owedState (l ++ es) =
      some { ost with aborts := ost.aborts ++ [(nm, .conn inc.pair.localSocket.address inc.pair.remoteSocket.address tx more)] } := by
    unfold owedState at host ⊢
    rw [owedFrom_append, host]
    rfl
  have howed_item : OwedItemMatches
      (abortResetOwed row.incarnation.ends w (row.settings.tos &&& 252#u8)
        row.settings.hop_limit ts_p ts_v ts_e)
      (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address tx more) := by
    unfold OwedItemMatches abortResetOwed
    dsimp only
    obtain ⟨_, _, _, _, _, _, _, hds, httl, _⟩ := hrmi.settings_sync
    refine
      { source := hnet_info.local_address
        destination := hnet_info.remote_address
        diffserv := ?_
        ttl := ?_
        source_port := ?_
        destination_port := ?_
        sequence := ?_
        acknowledgment := ?_
        flags := ?_
        window := ?_
        urgent := ?_
        payload := ?_
        options := ?_
        bytes := ?_
        dont_fragment := ?_
        ect := ?_
        encodes := ?_ }
    · change (row.settings.tos &&& 252#u8).val / 4 = diffservNow tcpEndpointConfig (entries inc.log)
      rw [hds]; exact tos_mask_div4 row.settings.tos
    · intro v hv
      change row.settings.hop_limit = some v at hv
      change v.val = ttlNow tcpEndpointConfig (entries inc.log)
      rw [show row.hop_limit = row.settings.hop_limit from rfl, hv] at httl
      exact httl.symm
    · rw [htxf.1, hnet_info.local_port]
    · rw [htxf.2.1, hnet_info.remote_port]
    · rw [htxf.2.2.1, hw_eq_nxt]
    · rw [htxf.2.2.2.1]; rfl
    · rw [htxf.2.2.2.2.1]; have : arrive.RST = 4#u8 := by rewrite [arrive.RST_eq]; rfl
      rw [this]; rfl
    · exact htxf.2.2.2.2.2.1
    · exact htxf.2.2.2.2.2.2.1
    · exact htxf.2.2.2.2.2.2.2.2
    · rw [htxf.2.2.2.2.2.2.2.1]
      cases hstmp : row.agreed.stamps <;> simp [ts_opt, ts_p, ts_v, ts_e, hstmp]
    · change WireRoundTrip.encode net tx.seg = _
      rw [hnet_eq]; rfl
    · rfl
    · change false = (((row.settings.tos &&& 252#u8).val % 4 == 2) || ((row.settings.tos &&& 252#u8).val % 4 == 1))
      have h0 : (row.settings.tos &&& 252#u8).val % 4 = 0 := by
        let a : BitVec 8 := row.tos.bv
        let b : BitVec 8 := (252#u8).bv
        let c : BitVec 8 := (3#u8).bv
        have h1 : (a &&& b) &&& c = 0#8 := by
          rw [BitVec.and_assoc]
          have : b &&& c = 0#8 := by decide
          rw [this, BitVec.and_zero]
        have h2 : ((a &&& b) &&& c).toNat = 0 := by rw [h1]; rfl
        rw [BitVec.toNat_and] at h2
        have hc3 : c.toNat = 3 := by decide
        rw [hc3] at h2
        have h3 : (a &&& b).toNat &&& 3 = (a &&& b).toNat % 4 := by
          simpa using (Nat.and_two_pow_sub_one_eq_mod (a &&& b).toNat 2)
        change (a &&& b).toNat % 4 = 0
        rw [← h3]; exact h2
      rw [h0]; rfl
    · have h1 := abortRstTx_encodes net inc.pair.localSocket.port inc.pair.remoteSocket.port
        (sndState inc.agreed inc.proto).nxt now.val ts_opt
      change Encodes net tx.seg tx.bytes at h1
      rwa [hnet_eq] at h1
  have hlive_nr : row.reset = conn.Reset.None := hS.live_no_reset hlive
  have hnot_in_ab : nm ∉ ost.aborts.map Prod.fst := by
    intro hmem_ab
    obtain ⟨⟨n0, en0⟩, hmem0, hn0⟩ := List.mem_map.mp hmem_ab
    dsimp only at hn0; subst hn0
    obtain ⟨j, rj, _, _, _, _, _, _, _, hslj, hidj, hrstj, -⟩ := hq4 nm en0 hmem0
    by_cases hji : j = at_
    · subst hji
      rw [hrow_at rj hslj, hlive_nr] at hrstj
      cases hrstj
    · exact hother_slot j rj hji hslj hidj
  have hnone_rep : row.reports.close = .None := hS.live_no_close_report hlive
  have hcr : CloseReportOf conn.CloseReport.Aborted Report.aborted := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hrpr := rowPendingReports_closed (fresh := false) hcr hnone_rep hclose_rep
    (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow]; exact (Bool.or_false _).symm)
  have hprs := closeEvs_prs (row0 := row) (row1 := row1) (l := l) (es := es) (fresh := false)
    (fun prs => by simp [es]; rfl)
    (closeReport_slot hcr) (closeReport_not_live hcr hnone_rep) (closeReport_ne_r1 hcr) hrpr
  have postOwed : HostOwedMatch mem laws s' (l ++ es) := by
    refine ⟨_, host', by rw [hup.owed_len]; exact hq1,
      fun k hk => by rw [hup.owed_len] at hk; rw [hup.owed, hup.owed_start]; exact hq2 k hk,
      ?_, ?_, ?_⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hq3, List.nodup_singleton _, fun a ha b0 hb0 h0 => ?_⟩
      rw [List.mem_singleton] at hb0; subst hb0; subst h0; exact hnot_in_ab ha
    · intro n entry hmem_ab
      rw [List.mem_append, List.mem_singleton] at hmem_ab
      rcases hmem_ab with h0 | h0
      · obtain ⟨j, r0, ends, sq, tos, hop, tp, tv0, te0, hs0, hidr, hrs0, hm0⟩ := hq4 n entry h0
        by_cases hj : j = at_
        · subst hj
          rw [hrow_at r0 hs0, hlive_nr] at hrs0; cases hrs0
        · exact ⟨j, r0, ends, sq, tos, hop, tp, tv0, te0, hnew_slot j r0 hs0 hj, hidr, hrs0, hm0⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
        exact ⟨at_, row1, row.incarnation.ends, w, row.settings.tos &&& 252#u8,
          row.settings.hop_limit, ts_p, ts_v, ts_e, (hcases at_ row1).2 (Or.inl ⟨rfl, rfl⟩),
          hid, hreset_eq, howed_item⟩
    · intro j r ends sq tos hop tp tv0 te0 hs hrs0
      rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
      · rw [hreset_eq] at hrs0; cases hrs0
        rw [hid]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), howed_item⟩
      · obtain ⟨en0, hmem0, hm0⟩ := hq5 j r ends sq tos hop tp tv0 te0 hs0 hrs0
        exact ⟨en0, List.mem_append_left _ hmem0, hm0⟩
  have hnsd : ∀ y m, (inc'.start = .reopened ∧ inc'.carried.getLast? = some (.entry (.received y m))) →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false :=
    fun y m h0 => hRows.reopen_no_syn_data nm hnm inc hmem y m h0
  have hlsc : nextStart inc'.toConn = .listen →
      proj (entries (startPrefix inc'.agreed inc'.log)) = [] :=
    fun h0 => by rw [hfresh'] at h0; cases h0
  have hasw : crossingSyns inc'.proto = false →
      (∀ s1 ∈ ourSyns inc'.proto, ∀ s2 ∈ ourSyns inc'.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc'.proto, ∀ s2 ∈ peerSyns inc'.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro hc
    have hos : ourSyns inc'.proto = ourSyns inc.proto := by
      rw [hproto', show inc.proto ++ [.sent tx, .closed now.val .abort] = (inc.proto ++ [.sent tx]) ++ [.closed now.val .abort] by simp,
        ourSyns_snoc_closed]
      unfold ourSyns
      rw [show txs (inc.proto ++ [.sent tx]) = txs inc.proto ++ [tx] by simp [txs, List.filterMap_append, Event.tx?]]
      have his : tx.seg.isSyn = false := by unfold Segment.isSyn; exact hsyn_tx
      simp [List.filter_append, List.map_append, his]
    have hrxs' : rxs inc'.proto = rxs inc.proto := by
      rw [hproto']; simp [rxs, List.filterMap_append, Event.rx?]
    have hps : peerSyns inc'.proto = peerSyns inc.proto := by
      rw [hproto', show inc.proto ++ [.sent tx, .closed now.val .abort] =
        (inc.proto ++ [.sent tx]) ++ [.closed now.val .abort] by simp,
        TcpLayerTopTimersTickCloseInc.peerSyns_snoc_closed]
      exact TcpLayerTopCloseAbort.peerSyns_snoc_nonrx _ _ (fun _ impossible => by cases impossible)
    have hcr : crossingSyns inc'.proto = crossingSyns inc.proto := by
      unfold crossingSyns; rw [hos, hrxs']
    rw [hcr] at hc; rw [hos, hps]
    exact hRows.all_syns_ws nm hnm inc hmem hc
  have hwire : NoWireClose (toHostLog es) := by
    rw [hes_host]
    apply NoWireClose.taggedList
    intro tag member t0 hcl
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> cases hcl
  have hwire_nrc : NoRttClearLog (toHostLog es) := by
    rw [hes_host]
    apply NoRttClearLog.taggedList
    intro tag member t0 hrc
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> cases hrc
  have hback_act : ∀ j r' c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j r' c →
      j ≠ at_ ∧ slotRecordId j r' ≠ nm ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c := by
    intro j r' c ha
    rcases (hcases j r').1 ha.1 with ⟨rfl, rfl⟩ | ⟨hj, hs⟩
    · exact False.elim (ha.2.1 hst)
    · have hid_ne : slotRecordId j r' ≠ nm := hother_slot j r' hj hs
      have hlast' : (cs (slotRecordId j r')).getLast? = some c := by
        simpa only [cs', csAppend, ite_eq_right hid_ne] using ha.2.2.1
      exact ⟨hj, hid_ne, hs, ha.2.1, hlast',
        rmi_last_of_slot (slotInv_of_invs hci hq hRows oldNotBefore oldDue hs) ha.2.1 hlast'⟩
  have honTime (nextClock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ es))
      (nextQueue : HostQueueInv mem laws s' (l ++ es))
      (nextRows : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es)) :
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val := by
    refine TcpLayerTopCloseHelpers.onTime_of_close_abort_step hci hR hRows nextClock nextQueue hR' nextRows
      (by rw [hnow]) (by rw [hup.clock, hnow]) ⟨hslot, hlive, hlast, hrmi⟩ hcs hcs'_nm hcs'_ne
      hnames rfl (fun j r' c ha => Or.inr (hback_act j r' c ha))
      (Or.inr ⟨[.sent tx, .closed now.val .abort], hproto',
        (fun e he rx h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> cases h),
        (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> rfl),
        List.cons_ne_nil _ _, hend'⟩)
      (by
        intro ev member ti err
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> intro h0 <;> cases h0)
  obtain ⟨after, found, foundReads, foundRows, foundNotBefore, foundDue, other, same⟩ :=
    rel_of_slot_update_log
      (stillReopen := fun live => (live hst).elim)
      (ordinary := by
        intro n tag u member impossible
        rw [hes_host] at member
        obtain ⟨x, present, same⟩ := List.mem_map.mp member
        obtain rfl := (HostEv.conn.inj same).2
        simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at present
        rcases present with rfl | rfl | rfl | rfl <;> cases impossible)
      (hdtw := fun _ _ live _ => absurd hst live)
      (recordsFit := fun found => found = cs') hRel hslot hup raiseFlags_ro raiseFlags_ao
      hgen1 hends1 hbound (Or.inr postOwed) hlive (Or.inr hst)
      (fun live => (live hst).elim) hes_host hwire hwire_nrc hxopen hxtime
      (SlotLogObservation.silent hRel.kept hsilent) htime
      (fun same => by rw [hreset_eq, hlive_nr] at same; cases same)
      hprs ⟨fun _ => List.ne_nil_of_mem ((hrpr .aborted).2 (Or.inl rfl)), fun _ => hpend⟩
      hR hRows oldNotBefore oldDue (by
        intro _
        refine ⟨cs', inc', hR', hcs'_ne, ⟨pre, inc, hcs, hcs'_nm, rfl, rfl, rfl, rfl⟩, hnsd, hlsc, hasw, hslot1,
          fun _ timed => ⟨hend', ⟨net, hnet, by unfold Conn.proto; rw [hent']; exact hNoReplies,
            by unfold Conn.proto; rw [hent']; exact hNoAbort, fun _ => hend',
            by rw [hent']; exact (by exact_flag hno'), fun _ => Or.inr hend', fun _ => hend',
            by rw [hent']; exact hret', by rw [hent']; exact hact'⟩, timed hend'⟩, fun live => (live hst).elim, rfl⟩)
  subst found
  exact ⟨es, after,
    TcpLayerTopTimersTickShared.at_of_time_list _ (fun e he => (htime e he).trans (congrArg Option.some (congrArg UScalar.val hnow))),
    fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩,
    hgen1, hends1, hst, cs', foundReads, foundRows, foundNotBefore, foundDue, other,
    honTime after.clock_inv after.host_queue foundRows⟩

#print axioms tick_row_ka_abort_rel_with_timing

end

end TcpLayerTopTimersTickCloseKa
