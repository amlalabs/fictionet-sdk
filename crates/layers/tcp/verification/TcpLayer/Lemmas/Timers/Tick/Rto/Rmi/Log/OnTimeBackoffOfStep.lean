import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.SynExpiry
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRtoRmiQuiet (cwOpt)
open TcpLayerTopTimersUserTimeout (IsNonWireTxRx)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoRmiLog

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M : Type}

/-! # Phase 4 (`TcpLayerTopTimersTickRtoRmiLog`): the endpoint log after an RTO backoff

An RTO backoff appends `rtoBackoffEntries t cong cr na rep` to a connection's endpoint
log: `.timerExpired t`, then (each optional) `.congestion t c`, `.wire (.cwndReduced t)`,
`.negativeAdvice t` and `.report t .excessiveRetransmission`. This module gives the
value, after those entries, of every endpoint-log function `RowMatchesInc` reads:
the application calls (`lastCall`, `sendStream`, ...) are unchanged, the
retransmission timeout resets the duplicate-ACK count and fast recovery and ends the
loss episode (RFC 5681 §3.1, §4.3), the RTO state is the one after the expiry
(RFC 6298 §5.5), and the stall of the oldest outstanding position is unchanged
(RFC 9293 §3.8.3).
-/

/-- The entries of an RTO backoff after its `.timerExpired`. -/
def backoffRest (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) : List (Entry M) :=
  (match cong with | some c => [Entry.congestion t c] | none => []) ++
  (if cr then [Entry.wire (Event.cwndReduced t)] else []) ++
  (if na then [Entry.negativeAdvice t] else []) ++
  (if rep then [Entry.report t .excessiveRetransmission] else [])

theorem rtoBackoffEntries_eq (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    (rtoBackoffEntries t cong cr na rep : List (Entry M)) =
      Entry.timerExpired t :: backoffRest t cong cr na rep := by
  cases cong <;> rfl

theorem append_backoff_eq (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    tr ++ rtoBackoffEntries t cong cr na rep = (tr ++ [Entry.timerExpired t]) ++ backoffRest t cong cr na rep := by
  rw [rtoBackoffEntries_eq, List.append_assoc]; rfl

/-- When the expiry does not represent a congestion loss, the timer,
advice and report entries preserve the CUBIC avoidance bounds. -/
theorem cubicCaBounds_quiet_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (na rep : Bool)
    (quiet : ((earliestOutstanding a (proj tr)).isSome && !zeroWindowRegime a (proj tr)) = false) :
    cubicCaBounds a (tr ++ rtoBackoffEntries t none false na rep) = cubicCaBounds a tr := by
  rw [append_backoff_eq]
  have timer : cubicCaBounds a (tr ++ [Entry.timerExpired t]) = cubicCaBounds a tr := by
    unfold cubicCaBounds
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [quiet]
  have negative (xs : List (Entry M)) :
      cubicCaBounds a (xs ++ [Entry.negativeAdvice t]) = cubicCaBounds a xs :=
    TcpLayerTopInv.cubicCaBounds_snoc_quiet _ _ _
      (fun _ _ impossible => by cases impossible)
      (fun _ _ impossible => by cases impossible)
      (fun _ impossible => by cases impossible)
  have reported (xs : List (Entry M)) :
      cubicCaBounds a (xs ++ [Entry.report t .excessiveRetransmission]) = cubicCaBounds a xs :=
    TcpLayerTopInv.cubicCaBounds_snoc_quiet _ _ _
      (fun _ _ impossible => by cases impossible)
      (fun _ _ impossible => by cases impossible)
      (fun _ impossible => by cases impossible)
  cases na <;> cases rep <;>
    simp only [backoffRest, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.append_nil, ← List.append_assoc, negative, reported, timer]

theorem restKind_of_mem {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} {e : Entry M}
    (h : e ∈ (backoffRest t cong cr na rep : List (Entry M))) : RestKind t e := by
  unfold backoffRest at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · cases cong with
    | none => simp at h
    | some c => simp at h; exact Or.inl ⟨c, h⟩
  · cases cr <;> simp at h; exact Or.inr (Or.inl h)
  · cases na <;> simp at h; exact Or.inr (Or.inr (Or.inl h))
  · cases rep <;> simp at h; exact Or.inr (Or.inr (Or.inr h))

theorem mem_backoff {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} {e : Entry M}
    (h : e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M))) :
    e = Entry.timerExpired t ∨ RestKind t e := by
  rw [rtoBackoffEntries_eq, List.mem_cons] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (restKind_of_mem h)

theorem backoff_no_handoff {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} :
    ∀ u, Entry.wire (.closed u .handOff) ∉ (rtoBackoffEntries t cong cr na rep : List (Entry M)) := by
  intro u present
  rcases mem_backoff present with impossible | ⟨_, impossible⟩ | impossible |
    impossible | impossible <;> cases impossible

/-- A backoff begins with the timer's record. -/
theorem backoff_timer {p : Lookup.Pair AddressesRoutes.Address} {t : Nat} {cong : Option CongestionVars}
    {cr na rep : Bool} {going : Prop} (h : going) :
    TcpLayerTopInv.TimerFirst going
      ((rtoBackoffEntries t cong cr na rep).map (TcpLayerTopTimersTickReads.tickTag p)) :=
  ⟨by cases cong <;> cases cr <;> cases na <;> cases rep <;> rfl, fun _ => h⟩

/-- A backoff neither sends nor receives. -/
theorem backoff_oneWay {before : List Event} {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} :
    TcpLayerTopInv.OneWay before (proj (rtoBackoffEntries t cong cr na rep : List (Entry M))) := by
  refine .inl (List.any_eq_false.mpr fun e member => ?_)
  obtain ⟨entry, inside, event⟩ := List.mem_filterMap.mp member
  rcases mem_backoff inside with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> cases event
  exact Bool.false_ne_true

theorem backoff_nonTxRx {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} {e : Entry M}
    (h : e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M))) : IsNonWireTxRx e := by
  rcases mem_backoff h with rfl | hk
  · exact timerExpired_nonTxRx t
  · exact restKind_nonTxRx hk

/-! ## 3. Application calls -/

theorem filterMap_backoff {β : Type} (g : Entry M → Option β) {t : Nat}
    {cong : Option CongestionVars} {cr na rep : Bool}
    (hte : g (Entry.timerExpired t) = none) (hr : ∀ e, RestKind t e → g e = none) :
    (rtoBackoffEntries t cong cr na rep : List (Entry M)).filterMap g = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he
  rcases mem_backoff he with rfl | hk
  · exact hte
  · exact hr e hk

theorem filterMap_backoff_rev {β : Type} (g : Entry M → Option β) {t : Nat}
    {cong : Option CongestionVars} {cr na rep : Bool}
    (hte : g (Entry.timerExpired t) = none) (hr : ∀ e, RestKind t e → g e = none) :
    (rtoBackoffEntries t cong cr na rep : List (Entry M)).reverse.filterMap g = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he
  rw [List.mem_reverse] at he
  rcases mem_backoff he with rfl | hk
  · exact hte
  · exact hr e hk

theorem lastCall_backoff {α : Type} (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) (f : UserCall → Option α) :
    lastCall (tr ++ rtoBackoffEntries t cong cr na rep) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append,
    filterMap_backoff_rev _ rfl (by rintro e (⟨c, rfl⟩ | rfl | rfl | rfl) <;> rfl), List.nil_append]

theorem any_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) (g : Entry M → Bool)
    (hte : g (Entry.timerExpired t) = false) (hr : ∀ e, RestKind t e → g e = false) :
    (tr ++ rtoBackoffEntries t cong cr na rep).any g = tr.any g := by
  rw [List.any_append]
  have h : (rtoBackoffEntries t cong cr na rep : List (Entry M)).any g = false := by
    rw [List.any_eq_false]
    intro e he
    rcases mem_backoff he with rfl | hk
    · simp [hte]
    · simp [hr e hk]
  rw [h, Bool.or_false]

theorem openCall_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    (tr ++ rtoBackoffEntries t cong cr na rep).any Entry.openCall = tr.any Entry.openCall :=
  any_backoff tr t cong cr na rep _ rfl (by rintro e (⟨c, rfl⟩ | rfl | rfl | rfl) <;> rfl)

theorem abortCall_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    (tr ++ rtoBackoffEntries t cong cr na rep).any Entry.abortCall = tr.any Entry.abortCall :=
  any_backoff tr t cong cr na rep _ rfl (by rintro e (⟨c, rfl⟩ | rfl | rfl | rfl) <;> rfl)

theorem closeCall_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    (tr ++ rtoBackoffEntries t cong cr na rep).any Entry.closeCall = tr.any Entry.closeCall :=
  any_backoff tr t cong cr na rep _ rfl (by rintro e (⟨c, rfl⟩ | rfl | rfl | rfl) <;> rfl)

theorem sendStream_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    sendStream (tr ++ rtoBackoffEntries t cong cr na rep) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append,
    filterMap_backoff _ rfl (by rintro e (⟨c, rfl⟩ | rfl | rfl | rfl) <;> rfl), List.append_nil]

theorem receivedStream_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    receivedStream (tr ++ rtoBackoffEntries t cong cr na rep) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append,
    filterMap_backoff _ rfl (by rintro e (⟨c, rfl⟩ | rfl | rfl | rfl) <;> rfl), List.append_nil]

theorem written_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    written (tr ++ rtoBackoffEntries t cong cr na rep) = written tr := by
  unfold written; rw [sendStream_backoff]

theorem backoff_noSent {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} :
    ∀ e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M)), ∀ x m, e ≠ Entry.sent x m :=
  fun _ he x m => (backoff_nonTxRx he).1 x m

theorem sentNew_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    sentNew a (tr ++ rtoBackoffEntries t cong cr na rep) = sentNew a tr :=
  sentNew_append_noSent a _ tr backoff_noSent

theorem urgentEndOffset_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    urgentEndOffset (tr ++ rtoBackoffEntries t cong cr na rep) = urgentEndOffset tr := by
  unfold urgentEndOffset
  rw [foldl_prefixes_append_inert]
  intro e he p acc
  rcases mem_backoff he with rfl | ⟨c, rfl⟩ | rfl | rfl | rfl <;> rfl

/-! ## 4. Congestion state (RFC 5681 §3.1, §4.3) -/

theorem congestionNow_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    congestionNow (tr ++ rtoBackoffEntries t cong cr na rep) =
      (match cong with | some c => some c | none => congestionNow tr) := by
  unfold congestionNow
  rw [rtoBackoffEntries_eq]
  cases cong <;> cases cr <;> cases na <;> cases rep <;>
    simp [backoffRest, List.reverse_append, List.filterMap_append]

theorem dupAcks_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    dupAcks a (tr ++ rtoBackoffEntries t cong cr na rep) = 0 := by
  rw [append_backoff_eq]
  exact dupAcks_after_timer a tr t _ (fun _ he => restKind_of_mem he)

theorem inRecovery_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    inRecovery a (tr ++ rtoBackoffEntries t cong cr na rep) = false := by
  rw [append_backoff_eq]
  unfold inRecovery
  have hrest : ∀ e ∈ (backoffRest t cong cr na rep : List (Entry M)), RestKind t e :=
    fun _ he => restKind_of_mem he
  refine foldl_prefixes_append_inv _ _ (fun r => r = false) _ _ ?_ ?_
  · show List.foldl _ false (prefixes (tr ++ [Entry.timerExpired t])) = false
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]; rfl
  · intro ys1 e ys2 hsplit acc hacc
    have hd : dupAcks a ((tr ++ [Entry.timerExpired t]) ++ ys1) = 0 :=
      dupAcks_after_timer a tr t ys1 (fun x hx => hrest x (sub_of_split hsplit x hx))
    rcases hrest e (mem_of_split hsplit) with ⟨c, rfl⟩ | rfl | rfl | rfl
    · show (acc || fastRetransmitRecord a ((tr ++ [Entry.timerExpired t]) ++ ys1)) = false
      cases fast : fastRetransmitRecord a ((tr ++ [Entry.timerExpired t]) ++ ys1) with
      | false => simp [hacc]
      | true =>
        have three := dupAcks_three_of_fastRetransmitRecord a fast
        rw [hd] at three
        omega
    · exact hacc
    · exact hacc
    · exact hacc

theorem lossEpisode_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    lossEpisode a (tr ++ rtoBackoffEntries t cong cr na rep) = (none, prevAfterTimeout a tr) := by
  rw [append_backoff_eq]
  unfold lossEpisode
  rw [foldl_prefixes_append_inert]
  · rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · intro e he p acc
    rcases restKind_of_mem he with ⟨c, rfl⟩ | rfl | rfl | rfl <;> rfl

/-- The post-RTO recovery point after an RTO backoff: the timeout raises it
to SND.NXT when data is outstanding (RFC 6675 section 5.1); the entries after
it keep it. -/
theorem rtoRecoveryPoint_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    rtoRecoveryPoint a (tr ++ rtoBackoffEntries t cong cr na rep) =
      (if (earliestOutstanding a (proj tr)).isSome then
        match rtoRecoveryPoint a tr with
        | none => some (sndState a (proj tr)).nxt
        | some rp => some (if lt32 rp (sndState a (proj tr)).nxt then (sndState a (proj tr)).nxt
            else rp)
      else rtoRecoveryPoint a tr) := by
  rw [append_backoff_eq]
  unfold rtoRecoveryPoint
  rw [foldl_prefixes_append_inert]
  · rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · intro e he p acc
    rcases restKind_of_mem he with ⟨c, rfl⟩ | rfl | rfl | rfl <;> rfl

theorem rtoAfter_backoff (p : RtoProfile) (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    rtoAfter p a (tr ++ rtoBackoffEntries t cong cr na rep) = rtoAfter p a (tr ++ [Entry.timerExpired t]) := by
  rw [append_backoff_eq]
  unfold rtoAfter
  rw [foldl_prefixes_append_inert]
  intro e he q st
  have hk := restKind_of_mem he
  obtain ⟨cr', hcr⟩ := proj_snoc_rest hk q
  have hest : established a (proj (q ++ [e])) = established a (proj q) := by
    rw [hcr, TcpLayerTopTimersTickRtoRmiQuiet.established_cw]
  unfold rtoStep
  revert hest
  rcases hk with ⟨c, rfl⟩ | rfl | rfl | rfl <;> intro hest <;> dsimp only <;>
    simp only [hest, Bool.and_assoc, Bool.and_not_self, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]

theorem activeOpen_backoff {inc inc' : Inc M} {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool}
    (log : entries inc'.log = entries inc.log ++ rtoBackoffEntries t cong cr na rep) :
    activeOpen inc'.log = activeOpen inc.log :=
  TcpLayerSynExpiry.activeOpen_frame log (by cases cong <;> cases cr <;> cases na <;> cases rep <;> rfl)

open fictionet_layer_tcp TcpProtoSpec.HostCalls in
/-- After the expiry, the other backoff entries preserve its new deadline. -/
theorem syn_expiry_backoff {B E : Type} {row next : conn.Conn B E} {inc inc' : Inc M}
    {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool}
    (before : TcpLayerSynExpiry.Row row inc)
    (live : row.state ≠ .Closed) (connected : row.state ≠ .Listen)
    (log : entries inc'.log = entries inc.log ++ rtoBackoffEntries t cong cr na rep)
    (agreed : inc'.agreed = inc.agreed)
    (finite : row.timers.retransmit ≠ seq.FAR) (due : row.timers.retransmit.val ≤ t)
    (rto : (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).rto ≤ next.rtt.rto.val)
    (deadline : next.timers.retransmit.val = min (t + next.rtt.rto.val) seq.FAR.val) :
    TcpLayerSynExpiry.Row next inc' := by
  refine before.extend live connected log agreed (activeOpen_backoff log) fun _ past timer => ?_
  rw [agreed, log, rtoAfter_backoff] at rto
  obtain ⟨elapsed, rearmed⟩ := TcpLayerSynExpiry.expire past timer finite due rto (.inr deadline.ge)
  rw [append_backoff_eq]
  refine ⟨elapsed.append_nonexpiries (fun e he _ => ?_), rearmed.append_frame (fun e he _ => ?_) ?_⟩
  · rcases restKind_of_mem he with ⟨_, rfl⟩ | rfl | rfl | rfl <;> exact nofun
  · rcases restKind_of_mem he with ⟨_, rfl⟩ | rfl | rfl | rfl <;> exact id
  · rw [← append_backoff_eq, rtoAfter_backoff]

theorem wholeRto_backoff (p : RtoProfile) (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    TcpLayerRtoWhole.wholeRto p a (tr ++ rtoBackoffEntries t cong cr na rep) =
      TcpLayerRtoWhole.wholeRto p a (tr ++ [Entry.timerExpired t]) := by
  have same := rtoAfter_backoff p a tr t cong cr na rep
  rw [append_backoff_eq] at same ⊢
  refine TcpLayerRtoWhole.wholeRto_same same fun e member => ?_
  rcases restKind_of_mem member with ⟨c, rfl⟩ | rfl | rfl | rfl <;> rfl

theorem lastSend_backoff (p : RtoProfile) (a : Agreed) (tr : List (Entry M)) (y : UInt32) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    lastSend p a (tr ++ rtoBackoffEntries t cong cr na rep) y = lastSend p a tr y := by
  unfold lastSend
  rw [foldl_prefixes_append_inert]
  intro e he q acc
  rcases mem_backoff he with rfl | ⟨c, rfl⟩ | rfl | rfl | rfl <;> rfl

/-- The actual expiry starts timer recovery from the pre-timeout log. Its
congestion, reduction, advice and report entries keep that active bit. -/
theorem timerResentActive_backoff (a : Agreed) (tr : List (Entry M)) (y : UInt32)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    (timerResentPosition a (tr ++ rtoBackoffEntries t cong cr na rep) y).1 =
      let p := proj tr
      (earliestOutstanding a p).isSome && !zeroWindowRegime a p := by
  rw [rtoBackoffEntries_eq]
  change (timerResentPosition a (tr ++ ([.timerExpired t] ++ backoffRest t cong cr na rep)) y).1 = _
  rw [← List.append_assoc]
  unfold timerResentPosition
  rw [foldl_prefixes_append_inert]
  · change (timerResentPosition a (tr ++ [.timerExpired t]) y).1 = _
    rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_timerExpired]
  · intro e member before acc
    have all : e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M)) := by
      rw [rtoBackoffEntries_eq]
      exact List.mem_cons_of_mem _ member
    rcases mem_backoff all with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl
    · cases cong <;> cases cr <;> cases na <;> cases rep <;> simp [backoffRest] at member
    all_goals rfl

#print axioms timerResentActive_backoff

/-- An expiry can activate retransmission. Its timer and report events do not
record a resend at any outstanding position. -/
theorem timerResentPosition_backoff (a : Agreed) (tr : List (Entry M)) (y : UInt32)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    (timerResentPosition a (tr ++ rtoBackoffEntries t cong cr na rep) y).2 =
      (timerResentPosition a tr y).2 := by
  unfold timerResentPosition
  refine foldl_prefixes_append_inv _ _ (fun state : Bool × Bool => state.2 = _) _ _ rfl ?_
  intro before e after splitEntries state unchanged
  have present : e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M)) := by
    rw [splitEntries]
    exact List.mem_append_right _ List.mem_cons_self
  rcases mem_backoff present with rfl | ⟨c, rfl⟩ | rfl | rfl | rfl <;> exact unchanged

theorem resentByTimer_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    resentByTimer a (tr ++ rtoBackoffEntries t cong cr na rep) = resentByTimer a tr := by
  have sameOldest : earliestOutstanding a (proj (tr ++ rtoBackoffEntries t cong cr na rep)) =
      earliestOutstanding a (proj tr) := by
    rw [TcpLayerTopTimersTickRtoRmiQuiet.proj_backoff]
    simp only [earliestOutstanding, TcpLayerTopTimersTickRtoRmiQuiet.sndState_cw]
  unfold resentByTimer
  rw [sameOldest]
  split
  · rfl
  · exact timerResentPosition_backoff a tr _ t cong cr na rep

#print axioms timerResentPosition_backoff
#print axioms resentByTimer_backoff

/-- Outside a lone zero-window probe, an expiry's backoff entries put the last
reduction at the data sent before it (RFC 5681 section 3.1). -/
theorem lastReductionOffset_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool)
    (hnp : onlyZeroWindowProbeOutstanding a (proj tr) = false) :
    lastReductionOffset a (tr ++ rtoBackoffEntries t cong cr na rep) =
      some (sentNew a tr) := by
  rw [append_backoff_eq]
  unfold lastReductionOffset
  have hrest : ∀ e ∈ (backoffRest t cong cr na rep : List (Entry M)), RestKind t e :=
    fun _ he => restKind_of_mem he
  refine foldl_prefixes_append_inv _ _ (fun o => o = some (sentNew a tr)) _ _ ?_ ?_
  · show List.foldl _ none (prefixes (tr ++ [Entry.timerExpired t])) = some (sentNew a tr)
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    simp [hnp]
  · intro ys1 e ys2 hsplit acc hacc
    have hsn : sentNew a ((tr ++ [Entry.timerExpired t]) ++ ys1) = sentNew a tr := by
      rw [sentNew_append_noSent a ys1 _ (fun x hx => (restKind_nonTxRx
        (hrest x (sub_of_split hsplit x hx))).1)]
      exact sentNew_append_noSent a [Entry.timerExpired t] tr
        (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact fun _ _ h => by cases h)
    rcases hrest e (mem_of_split hsplit) with ⟨c, rfl⟩ | rfl | rfl | rfl
    · dsimp only
      rw [hsn]
      split
      · exact ite_some_of _ _ _ hacc
      · exact hacc
    · dsimp only
      split
      · exact congrArg some hsn
      · exact hacc
    · exact hacc
    · exact hacc

/-- A probe-only expiry with no congestion cut and no CWR record leaves
`lastReductionOffset` unchanged (RFC 3168 section 6.1.2). -/
theorem lastReductionOffset_backoff_probe (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (na rep : Bool)
    (hp : onlyZeroWindowProbeOutstanding a (proj tr) = true) :
    lastReductionOffset a (tr ++ rtoBackoffEntries t none false na rep) =
      lastReductionOffset a tr := by
  rw [append_backoff_eq]
  unfold lastReductionOffset
  have hrest : ∀ e ∈ (backoffRest t none false na rep : List (Entry M)),
      e = Entry.negativeAdvice t ∨ e = Entry.report t .excessiveRetransmission := by
    intro e he
    simp only [backoffRest, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_append] at he
    rcases he with h1 | h2
    · split at h1
      · left; exact List.mem_singleton.mp h1
      · cases h1
    · split at h2
      · right; exact List.mem_singleton.mp h2
      · cases h2
  refine foldl_prefixes_append_inv _ _ (fun o => o = lastReductionOffset a tr) _ _ ?_ ?_
  · show List.foldl _ none (prefixes (tr ++ [Entry.timerExpired t])) = lastReductionOffset a tr
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    simp [hp, lastReductionOffset]
  · intro ys1 e ys2 hsplit acc hacc
    rcases hrest e (mem_of_split hsplit) with rfl | rfl <;> exact hacc

theorem reducedThisWindow_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool)
    (hnp : onlyZeroWindowProbeOutstanding a (proj tr) = false) :
    reducedThisWindow a (tr ++ rtoBackoffEntries t cong cr na rep) = true := by
  unfold reducedThisWindow
  rw [lastReductionOffset_backoff a tr t cong cr na rep hnp, sentNew_backoff]
  simp

theorem reducedThisWindow_backoff_probe (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (na rep : Bool)
    (hp : onlyZeroWindowProbeOutstanding a (proj tr) = true) :
    reducedThisWindow a (tr ++ rtoBackoffEntries t none false na rep) =
      reducedThisWindow a tr := by
  unfold reducedThisWindow
  rw [lastReductionOffset_backoff_probe a tr t na rep hp, sentNew_backoff,
    TcpLayerTopTimersTickRtoRmiQuiet.proj_backoff]
  rfl

theorem stallQuiet_of_backoff {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} {e : Entry M}
    (h : e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M))) : StallQuiet e := by
  refine ⟨backoff_nonTxRx h, fun _ _ he => ?_, fun _ _ he => ?_, fun _ _ _ he => ?_⟩
  all_goals
    rcases mem_backoff h with rfl | ⟨c, rfl⟩ | rfl | rfl | rfl <;> cases he

/-- A report appended at the timer records the same outstanding position
whose stall had reached the delivery threshold. -/
theorem report_stall_backoff (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M))
    (y : UInt32) (t : Nat) (cong : Option CongestionVars) (cr na : Bool)
    (out : outstanding (sndState a (proj tr)) y = true)
    (hit : reached a tr y t (thresholds cfg a tr y).1 = true) :
    let after := tr ++ rtoBackoffEntries t cong cr na true
    ∃ k, sameStall a after y k after.length ∧
      reached a (after.take k) y t (thresholds cfg a (after.take k) y).1 = true ∧
      after[k]? = some (.report t .excessiveRetransmission) := by
  dsimp only
  let suffix : List (Entry M) := rtoBackoffEntries t cong cr na false
  let before := tr ++ suffix
  let report : Entry M := .report t .excessiveRetransmission
  have split : tr ++ rtoBackoffEntries t cong cr na true = before ++ [report] := by
    simp [before, suffix, report, rtoBackoffEntries_eq, backoffRest, List.append_assoc]
  rw [split]
  have takeBefore : (before ++ [report]).take before.length = before := List.take_left' rfl
  have entry : (before ++ [report])[before.length]? = some report := by
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have quiet : ∀ e ∈ suffix, StallQuiet e := fun _ mem => stallQuiet_of_backoff mem
  have unchanged : sndState a (proj before) = sndState a (proj tr) :=
    sndState_append_nonTxRx a suffix tr (fun e mem => (quiet e mem).1)
  have sndReport : sndState a (proj (before ++ [report])) = sndState a (proj before) := by
    apply sndState_append_nonTxRx
    intro e mem
    rw [List.mem_singleton] at mem
    subst e
    have inBackoff : report ∈ (rtoBackoffEntries t cong cr na true : List (Entry M)) := by
      rw [rtoBackoffEntries_eq]
      simp [backoffRest, report]
    exact backoff_nonTxRx inBackoff
  obtain ⟨threshold, _, _, reaches⟩ := stall_append cfg a y t suffix tr quiet out
  refine ⟨before.length, ⟨by simp, ?_, ?_⟩, ?_, entry⟩
  · intro l hlo hhi
    have length : (before ++ [report]).length = before.length + 1 := by simp
    rw [List.take_length, sndReport]
    by_cases atReport : l = before.length
    · rw [atReport, takeBefore, unchanged]
      exact ⟨out, rfl⟩
    · have atEnd : l = (before ++ [report]).length := by omega
      rw [atEnd, List.take_length, sndReport, unchanged]
      exact ⟨out, rfl⟩
  · intro l rx more hlo hhi received _ _
    have atReport : l = before.length := by
      simp only [List.length_append, List.length_singleton] at hhi
      omega
    rw [atReport, entry] at received
    change some (Entry.report t .excessiveRetransmission) = some (.received rx more) at received
    cases received
  · rw [takeBefore]
    change reached a (tr ++ suffix) y t (thresholds cfg a (tr ++ suffix) y).1 = true
    rw [threshold]
    exact reaches _ hit

/-- Appending an entry whose actual causal contribution is zero preserves
exactly the inclusive avoidance sum used by the row invariant. -/
theorem avoidance_sum_snoc_zero (a : Agreed) (tr : List (Entry M)) (e : Entry M) (i : Nat)
    (zero : (match e, congestionNow tr with
      | .congestion _ c, some pc =>
        if cubicOn tr = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a tr = true
        then c.cwnd - pc.cwnd else 0
      | _, _ => 0) = 0) :
    (let after := tr ++ [e]
     (((List.range after.length).filter (fun k => i < k ∧ k ≤ after.length - 1)).map fun k =>
       match after[k]?, congestionNow (after.take k) with
       | some (.congestion _ c), some pc =>
         if cubicOn (after.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a (after.take k) = true
         then c.cwnd - pc.cwnd else 0
       | _, _ => 0).sum) =
    (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a (tr.take k) = true
        then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum := by
  dsimp only
  simp only [List.length_append, List.length_singleton]
  apply sum_range_zero_extension
  · intro k before
    rw [List.getElem?_append_left before, List.take_append_of_le_length (Nat.le_of_lt before)]
  · intro k lower upper
    have same : k = tr.length := by omega
    subst k
    simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, List.take_left' rfl]
    cases e <;> cases pc : congestionNow tr <;> simp_all only [pc]

/-- The exact runtime timeout suffix contributes no new causal growth,
including its optional congestion record and all bookkeeping entries. -/
theorem avoidance_sum_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) (i : Nat) :
    (let after : List (Entry M) := tr ++ rtoBackoffEntries t cong cr na rep
     (((List.range after.length).filter (fun k => i < k ∧ k ≤ after.length - 1)).map fun k =>
       match after[k]?, congestionNow (after.take k) with
       | some (.congestion _ c), some pc =>
         if cubicOn (after.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a (after.take k) = true
         then c.cwnd - pc.cwnd else 0
       | _, _ => 0).sum) =
    (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a (tr.take k) = true
        then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum := by
  let total (q : List (Entry M)) :=
    (((List.range q.length).filter (fun k => i < k ∧ k ≤ q.length - 1)).map fun k =>
      match q[k]?, congestionNow (q.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (q.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a (q.take k) = true
        then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum
  let first := tr ++ [Entry.timerExpired t]
  let second := first ++ (match cong with | some c => [Entry.congestion t c] | none => [])
  let third := second ++ (if cr then [Entry.wire (.cwndReduced t)] else [])
  let fourth := third ++ (if na then [Entry.negativeAdvice t] else [])
  let fifth := fourth ++ (if rep then [Entry.report t .excessiveRetransmission] else [])
  have timer : total first = total tr := avoidance_sum_snoc_zero a tr _ i rfl
  have congestion : total second = total first := by
    cases cong with
    | none => exact congrArg total (List.append_nil first)
    | some c =>
      apply avoidance_sum_snoc_zero
      cases pc : congestionNow first <;> simp [first, pc, caGrowth_after_timer]
  have reduced : total third = total second := by
    cases cr with
    | false => exact congrArg total (List.append_nil second)
    | true => exact avoidance_sum_snoc_zero a second _ i rfl
  have advice : total fourth = total third := by
    cases na with
    | false => exact congrArg total (List.append_nil third)
    | true => exact avoidance_sum_snoc_zero a third _ i rfl
  have report : total fifth = total fourth := by
    cases rep with
    | false => exact congrArg total (List.append_nil fourth)
    | true => exact avoidance_sum_snoc_zero a fourth _ i rfl
  have full : tr ++ rtoBackoffEntries t cong cr na rep = fifth := by
    rw [append_backoff_eq]
    simp only [fifth, fourth, third, second, first, backoffRest, List.append_assoc]
  change total (tr ++ rtoBackoffEntries t cong cr na rep) = total tr
  rw [full, report, advice, reduced, congestion, timer]

/-- The actual timeout suffix preserves the existing avoidance budget through
all recovery states. -/
theorem rowAvoidanceHistory_backoff {B E : Type}
    (row after : fictionet_layer_tcp.conn.Conn B E) (inc : Inc TcpLayerTopInv.Msg)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool)
    (history : TcpLayerTopInv.rowAvoidanceHistory row inc)
    (una : after.send.una = row.send.una)
    (maximum : after.send.max = row.send.max)
    (round : after.congestion.round_end = row.congestion.round_end) :
    TcpLayerTopInv.rowAvoidanceHistory after
      (TcpLayerTopFrame.Inc.appendOwn inc ((rtoBackoffEntries t cong cr na rep).map Ev.entry)) := by
  unfold TcpLayerTopInv.rowAvoidanceHistory at history ⊢
  simp only [TcpLayerTopFrame.appendOwn_agreed, TcpLayerTopFrame.appendOwn_entries, entries_map_entry]
  intro i tx more within sent stream y lower upper occupied hstay
  have oldIndex : i < (entries inc.log).length := by
    by_contra notBefore
    have inSuffix : (rtoBackoffEntries (M := TcpLayerTopInv.Msg) t cong cr na rep)[i - (entries inc.log).length]? =
        some (.sent tx more) := by
      rwa [List.getElem?_append_right (by omega)] at sent
    exact backoff_noSent _ (List.mem_of_getElem? inSuffix) tx more rfl
  have oldSent : (entries inc.log)[i]? = some (.sent tx more) := by
    rwa [List.getElem?_append_left oldIndex] at sent
  have oldStream : streamSend inc.agreed (proj ((entries inc.log).take i)) tx.seg = true := by
    simpa only [List.take_append_of_le_length (Nat.le_of_lt oldIndex)] using stream
  rw [una] at lower
  rw [maximum] at upper
  have bound := history i tx more oldIndex oldSent oldStream y lower upper occupied (TcpLayerTopInv.stay_of_prefix (by simp) hstay)
  have sums := avoidance_sum_backoff inc.agreed (entries inc.log) t cong cr na rep i
  dsimp only at sums bound ⊢
  constructor
  · intro beyond
    have oldBeyond : row.congestion.round_end.val ≤ y := by rwa [round] at beyond
    refine Eq.trans ?_ (bound.1 oldBeyond)
    -- Compare the actual row matcher pointwise with the generic sum.
    convert sums using 1 <;>
      (congr 1
       apply List.map_congr_left
       intro k member
       clear bound sums history stream occupied oldSent oldStream within sent
       split <;> split <;> simp_all)
  · intro before
    have oldBefore : y < row.congestion.round_end.val := by rwa [round] at before
    refine Nat.le_trans ?_ ((bound.2 oldBefore).trans
      (maxSmssInRange_append_ge (entries inc.log) (rtoBackoffEntries t cong cr na rep) i))
    apply Nat.le_of_eq
    convert sums using 1 <;>
      (congr 1
       apply List.map_congr_left
       intro k member
       clear bound sums history stream occupied oldSent oldStream within sent
       split <;> split <;> simp_all)

#print axioms rowAvoidanceHistory_backoff

#print axioms avoidance_sum_snoc_zero
#print axioms avoidance_sum_backoff

theorem backoff_listenQuiet {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} :
    ∀ e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M)),
      (∀ t c, e ≠ Entry.user t c) ∧
        (∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r)) := by
  intro e he
  refine ⟨fun t' c h => ?_, fun ev hev => ?_⟩
  · rcases mem_backoff he with rfl | ⟨c', rfl⟩ | rfl | rfl | rfl <;> cases h
  · rcases mem_backoff he with rfl | ⟨c', rfl⟩ | rfl | rfl | rfl <;> simp [Entry.event?] at hev
    subst hev
    constructor
    · intro x hx; cases hx
    · intro r hr; cases hr

end

end TcpLayerTopTimersTickRtoRmiLog

namespace TcpLayerTopTimersTickRtoRmiLog

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

/-- The actual backoff frame preserves recoverability in the current host
form, including its existing deferred ACK credit. -/
theorem onTime_backoff_of_step
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l es : List (CallsEv Msg)} {h : List LayerEv} {i : Usize}
    {before after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc next : Inc Msg} {reduced : Bool}
    (relation : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (post : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (postReads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey))
    (postRows : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es))
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l es s.clock.val i before after init inc next)
    (clock : s'.clock = s.clock)
    (live : before.state ≠ .Closed) (state : after.state = before.state)
    (logged : next.proto = cwOpt reduced s.clock.val inc.proto)
    (atNow : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val es)
    (own : ∀ e ∈ es, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e)
    (noUnmatched : ∀ e ∈ es, ∀ t feedback, e ≠ .unmatchedIcmp t feedback) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es s.clock.val s.clock.val := by
  have extension : ∃ ext : List Event, next.proto = inc.proto ++ ext ∧
      (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx) ∧
      (∀ e ∈ ext, e.time = s.clock.val) := by
    cases reduced with
    | false => exact ⟨[], by simpa only [cwOpt, List.append_nil] using logged, by simp, by simp⟩
    | true =>
      refine ⟨[.cwndReduced s.clock.val], by simpa only [cwOpt] using logged, ?_, ?_⟩
      · intro e member rx eq
        obtain rfl := List.mem_singleton.mp member
        cases eq
      · intro e member
        obtain rfl := List.mem_singleton.mp member
        rfl
  obtain ⟨ext, protocol, noRx, timed⟩ := extension
  have postSlot := TcpLayerTopFrameHost.slot_at step
  have postLive : after.state ≠ .Closed := fun closed => live (state.symm.trans closed)
  have last := TcpLayerTopFrameHost.getLast_at step
  have matched := TcpLayerTopFrameHost.match_of_last postRows postSlot postLive last
  have owned : ActiveRowOwns deviceMtu mem laws s' (l ++ es) (slotRecordId i before) next := by
    refine ⟨i, after, postSlot, postLive, TcpLayerTopFrameHost.recordId_eq step, ?_⟩
    rw [← TcpLayerTopFrameHost.recordId_eq step]
    exact matched
  refine ⟨atNow, own, ?_⟩
  apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step relation.clock_inv reads rows
    post.clock_inv post.host_queue postReads postRows (le_refl _) (by rw [clock])
    (TcpLayerTopFrameHost.active_before step live) step.cs_nm step.cs'_nm step.cs'_other
    (fun n named => (TcpLayerTopFrameHost.names_after step n).mp named) step.agreed_eq ?_
    (Or.inl ⟨⟨ext, protocol, noRx, timed⟩, owned⟩) noUnmatched
    (sized_of_quiet fun e member => CallsEv.sizeQuiet_of_below_nil (own e member).1)
    (quiet := fun e member => CallsEv.receiveQuiet_of_above_nil (own e member).2)
  intro j row current active
  rcases TcpLayerTopFrameHost.active_after step rows j row current active with
    ⟨rfl, rfl, rfl⟩ | ⟨other, previous⟩
  · exact Or.inl ⟨rfl, rfl, ⟨ext, protocol, noRx⟩, TcpLayerTopFrameHost.recordId_eq step⟩
  · exact Or.inr ⟨other, TcpLayerTopFrameHost.other_id_ne j row other, previous⟩

#print axioms onTime_backoff_of_step

#print axioms lastCall_backoff
#print axioms congestionNow_backoff
#print axioms inRecovery_backoff
#print axioms lossEpisode_backoff
#print axioms rtoAfter_backoff
#print axioms reducedThisWindow_backoff
#print axioms report_stall_backoff
/-- An RTO backoff empties the SACK history (RFC 2018 section 5.1: the
`.timerExpired` clears it, and the entries after it are no arrival). -/
theorem sackedBlocks_rtoBackoff {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    sackedBlocksSinceRto a (tr ++ rtoBackoffEntries t cong cr na rep) = [] := by
  have hq : ∀ e ∈ (backoffRest t cong cr na rep : List (Entry M)), ∀ t', e ≠ .timerExpired t' := by
    intro e he t' h
    rcases restKind_of_mem he with ⟨c, rfl⟩ | rfl | rfl | rfl <;> cases h
  have hr : ∀ e ∈ (backoffRest t cong cr na rep : List (Entry M)), ∀ x m,
      e = .received x m → x.d.action ≠ .process := by
    intro e he x m h
    rcases restKind_of_mem he with ⟨c, rfl⟩ | rfl | rfl | rfl <;> cases h
  rw [append_backoff_eq, TcpLayerTopRowSack.sackedBlocks_append a _ _ hq hr,
    TcpLayerTopRowSack.sackedBlocks_timeout]

/-- An RTO backoff starts the count of ACKs with a new SACK block again. -/
theorem sackDupAcks_rtoBackoff {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    sackDupAcks a (tr ++ rtoBackoffEntries t cong cr na rep) = 0 := by
  rw [append_backoff_eq, TcpLayerTopRowSackDup.sackDupAcks_append_neutral _ _ _ fun e he => by
      rcases restKind_of_mem he with ⟨_, rfl⟩ | rfl | rfl | rfl <;> exact ⟨fun _ _ => nofun, fun _ => nofun⟩,
    TcpLayerTopRowSackDup.sackDupAcks_snoc_timerExpired]

#print axioms sackedBlocks_rtoBackoff

end TcpLayerTopTimersTickRtoRmiLog
