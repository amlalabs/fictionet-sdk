import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareFullDeferredOwedResetStep
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Reset.OfferResetRel
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow step_clock_eq effNow_val)
open TcpLayerTopTimersProgress (choose_len_facts prepare_none_inv)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersProgressWrap

variable {cookieKey : Option TcpCookieKey}

section OwedPrepare

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A pending row reset with queue space is selected by the native offer.
The initial row writeback preserves the observations used by the host relation. -/
theorem offer_pending_reset_rel
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (i : Usize) (row : conn.Conn Bf Rn)
    (ends : conn.Ends) (sequence : U32) (tos : U8) (hop : Option U8)
    (present : Bool) (value echo : U32)
    (rel : TcpTopRel mem laws config key cookieKey s l h) (slot : SlotSome mem s i row)
    (future : TcpLayerTier1.offerWakeActive row = true → effNow s now < row.timers.wake)
    (owes : row.owes = true) (reset : row.reset = .Owed ends sequence tos hop present value echo)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    [noCookie : NoCookieKey cookieKey] :
    ∃ len after es, Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (some len, after) ∧
      after.prepared = .Reset ∧ 0 < after.owed_len.val ∧ after.clock = effNow s now ∧
      after.deferred_mask = s.deferred_mask ∧ after.deferred_at = s.deferred_at ∧
      TcpTopRel mem laws config key cookieKey after (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) ∧
      ∃ head, Slice.index_usize ((owedLaw laws).view after.owed) after.owed_start = ok head ∧
        len = TcpEffect.wireLen head := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨count, counted, bound, read⟩ := slot
  obtain ⟨found, back, actualRead, write⟩ := laws.rows.1 s.rows i
  rw [read] at actualRead
  obtain rfl := ok_inj actualRead
  let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
  have observed := same_row_writeback_obs mem laws read write
  have writtenSlot : SlotSome mem written i row :=
    ⟨count, observed.2.1.trans counted, bound, (observed.2.2 i).trans read⟩
  obtain ⟨after, es, run, prepared, positive, clock, mask, atTime, afterRel, atEvents, onTime, headRead⟩ :=
    TcpLayerTopTimersReset.offer_reset_rel now i row ends sequence tos hop present value echo
      (TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq observed rel) writtenSlot reset room
  have offered : Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = Tcp.offer_reset mem written i (TcpLayerStepClock.clockAt now) := by
    rw [TcpLayerTopTimersProgress.offer_of_not_due mem now write future]
    unfold TcpLayerTopTimersProgress.offerTail
    simp only [owes, reset, ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
    have restored : ({ row with owes := true, reset := .Owed ends sequence tos hop present value echo } :
        conn.Conn Bf Rn) = row := by rw [← reset, ← owes]
    rw [restored]
  exact ⟨_, after, es, offered.trans run, prepared, positive, clock, mask, atTime, afterRel, atEvents,
    onTime, _, headRead, rfl⟩

#print axioms offer_pending_reset_rel

/-- With no queued resets or deferrals, visit quiet slots until the first
pending reset or exhaustion. Both outcomes preserve the actual host log. -/
theorem prepare_mixed_quiet_reset_rows
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (rows : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      (TcpLayerTier1.offerWakeActive row = true → effNow s now < row.timers.wake) ∧
      (row.owes = true → row.reset ≠ .None))
    [noCookie : NoCookieKey cookieKey] :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    let Rel := TcpTopRel mem laws config key cookieKey
    ∃ o after es, m.LayerInst.prepare s now = ok (o, after) ∧
      Rel after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      OnTime r l es (r.clock l now) (r.clock l now) ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ after' out' es', m.LayerInst.emit after now out = ok (after', out') ∧
            out'.length = hd.len.val ∧
            Rel after' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ after' es', m.LayerInst.unsent after now f = ok after' ∧
          Rel after' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ after' es', m.LayerInst.deferred after now = ok after' ∧
          Rel after' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro m r Rel
  obtain ⟨_, _, rowInv, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rowInv.count_ok
  let Ready (length : Option Usize) (current : Tcp M Bf Rn Rw Ow) : Prop :=
    match length with
    | none => TcpObsEq mem current s
    | some len => ∃ es head, current.prepared = .Reset ∧ 0 < current.owed_len.val ∧
        current.deferred_mask = 0#u8 ∧ Rel current (l ++ es) h ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        Slice.index_usize ((owedLaw laws).view current.owed) current.owed_start = ok head ∧
        len = TcpEffect.wireLen head
  have visit (current : Tcp M Bf Rn Rw Ow) (i : Usize)
      (observed : Ready none current) (inside : i < count) :
      ∃ len next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (len, next) ∧ Ready len next := by
    change TcpObsEq mem current s at observed
    obtain ⟨present, back, read, write⟩ := laws.rows.1 current.rows i
    cases present with
    | none =>
      refine ⟨none, current, ?_, observed⟩
      simp only [TcpEffect.Tcp.offer_eq]
      rw [write, bind_ok, uncurry_apply_pair, laws.rows.2.2.2 current.rows i back write]
    | some row =>
      obtain ⟨future, pending⟩ := rows i row ((observed.2.2 i).symm.trans read)
      have clock := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.clock) observed.1
      change current.clock = s.clock at clock
      have time : effNow current now = effNow s now := by
        unfold effNow
        rw [clock]
      have currentFuture : TcpLayerTier1.offerWakeActive row = true → effNow current now < row.timers.wake := by
        rw [time]
        exact future
      cases owes : row.owes with
      | false =>
        have run : Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (none, { current with rows := back (some row) }) := by
          rw [TcpLayerTopTimersProgress.offer_of_not_due mem now write currentFuture]
          simp only [TcpLayerTopTimersProgress.offerTail, owes, Bool.false_eq_true, ↓reduceIte]
        exact ⟨none, _, run, obs_replace_rows_trans mem (same_row_writeback_obs mem laws read write) observed⟩
      | true =>
        cases reset : row.reset with
        | None => exact (pending owes reset).elim
        | Owed ends sequence tos hop present value echo =>
          have here : TcpTopRel mem laws config key none current l h :=
            TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq observed rel
          have slot : SlotSome mem current i row := ⟨count, observed.2.1.trans counted, inside, read⟩
          have depth := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.owed_len) observed.1
          change current.owed_len = s.owed_len at depth
          have room : current.owed_len.val < ((owedLaw laws).view current.owed).length := by
            rw [depth, empty]
            exact here.clock_inv.owed_cap_pos
          have mask := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.deferred_mask) observed.1
          change current.deferred_mask = s.deferred_mask at mask
          obtain ⟨len, next, es, run, prepared, positive, _, keptMask, _, kept, atNow, onTime, head, headAt, size⟩ :=
            offer_pending_reset_rel mem now i row ends sequence tos hop present value echo
              here slot currentFuture owes reset room
          exact ⟨some len, next, run, es, head, prepared, positive, keptMask.trans (mask.trans clear),
            kept, atNow, onTime, headAt, size⟩
  obtain ⟨len, after, chosen, ready⟩ :=
    choose_len_of_row_offers_when_empty mem s now count counted empty clear Ready (TcpObsEq.refl mem s) visit
  cases len with
  | none =>
    change TcpObsEq mem after s at ready
    let final : Tcp M Bf Rn Rw Ow := { after with prepared := .Nothing }
    have run : m.LayerInst.prepare s now = ok (none, final) := by
      show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
      simp only [TcpEffect.Tcp.layer_prepare_eq]
      rw [chosen, bind_ok]
      rfl
    have throughRows := TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq ready rel
    have kept : Rel final l h := by
      obtain ⟨cs, reads, sameRows, notBefore, due⟩ := throughRows.witness
      exact { kept := throughRows.kept
              clock_inv := { throughRows.clock_inv with }
              host_queue := { throughRows.host_queue with }
              witness := ⟨cs, reads, { sameRows with }, { notBefore with }, { due with }⟩
              no_wire_close := throughRows.no_wire_close
              no_rtt_cleared := throughRows.no_rtt_cleared
              open_first := throughRows.open_first }
    refine ⟨none, final, [], run, by simpa only [List.append_nil] using kept, ?_, ?_,
      fun _ impossible => nomatch impossible⟩
    · intro _ member
      cases member
    · intro recoverable
      simpa only [List.append_nil] using recoverable
  | some len =>
    change Tcp.choose_len mem s now = ok (some len, after) at chosen
    obtain ⟨es, head, prepared, positive, mask, kept, atNow, onTime, headAt, size⟩ := ready
    obtain ⟨hd, run, limit, emit, unsent, deferred⟩ := prepare_selected_reset mem now len chosen kept
      prepared positive (fun impossible => (impossible mask).elim) head headAt size
    exact ⟨some hd, after, es, run, kept, atNow, onTime, fun _ same => by
      cases (Option.some.inj same)
      exact ⟨limit, emit, unsent, deferred⟩⟩

#print axioms prepare_mixed_quiet_reset_rows

/-- Preparation across the actual slot scan and the owed queue's native
priority, forwarding `priorAt : r.At (r.clock l now) prior` to each slot
offer callback (`TcpLayerTopTimersOfferRow.offer_row_records_at_prior`). -/
theorem prepare_records_of_offers_at_prior
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
      ∀ asked current prior i, (asked = TcpLayerStepClock.clockAt now ∨ asked = effNow s now) →
      TcpTopRel mem laws config key cookieKey current (l ++ prior) h →
      r.At (r.clock l now) prior → i < count →
      ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
        TcpTopRel mem laws config key cookieKey next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now))
    [noCookie : NoCookieKey cookieKey] :
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) ∧
      TcpTopRel mem laws config key cookieKey after (l ++ events) h ∧
      r.At (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro r
  by_cases empty : s.owed_len = 0#usize
  · obtain ⟨header, after, events, run, kept, timed, onTime, _⟩ :=
      prepare_records_of_empty_queue_offers_at_prior mem now rel count counted empty (fun _ _ _ => True)
        (by
          intro _ current prior i sound priorAt inside
          obtain ⟨length, next, events, run, kept, timed, onTime⟩ :=
            offer (TcpLayerStepClock.clockAt now) current prior i (Or.inl rfl) sound priorAt inside
          exact ⟨length, next, events, run, kept, timed, onTime, fun _ _ => trivial⟩)
    exact ⟨header, after, events, run, kept, timed, onTime⟩
  · have positive : 0 < s.owed_len.val := by
      exact Nat.pos_of_ne_zero (fun zero => empty (UScalar.eq_of_val_eq zero))
    by_cases blocked : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
        s.deferred_at = effNow s now
    · obtain ⟨header, after, events, run, kept, timed, onTime⟩ :=
        prepare_records_of_deferred_owed_offers_at_prior mem now rel positive blocked.1 blocked.2 count counted
          (fun current prior i sound priorAt inside => offer _ current prior i (Or.inr rfl) sound priorAt inside)
      exact ⟨some header, after, events, run, kept, timed, onTime⟩
    · have immediate : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨
          s.deferred_at ≠ effNow s now := by
        by_cases bit : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
        · exact Or.inl bit
        · exact Or.inr (fun same => blocked ⟨bit, same⟩)
      obtain ⟨header, after, events, run, chosen, kept, timed, continues, _⟩ :=
        prepare_owed_reset_step mem now rel positive immediate
      cases header with
      | none => cases chosen
      | some hd => exact ⟨some hd, after, events, run, kept, timed, (continues hd rfl).2.2.1⟩

#print axioms prepare_records_of_offers_at_prior

/-- Preparation across the actual slot scan and the owed queue's native
priority. Each visited offer contributes its own checked event suffix. -/
theorem prepare_records_of_offers
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
      ∀ asked current prior i, (asked = TcpLayerStepClock.clockAt now ∨ asked = effNow s now) →
      TcpTopRel mem laws config key cookieKey current (l ++ prior) h → i < count →
      ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
        TcpTopRel mem laws config key cookieKey next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now))
    [noCookie : NoCookieKey cookieKey] :
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) ∧
      TcpTopRel mem laws config key cookieKey after (l ++ events) h ∧
      r.At (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (prepare_records_of_offers_at_prior mem now rel count counted
    (fun asked current prior i hAsked sound _ inside => offer asked current prior i hAsked sound inside))

#print axioms prepare_records_of_offers

end OwedPrepare
end TcpLayerTopTimersProgressWrap
