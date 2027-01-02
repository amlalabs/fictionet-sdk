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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Lemmas.Timers.Deferred.Settled
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.NextOwed
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseOwing
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Lemmas.Timers.ColdWalk.Run

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopTimersColdReset

/-! # The reset `choose_len` chooses

`choose_len_reset_facts`: whenever `choose_len` answers with `Prepared::Reset`, from the queue or
from a connection whose reset was queued on the way, the reset is the first owed reply that does
not wait, and the host is at the clock of the call. -/

variable {M Bf Rn Rw Ow : Type}

private theorem effNow_sandwich
    (cur next : Tcp M Bf Rn Rw Ow) (now : U64)
    (hlo : cur.clock.val ≤ next.clock.val)
    (hhi : next.clock.val ≤ max cur.clock.val (callTime now)) :
    effNow next now = effNow cur now := by
  apply UScalar.eq_of_val_eq
  rw [effNow_val, effNow_val]
  omega

private theorem owe_with_ts_reset_some
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s s2 : Tcp M Bf Rn Rw Ow} (ends : conn.Ends) (sq : U32) (tos : U8)
    (hop : Option U8) (ts_p : Bool) (ts_v ts_e : U32)
    (hroom : ¬ (s.owed_len >= Slice.len ((owedLaw laws).view s.owed)))
    (h : Tcp.owe_with_ts mem s ends (.Reset sq) tos hop ts_p ts_v ts_e = ok s2) :
    0 < s2.owed_len.val ∧
    s2.clock = s.clock ∧
    s2.deferred_mask = s.deferred_mask ∧
    s2.deferred_at = s.deferred_at := by
  obtain ⟨_, hm0, _⟩ := (owedLaw laws).as_mut s.owed
  rcases (TcpEffect.owe_with_ts_effect mem s ends _ tos hop ts_p ts_v ts_e s2).mp h with
    reply_eq | reply_eq | ⟨reply_eq, q⟩ | ⟨reply_eq, q⟩
  · cases reply_eq
  · cases reply_eq
  · cases q with
    | full asMut noRoom =>
      rw [hm0] at asMut
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj asMut)
      exact absurd noRoom hroom
    | queued asMut room sum wrap write grow =>
      have hiv : _ = s.owed_len.val + 1 := add_ok s.owed_len 1#usize _ grow
      exact ⟨by dsimp only; omega, rfl, rfl, rfl⟩
  · cases reply_eq

private theorem offer_reset_some_readback
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s s1 : Tcp M Bf Rn Rw Ow} (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer_reset mem s at_ (TcpLayerStepClock.clockAt now) = ok (some len, s1)) :
    0 < s1.owed_len.val ∧
    s1.clock = effNow s now ∧
    s1.deferred_mask = s.deferred_mask ∧
    s1.deferred_at = s.deferred_at ∧
    ∃ head,
      Slice.index_usize ((owedLaw laws).view s1.owed) s1.owed_start = ok head ∧
      len = TcpEffect.wireLen head := by
  simp only [TcpEffect.Tcp.offer_reset_eq] at h
  rw [(owedLaw laws).as_ref, bind_ok] at h
  by_cases hge : s.owed_len >= Slice.len ((owedLaw laws).view s.owed)
  · simp only [hge, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  · simp only [hge, ↓reduceIte, TcpLayerStepClock.step_clock_clockAt, bind_ok, uncurry_apply_pair] at h
    let s0 := stepped s now
    have hs0_clk : s0.clock = effNow s now := stepped_clock s now
    have hs0_owed : (stepped s now).owed = s.owed := by unfold stepped; split <;> rfl
    have hs0_len : (stepped s now).owed_len = s.owed_len := by unfold stepped; split <;> rfl
    have hs0_dm : s0.deferred_mask = s.deferred_mask := by unfold s0 stepped; split <;> rfl
    have hs0_da : s0.deferred_at = s.deferred_at := by unfold s0 stepped; split <;> rfl
    obtain ⟨⟨o0, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases o0 with
    | none => cases (Prod.mk.inj (ok_inj h)).1
    | some row =>
      cases hr : row.reset with
      | None =>
        simp only [hr] at h
        cases (Prod.mk.inj (ok_inj h)).1
      | Owed ends sq tos hop ts_p ts_v ts_e =>
        simp only [hr] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨self2, hself2, h⟩ := bind_ok_inv h
        obtain ⟨hpos2, hclk2, hdm2, hda2⟩ :=
          owe_with_ts_reset_some mem laws ends sq tos hop ts_p ts_v ts_e
            (by dsimp only; rw [hs0_len, hs0_owed]; exact hge) hself2
        rw [(owedLaw laws).as_ref, bind_ok] at h
        obtain ⟨head, headAt, h⟩ := bind_ok_inv h
        rw [TcpEffect.owed_wire_len_eq, bind_ok] at h
        obtain ⟨hlen, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain rfl := (Option.some.inj hlen).symm
        exact ⟨hpos2, hclk2.trans hs0_clk, hdm2.trans hs0_dm, hda2.trans hs0_da, head, headAt, rfl⟩

private theorem offer_tail_reset_readback
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (h : TcpLayerTopTimersProgress.offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back = ok (some len, s1))
    (hreset : s1.prepared = .Reset) :
    0 < s1.owed_len.val ∧
    s1.clock = effNow s now ∧
    s1.deferred_mask = s.deferred_mask ∧
    s1.deferred_at = s.deferred_at ∧
    ∃ head,
      Slice.index_usize ((owedLaw laws).view s1.owed) s1.owed_start = ok head ∧
      len = TcpEffect.wireLen head := by
  unfold TcpLayerTopTimersProgress.offerTail at h
  cases howes : row.owes with
  | false =>
    simp only [howes, Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  | true =>
    simp only [howes, ↓reduceIte] at h
    obtain ⟨⟨_, b1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h
      · cases (Prod.mk.inj (ok_inj h)).1
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        cases hreset
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hpos, hclk, hdm, hda, head⟩ := offer_reset_some_readback mem laws at_ now len h
      exact ⟨hpos, by simpa [effNow] using hclk, hdm, hda, head⟩

private theorem offer_some_reset_readback
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (some len, s1))
    (hreset : s1.prepared = .Reset) :
    0 < s1.owed_len.val ∧
    s1.clock = effNow s now ∧
    s1.deferred_mask = s.deferred_mask ∧
    s1.deferred_at = s.deferred_at ∧
    ∃ head,
      Slice.index_usize ((owedLaw laws).view s1.owed) s1.owed_start = ok head ∧
      len = TcpEffect.wireLen head := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨o0, back0, _, hmut0⟩ := laws.rows.1 s.rows at_
  rw [hmut0, bind_ok] at h
  simp only [uncurry_apply_pair] at h
  cases o0 with
  | none => cases (Prod.mk.inj (ok_inj h)).1
  | some row =>
    by_cases hwf : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwf] at h
      obtain ⟨eff, heff, h⟩ := bind_ok_inv h
      have heff_eq : eff = effNow s now := by
        apply UScalar.eq_of_val_eq
        rw [effNow_val]
        split at heff
        · rename_i hlt
          obtain rfl := ok_inj heff
          have : (TcpLayerStepClock.clockAt now).val < s.clock.val := hlt; have := TcpLayerStepClock.clockAt_val now
          omega
        · rename_i hge
          obtain rfl := ok_inj heff
          have : ¬ ((TcpLayerStepClock.clockAt now).val < s.clock.val) := hge
          have := TcpLayerStepClock.clockAt_val now
          omega
      by_cases hle : row.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        simp only [TcpEffect.Tcp.offer_after_tick_eq] at h
        obtain ⟨_, hread0⟩ := laws.rows.2.1 s.rows at_ row back0 hmut0 row
        have hat0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ =
            ok (some row) := by
          rw [hread0 at_]
          simp
        obtain ⟨_, _, hrow_a, hmut_a⟩ := laws.rows.1 (back0 (some row)) at_
        rw [hmut_a, bind_ok] at h
        simp only [uncurry_apply_pair] at h
        rw [hat0] at hrow_a
        obtain rfl := ok_inj hrow_a
        obtain ⟨⟨⟨_, _⟩, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨⟨t, b⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨b1, _, h⟩ := bind_ok_inv h
        let self1 : Tcp M Bf Rn Rw Ow :=
          { s with rows := t, reports_owed := b, advice_owed := b1, clock := eff }
        have hself1_fields :
            self1.clock = eff ∧ self1.deferred_mask = s.deferred_mask ∧
              self1.deferred_at = s.deferred_at := ⟨rfl, rfl, rfl⟩
        obtain ⟨o1, back1, _, hmut1⟩ := laws.rows.1 t at_
        rw [hmut1, bind_ok] at h
        simp only [uncurry_apply_pair] at h
        cases o1 with
        | none => cases (Prod.mk.inj (ok_inj h)).1
        | some r1 =>
          obtain ⟨hpos, hclk, hdm, hda, head⟩ :=
            offer_tail_reset_readback mem laws self1 s1 at_ now len r1 back1 h hreset
          have heff_self1 : effNow self1 now = effNow s now := by
            rw [TcpLayerStepClock.effNow_of_le self1 now (by
              rw [hself1_fields.1, heff_eq, effNow_val]
              exact Nat.le_max_left _ _)]
            exact hself1_fields.1.trans heff_eq
          exact ⟨hpos, hclk.trans heff_self1, hdm.trans hself1_fields.2.1,
            hda.trans hself1_fields.2.2, head⟩
      · simp only [hle, ↓reduceIte] at h
        exact offer_tail_reset_readback mem laws s s1 at_ now len row back0 h hreset
    · simp only [hwf] at h
      exact offer_tail_reset_readback mem laws s s1 at_ now len row back0 h hreset

theorem choose_len_loop0_reset_readback
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) :
    ∀ (fuel : Nat) (cur s' : Tcp M Bf Rn Rw Ow) (now : U64) (count start at_ : Usize) (len : Usize),
      start.val < count.val → at_.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start at_ ≤ fuel →
      TcpEffect.Tcp.chooseLenWalk₀ mem (TcpLayerStepClock.clockAt now) cur count start at_ = ok (some len, s') →
      s'.prepared = .Reset →
      0 < s'.owed_len.val ∧
      s'.clock = effNow cur now ∧
      s'.deferred_mask = cur.deferred_mask ∧
      s'.deferred_at = cur.deferred_at ∧
      ∃ head,
        Slice.index_usize ((owedLaw laws).view s'.owed) s'.owed_start = ok head ∧
        len = TcpEffect.wireLen head := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur s' now count start at_ len hs ha hfuel _ _
    have := TcpEffect.Tcp.chooseLenRem_pos hs ha
    omega
  | succ fuel ih =>
    intro cur s' now count start at_ len hs ha hfuel hloop hreset
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ hs ha] at hloop
    obtain ⟨⟨o0, s1⟩, hoff, hloop⟩ := bind_ok_inv hloop
    simp only [uncurry_apply_pair] at hloop
    cases o0 with
    | some len0 =>
      obtain ⟨hlen, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      obtain rfl := Option.some.inj hlen
      exact offer_some_reset_readback mem laws cur s1 at_ now len0 hoff hreset
    | none =>
      obtain ⟨hclk_lo, hclk_hi, _, hdm1, hda1, _, _, _, _⟩ :=
        TcpLayerTopTimersProgress.offer_none_facts mem laws.rows cur s1 at_ now hoff
      have heff1 : effNow s1 now = effNow cur now :=
        effNow_sandwich cur s1 now hclk_lo hclk_hi
      obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
      obtain ⟨at2, hat2, hloop⟩ := bind_ok_inv hloop
      have hat1v : at1.val = at_.val + 1 := by
        have := add_ok at_ 1#usize at1 hat1; simpa using this
      obtain ⟨hat2_lt, -, -, hrem, -⟩ := TcpEffect.Tcp.chooseLenStep_next hs ha hat1v hat2
      split at hloop
      · cases (Prod.mk.inj (ok_inj hloop)).1
      · rename_i hne
        obtain ⟨hpos', hclk', hdm', hda', head⟩ :=
          ih s1 s' now count start at2 len hs hat2_lt (by have := hrem hne; omega) hloop hreset
        exact ⟨hpos', hclk'.trans heff1, hdm'.trans hdm1, hda'.trans hda1, head⟩

/-- With none deferred, the first reply is the chosen one. -/
private theorem first_chosen {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} (ring : OwedRing (owedLaw laws) s)
    (clear : s.deferred_mask &&& DEFERRED_OWED = 0#u8) (some_ : 0 < s.owed_len.val) {reply : Owed}
    (read : Slice.index_usize ((owedLaw laws).view s.owed) s.owed_start = ok reply) :
    ChosenReply (owedLaw laws) s reply := by
  obtain ⟨_, read', same⟩ := ok_of_spec (Slice.index_usize_spec _ s.owed_start ring.start_lt)
  obtain rfl := ok_inj (read'.symm.trans read)
  refine .first clear some_ ?_
  rw [owedAt, ringAt, Nat.add_zero, Nat.mod_eq_of_lt ring.start_lt,
    List.getElem?_eq_getElem ring.start_lt, same]

/-- A reset is chosen at the host's clock: it is the first that does not wait. -/
theorem choose_len_reset_facts
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {len count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (ring : OwedRing (owedLaw laws) s)
    (waiting : s.deferred_mask &&& DEFERRED_OWED ≠ 0#u8 → 0 < s.owed_len.val)
    (run : Tcp.choose_len mem s now = ok (some len, s')) (reset : s'.prepared = .Reset) :
    s'.clock = effNow s now ∧
    (s'.deferred_mask ≠ 0#u8 → s'.deferred_at = effNow s' now) ∧
    ∃ reply, ChosenReply (owedLaw laws) s' reply ∧ len = TcpEffect.wireLen reply := by
  have ring' := TcpLayerQueue.choose_len_queue (owedLaw laws) s now _ s' ring run
  suffices facts : s'.clock = effNow s now ∧
      (s'.deferred_mask ≠ 0#u8 → s'.deferred_at = effNow s now) ∧
      ∃ reply, ChosenReply (owedLaw laws) s' reply ∧ len = TcpEffect.wireLen reply by
    refine ⟨facts.1, fun set_ => (facts.2.1 set_).trans ?_, facts.2.2⟩
    rw [TcpLayerStepClock.effNow_of_le s' now
      (by rw [facts.1, effNow_val]; exact Nat.le_max_left _ _), facts.1]
  rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, bind_ok] at run
  split at run
  · rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨s₂, settled, run⟩ := bind_ok_inv run
    obtain ⟨clock₂, at₂, size₂, clear₂, ring₂⟩ : s₂.clock = effNow s now ∧
        (s₂.deferred_mask ≠ 0#u8 → s₂.deferred_at = effNow s now) ∧ s₂.owed_len = s.owed_len ∧
        (s.deferred_mask &&& DEFERRED_OWED = 0#u8 → s₂.deferred_mask &&& DEFERRED_OWED = 0#u8) ∧
        OwedRing (owedLaw laws) s₂ := by
      obtain ⟨_, settled', -, shape⟩ := TcpLayerTopTimersDeferred.deferrals_settled laws.rows now counted
      obtain rfl := ok_inj (settled.symm.trans settled')
      rcases shape with ⟨rfl, same⟩ | ⟨-, _, rfl⟩
      · exact ⟨rfl, same, rfl, id, ring.start_lt, ring.len_le⟩
      · exact ⟨rfl, fun some_ => absurd rfl some_, rfl,
          fun _ => UScalar.eq_of_val_eq (by rw [UScalar.val_and]; simp),
          ring.start_lt, ring.len_le⟩
    split at run
    · cases TcpEffect.Tcp.chooseOwing_run run with
      | reply asked =>
        have answer := asked.reply ring₂
        cases asked
        exact ⟨clock₂, at₂, answer⟩
      | row => cases reset
      | after asked walked again =>
        rename_i waiting _
        have kept := TcpLayerColdWalk.frame_of_run walked
        have low := kept.clock_ge
        have high := kept.clock_le
        obtain ⟨clock, at_, mask, ring⟩ : waiting.clock = s₂.clock ∧ waiting.deferred_at = s₂.deferred_at ∧
            waiting.deferred_mask = s₂.deferred_mask ∧ OwedRing (owedLaw laws) waiting := by
              cases asked <;> exact ⟨rfl, rfl, rfl, ring₂.start_lt, ring₂.len_le⟩
        simp only [clock, clock₂, max_self] at low high
        have answer := again.reply (TcpLayerQueue.choose_rows_cold_queue (owedLaw laws) _ _ _ _ _ ring walked)
        cases again
        exact ⟨UScalar.eq_of_val_eq (Nat.le_antisymm high low),
          fun set_ => kept.at_eq.trans (at_.trans (at₂ (mask ▸ kept.mask ▸ set_))), answer⟩
    · rename_i empty
      obtain ⟨n, _, run⟩ := bind_ok_inv run
      split at run
      · rename_i pos
        obtain ⟨start, first, run⟩ := bind_ok_inv run
        have inside := TcpEffect.Tcp.chooseLenStart_lt pos first
        obtain ⟨some_, clock', mask', at', reply, read, size⟩ :=
          choose_len_loop0_reset_readback mem laws n.val s₂ s' now n start start len inside inside
            (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self inside)) run reset
        have clear : s.deferred_mask &&& DEFERRED_OWED = 0#u8 := by
          by_contra set_
          exact empty (size₂ ▸ waiting set_)
        have stays : effNow s₂ now = effNow s now := by
          rw [TcpLayerStepClock.effNow_of_le s₂ now
            (by rw [clock₂, effNow_val]; exact Nat.le_max_left _ _), clock₂]
        exact ⟨clock'.trans stays, fun set_ => at'.trans (at₂ (mask' ▸ set_)), reply,
          first_chosen ring' (mask' ▸ clear₂ clear) some_ read, size⟩
      · cases (Library.ok_pair_inj run).1
  · rename_i idle
    have clear : s.deferred_mask = 0#u8 := by
      by_contra set_
      exact idle (by rw [bne_iff_ne.mpr set_, Bool.or_true])
    obtain ⟨n, _, run⟩ := bind_ok_inv run
    split at run
    · rename_i pos
      obtain ⟨start, first, run⟩ := bind_ok_inv run
      have inside := TcpEffect.Tcp.chooseLenStart_lt pos first
      rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 mem s now n start start inside inside]
        at run
      obtain ⟨some_, clock', mask', -, reply, read, size⟩ :=
        choose_len_loop0_reset_readback mem laws n.val s s' now n start start len inside inside
          (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self inside)) run reset
      replace mask' := mask'.trans clear
      exact ⟨clock', fun set_ => absurd mask' set_, reply, first_chosen ring'
        (by rw [mask']; exact UScalar.eq_of_val_eq (by rw [UScalar.val_and]; simp)) some_ read, size⟩
    · cases (Library.ok_pair_inj run).1

end TcpLayerTopTimersColdReset
