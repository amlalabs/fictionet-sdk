import TcpLayerTopTimersBurstHost
import TcpLayerTopTimersBurstSent
import TcpLayerTopTimersTickRow
import TcpLayerTopTimersRtoSpecs
import TcpLayerTopTimersEmitRow
import TcpLayerTopTimersEmitSent
import TcpLayerTopTimersRowEmit
import TcpLayerTopHandshakeConnOps
import TcpLayerTopTimersSendRfc
import TcpLayerTopTimersSendEndpoint
import TcpLayerTopTimersReset
import TcpLayerTopDataRing
import TcpLayerTopFrame
import TcpLayerTopFrameHost
import TcpLayerTopFrameHostDue
import TcpLayerTopDataRelOnTime
import TcpLayerTopHandshakeIcmpSpecs
import TcpLayerTopHandshakeHostLog
import TcpLayerTopDataCong
import TcpLayerTopDataKept
import TcpLayerTopTimersProgress
import TcpLayerTopRecoverable

/-! # Phase 4: `Layer.unsent` on `Prepared.Row` (`timerRowUnsent`)

Proves `HostLinkMtuZero` base/step preservation (`Tcp.new` and layer/host
transitions), `refused_chosen_row_eq_unsent_chosen` (`HostLinkMtuZero` makes
`icmp.Conn.path_mtu(..., 0, 0, 0)` a no-op so `Layer.unsent` on `Prepared.Row`
always enters `unsent_chosen`), `prepare_row_origin`, `write_total_of_built`,
and `sent_total_of_built` / `unsent_row_step`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersChosen (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)
open TcpLayerTopTimersBurst (unsentAfterSent refused_after_sent_eq rowAtClock_same rowAtClock_result_same)
open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)
open TcpLayerTopTimersReset (calls_time_le_clock effNow_eq_clock nonDecreasing_append_singleton)
open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

private theorem if_true' {α : Type _} {c : Prop} [Decidable c] (hc : c) (a b : α) :
    (if c then a else b) = a := by
  split
  · rfl
  · exact False.elim (‹¬ c› hc)

private theorem if_false' {α : Type _} {c : Prop} [Decidable c] (hc : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  split
  · exact False.elim (hc ‹_›)
  · rfl

section Section1_LinkMtuZero

/-- Every reachable `Tcp` host state keeps `link_mtu = (0#u32, 0#u32)`. -/
def HostLinkMtuZero {M Bf Rn Rw Ow : Type} (s : Tcp M Bf Rn Rw Ow) : Prop :=
  s.link_mtu = (0#u32, 0#u32)

theorem hostLinkMtuZero_new {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Array U8 32#usize) {s : Tcp M Bf Rn Rw Ow}
    (hnew : Tcp.new mem config arenas key = ok (some s)) :
    HostLinkMtuZero s := by
  unfold Tcp.new at hnew
  obtain ⟨_, _, hnew⟩ := bind_ok_inv hnew
  split at hnew
  · simp at hnew
  · obtain ⟨_, _, hnew⟩ := bind_ok_inv hnew
    obtain ⟨_, _, hnew⟩ := bind_ok_inv hnew
    split at hnew
    · simp at hnew
    · obtain ⟨_, _, hnew⟩ := bind_ok_inv hnew
      dsimp only at hnew
      split at hnew
      · simp at hnew
      · obtain ⟨_, _, hnew⟩ := bind_ok_inv hnew
        split at hnew
        · obtain ⟨_, _, hnew⟩ := bind_ok_inv hnew
          obtain hopt := ok_inj hnew
          obtain ⟨rfl⟩ := Option.some.inj hopt
          rfl
        · simp at hnew

theorem hostLinkMtuZero_step_clock {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {now clk : U64}
    (hz : HostLinkMtuZero s)
    (hstep : Tcp.step_clock mem s now = ok (clk, s')) :
    HostLinkMtuZero s' := by
  unfold HostLinkMtuZero at hz ⊢
  rw [step_clock_eq] at hstep
  obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj hstep)
  subst hs
  unfold stepped
  split <;> exact hz

private theorem hostLinkMtuZero_owe_with_ts {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsp : Bool} {tsv tse : U32}
    (hz : HostLinkMtuZero s)
    (h : Tcp.owe_with_ts mem s ends reply tos hop tsp tsv tse = ok s') :
    HostLinkMtuZero s' := by
  unfold Tcp.owe_with_ts at h
  obtain ⟨⟨places, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain rfl := ok_inj h; exact hz
  · cases reply with
    | None => obtain rfl := ok_inj h; exact hz
    | Reset seq =>
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain rfl := ok_inj h; exact hz
    | ResetAck ack =>
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain rfl := ok_inj h; exact hz

theorem hostLinkMtuZero_offer_reset {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {b : Option Usize}
    (hz : HostLinkMtuZero s)
    (h : Tcp.offer_reset mem s at_ now = ok (b, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.offer_reset at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  dsimp only at h
  split at h
  · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    subst hs; exact hz
  · obtain ⟨⟨_, s1⟩, hclk, h⟩ := bind_ok_inv h
    have hz1 := hostLinkMtuZero_step_clock mem hz hclk
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨o, back⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases o with
    | none =>
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
      subst hs; exact hz1
    | some row =>
      dsimp only at h
      cases hrr : row.reset with
      | None =>
        simp only [hrr] at h
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        subst hs; exact hz1
      | Owed _ _ _ _ _ _ _ =>
        simp only [hrr] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
        have hz2 := hostLinkMtuZero_owe_with_ts mem (s := _) (by exact hz1) hs2
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
          subst hs; exact hz2
        · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
          subst hs; exact hz2

private theorem hostLinkMtuZero_settle_listen {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {b : Bool}
    (hz : HostLinkMtuZero s)
    (h : Tcp.settle_listen mem s at_ = ok (b, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.settle_listen at h
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o with
  | none =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    subst hs; exact hz
  | some row =>
    obtain ⟨cf, _, h⟩ := bind_ok_inv h
    cases cf with
    | false =>
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
      subst hs; exact hz
    | true =>
      obtain ⟨⟨o1, back⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o1 with
      | none =>
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        subst hs; exact hz
      | some row1 =>
        obtain ⟨row2, _, h⟩ := bind_ok_inv h
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        subst hs; exact hz

private theorem hostLinkMtuZero_offer_after_tick {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now eff : U64} {o : Option Usize}
    (hz : HostLinkMtuZero s)
    (h : Tcp.offer_after_tick mem s at_ now eff = ok (o, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.offer_after_tick at h
  obtain ⟨⟨ro, back⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases ro with
  | none =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    subst hs; exact hz
  | some row =>
    obtain ⟨⟨⟨reported, advised, relisten⟩, row1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨t, b⟩, ht, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨b1, _, h⟩ := bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
    have hz1 : HostLinkMtuZero s1 := by
      cases relisten with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        obtain rfl := ok_inj hs1; exact hz
      | true =>
        simp only [↓reduceIte] at hs1
        obtain ⟨⟨_, s2⟩, hsl, hs1⟩ := bind_ok_inv hs1
        obtain rfl := ok_inj hs1
        exact hostLinkMtuZero_settle_listen mem (s := _) (by exact hz) hsl
    obtain ⟨⟨o1, back1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases o1 with
    | none =>
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
      subst hs; exact hz1
    | some row2 =>
      dsimp only at h
      split at h
      · obtain ⟨⟨r, b2⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        cases b2 with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨⟨i, eff1⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          obtain ⟨⟨planned, row3, b3⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          obtain ⟨⟨b4, row4, planned1⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          split at h
          · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
            subst hs; exact hz1
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
            subst hs; exact hz1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact hostLinkMtuZero_offer_reset mem (s := _) (by exact hz1) h
      · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        subst hs; exact hz1

private theorem hostLinkMtuZero_offer {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {o : Option Usize}
    (hz : HostLinkMtuZero s)
    (h : Tcp.offer mem s at_ now = ok (o, s')) :
    HostLinkMtuZero s' := by
  have hplan_arm : ∀ {s0 : Tcp M Bf Rn Rw Ow} {row0 : conn.Conn Bf Rn}
      {back0 : Option (conn.Conn Bf Rn) → Rw},
      HostLinkMtuZero s0 →
      (if row0.owes then do
        let (r, b) ← match row0.reset with
          | conn.Reset.None => ok (conn.Reset.None, true)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row0.reset, false)
        if b then do
          let (i, eff1) ← if now > s0.clock then ok (now, now) else ok (s0.clock, s0.clock)
          let (planned, row1, b1) ← plan_row
            mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { row0 with reset := r } s0.key s0.built eff1
          let (b2, row2, planned1) ← if planned = PLAN_AGAIN then do
              let (planned2, row3, b3) ← plan_row
                mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst row1 s0.key b1 eff1
              ok (b3, row3, planned2)
            else ok (b1, row1, planned)
          if planned1 != 1#u8 then
            let t := back0 (some row2)
            ok (none, { s0 with rows := t, built := b2, clock := i })
          else do
            let i1 ← output.Built.length b2
            let t := back0 (some row2)
            ok (some i1, { s0 with rows := t, prepared := Prepared.Row at_, built := b2, clock := i })
        else
          let t := back0 (some { row0 with reset := r })
          Tcp.offer_reset mem { s0 with rows := t } at_ now
      else
        let t := back0 (some row0)
        ok (none, { s0 with rows := t })) = ok (o, s') →
      HostLinkMtuZero s' := by
    intro s0 row0 back0 hz0 h0
    split at h0
    · obtain ⟨⟨r, b⟩, _, h0⟩ := bind_ok_inv h0
      simp only [uncurry_apply_pair] at h0
      cases b with
      | true =>
        simp only [↓reduceIte] at h0
        obtain ⟨⟨i, eff1⟩, _, h0⟩ := bind_ok_inv h0
        simp only [uncurry_apply_pair] at h0
        obtain ⟨⟨planned, row1, b1⟩, _, h0⟩ := bind_ok_inv h0
        simp only [uncurry_apply_pair] at h0
        obtain ⟨⟨b2, row2, planned1⟩, _, h0⟩ := bind_ok_inv h0
        simp only [uncurry_apply_pair] at h0
        split at h0
        · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h0)
          subst hs; exact hz0
        · obtain ⟨_, _, h0⟩ := bind_ok_inv h0
          obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h0)
          subst hs; exact hz0
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h0
        exact hostLinkMtuZero_offer_reset mem (s := _) (by exact hz0) h0
    · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h0)
      subst hs; exact hz0
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨⟨ro, back⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases ro with
  | none =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    subst hs; exact hz
  | some row =>
    dsimp only at h
    by_cases active : TcpLayerTier1.offerWakeActive row = true <;>
      simp only [active, ↓reduceIte] at h
    · obtain ⟨eff, _, h⟩ := bind_ok_inv h
      split at h
      · exact hostLinkMtuZero_offer_after_tick mem (s := _) (by exact hz) h
      · exact hplan_arm hz h
    · exact hplan_arm hz h

private theorem hostLinkMtuZero_maybe_clear_deferred {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (hz : HostLinkMtuZero s)
    (h : Tcp.maybe_clear_deferred mem s now = ok s') :
    HostLinkMtuZero s' := by
  unfold Tcp.maybe_clear_deferred at h
  split at h
  · unfold Tcp.clear_deferred at h
    obtain ⟨i, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain rfl := ok_inj h; exact hz
    · obtain rfl := ok_inj h; exact hz
  · obtain rfl := ok_inj h; exact hz

private theorem hostLinkMtuZero_choose_rows_cold_loop {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) :
    ∀ (fuel : Nat) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
      {count at_ seen : Usize} {o : Option (Usize × Usize)},
      count.val - seen.val ≤ fuel →
      HostLinkMtuZero s →
      Tcp.choose_rows_cold_loop mem s now count at_ seen = ok (o, s') →
      HostLinkMtuZero s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s' now count at_ seen o hfuel hz h
    rw [Tcp.choose_rows_cold_loop] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
  | succ fuel ih =>
    intro s s' now count at_ seen o hfuel hz h
    rw [Tcp.choose_rows_cold_loop] at h
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at h
      obtain ⟨⟨o1, s1⟩, hoff, h⟩ := bind_ok_inv h
      have hz1 := hostLinkMtuZero_offer mem hz hoff
      cases o1 with
      | some len =>
        simp only [uncurry_apply_pair] at h
        split at h <;> (obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1)
      | none =>
        simp only [uncurry_apply_pair] at h
        obtain ⟨seen1, hseen1, h⟩ := bind_ok_inv h
        have hseen1v : seen1.val = seen.val + 1 := add_ok _ _ _ hseen1
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · exact ih (by omega) hz1 h
        · exact ih (by omega) hz1 h
    · have hlt' : ¬ (seen < count) := hlt
      simp only [hlt', Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz

private theorem hostLinkMtuZero_choose_rows_cold {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {o : Option (Usize × Usize)}
    (hz : HostLinkMtuZero s)
    (h : Tcp.choose_rows_cold mem s now = ok (o, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.choose_rows_cold at h
  obtain ⟨cnt, _, h⟩ := bind_ok_inv h
  obtain ⟨at0, _, h⟩ := bind_ok_inv h
  exact hostLinkMtuZero_choose_rows_cold_loop mem cnt.val (Nat.le_refl _) hz h

private theorem hostLinkMtuZero_choose_len_loop0 {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) :
    ∀ (fuel : Nat) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
      {count at_ seen : Usize} {o : Option Usize},
      count.val - seen.val ≤ fuel →
      HostLinkMtuZero s →
      Tcp.choose_len_loop0 mem s now count at_ seen = ok (o, s') →
      HostLinkMtuZero s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s' now count at_ seen o hfuel hz h
    rw [Tcp.choose_len_loop0] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
  | succ fuel ih =>
    intro s s' now count at_ seen o hfuel hz h
    rw [Tcp.choose_len_loop0] at h
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at h
      obtain ⟨⟨o1, s1⟩, hoff, h⟩ := bind_ok_inv h
      have hz1 := hostLinkMtuZero_offer mem hz hoff
      cases o1 with
      | some len =>
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
      | none =>
        simp only [uncurry_apply_pair] at h
        obtain ⟨seen1, hseen1, h⟩ := bind_ok_inv h
        have hseen1v : seen1.val = seen.val + 1 := add_ok _ _ _ hseen1
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · exact ih (by omega) hz1 h
        · exact ih (by omega) hz1 h
    · have hlt' : ¬ (seen < count) := hlt
      simp only [hlt', Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz

private theorem hostLinkMtuZero_choose_len_loop1 {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) :
    ∀ (fuel : Nat) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
      {count at_ seen : Usize} {o : Option Usize},
      count.val - seen.val ≤ fuel →
      HostLinkMtuZero s →
      Tcp.choose_len_loop1 mem s now count at_ seen = ok (o, s') →
      HostLinkMtuZero s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s' now count at_ seen o hfuel hz h
    rw [Tcp.choose_len_loop1] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
  | succ fuel ih =>
    intro s s' now count at_ seen o hfuel hz h
    rw [Tcp.choose_len_loop1] at h
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at h
      obtain ⟨⟨o1, s1⟩, hoff, h⟩ := bind_ok_inv h
      have hz1 := hostLinkMtuZero_offer mem hz hoff
      cases o1 with
      | some len =>
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
      | none =>
        simp only [uncurry_apply_pair] at h
        obtain ⟨seen1, hseen1, h⟩ := bind_ok_inv h
        have hseen1v : seen1.val = seen.val + 1 := add_ok _ _ _ hseen1
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · exact ih (by omega) hz1 h
        · exact ih (by omega) hz1 h
    · have hlt' : ¬ (seen < count) := hlt
      simp only [hlt', Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz

theorem hostLinkMtuZero_choose_len {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {o : Option Usize}
    (hz : HostLinkMtuZero s)
    (h : Tcp.choose_len mem s now = ok (o, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.choose_len at h
  split at h
  · obtain ⟨⟨_, s1⟩, hclk, h⟩ := bind_ok_inv h
    have hz1 := hostLinkMtuZero_step_clock mem hz hclk
    simp only [uncurry_apply_pair] at h
    obtain ⟨s2, hclr, h⟩ := bind_ok_inv h
    have hz2 : HostLinkMtuZero s2 := by
      split at hclr
      · exact hostLinkMtuZero_maybe_clear_deferred mem hz1 hclr
      · obtain rfl := ok_inj hclr; exact hz1
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨⟨o1, s3⟩, hcr, h⟩ := bind_ok_inv h
        have hz3 := hostLinkMtuZero_choose_rows_cold mem hz2 hcr
        cases o1 with
        | none =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz3
          · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz3
        | some p =>
          obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz3
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz2
        · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz2
    · obtain ⟨cnt, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact hostLinkMtuZero_choose_len_loop0 mem cnt.val (Nat.le_refl _) hz2 h
  · obtain ⟨cnt, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    exact hostLinkMtuZero_choose_len_loop1 mem cnt.val (Nat.le_refl _) hz h

theorem hostLinkMtuZero_prepare {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {hd : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (hz : HostLinkMtuZero s)
    (h : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (hd, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at h
  obtain ⟨⟨o, s1⟩, hcl, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hz1 := hostLinkMtuZero_choose_len mem hz hcl
  cases o with
  | none =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    subst hs; exact hz1
  | some len =>
    cases hprep : s1.prepared with
    | Nothing =>
      simp only [hprep] at h
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
      subst hs; exact hz1
    | Reset =>
      simp only [hprep] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
      subst hs; exact hz1
    | Row at_ =>
      simp only [hprep] at h
      obtain ⟨o1, _, h⟩ := bind_ok_inv h
      cases o1 with
      | none =>
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        subst hs; exact hz1
      | some row =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨b, ⟨tos, hop⟩⟩, htx, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        subst hs; exact hz1

theorem hostLinkMtuZero_unsent_chosen {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (hz : HostLinkMtuZero s)
    (h : Tcp.unsent_chosen mem s now = ok s') :
    HostLinkMtuZero s' := by
  unfold Tcp.unsent_chosen at h
  obtain ⟨⟨now1, s1⟩, hclk, h⟩ := bind_ok_inv h
  have hz1 := hostLinkMtuZero_step_clock mem hz hclk
  simp only [uncurry_apply_pair] at h
  cases hprep : s1.prepared with
  | Nothing => rw [hprep] at h; obtain rfl := ok_inj h; exact hz1
  | Reset =>
    rw [hprep] at h
    obtain ⟨⟨_, s2⟩, htk, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain rfl := ok_inj h
    unfold Tcp.take_owed at htk
    obtain ⟨_, _, htk⟩ := bind_ok_inv htk
    obtain ⟨_, _, htk⟩ := bind_ok_inv htk
    obtain ⟨_, _, htk⟩ := bind_ok_inv htk
    obtain ⟨_, _, htk⟩ := bind_ok_inv htk
    simp only [lift, bind_ok] at htk
    split at htk <;> (obtain ⟨_, hs2⟩ := Prod.mk.inj (ok_inj htk); subst hs2; exact hz1)
  | Row at_ =>
    rw [hprep] at h
    obtain ⟨⟨o, back⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨t, ht, h⟩ := bind_ok_inv h
    obtain ⟨next, _, h⟩ := bind_ok_inv h
    obtain ⟨cnt, _, h⟩ := bind_ok_inv h
    split at h <;> (obtain rfl := ok_inj h; exact hz1)

theorem hostLinkMtuZero_too_large_chosen {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {mtu : U32}
    (hz : HostLinkMtuZero s)
    (h : Tcp.too_large_chosen mem s now mtu = ok s') :
    HostLinkMtuZero s' := by
  unfold Tcp.too_large_chosen at h
  cases hprep : s.prepared with
  | Nothing => rw [hprep] at h; exact hostLinkMtuZero_unsent_chosen mem hz h
  | Reset => rw [hprep] at h; exact hostLinkMtuZero_unsent_chosen mem hz h
  | Row at_ =>
    rw [hprep] at h
    obtain ⟨⟨o, back⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases o with
    | none =>
      simp only at h
      exact hostLinkMtuZero_unsent_chosen mem (s := { s with rows := back none, prepared := .Row at_ }) hz h
    | some c =>
      dsimp only at h
      obtain ⟨c1, _, h⟩ := bind_ok_inv h
      split at h
      · obtain rfl := ok_inj h
        exact hz
      · exact hostLinkMtuZero_unsent_chosen mem
          (s := { s with rows := back (some c1), prepared := .Row at_ }) hz h

theorem hostLinkMtuZero_unsent {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (hz : HostLinkMtuZero s)
    (h : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now why = ok s') :
    HostLinkMtuZero s' := by
  change Tcp.refused_chosen mem s now = ok s' at h
  unfold Tcp.refused_chosen at h
  cases hprep : s.prepared with
  | Nothing => rw [hprep] at h; exact hostLinkMtuZero_unsent_chosen mem hz h
  | Reset => rw [hprep] at h; exact hostLinkMtuZero_unsent_chosen mem hz h
  | Row at_ =>
    rw [hprep] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    exact hostLinkMtuZero_too_large_chosen mem hz h

theorem hostLinkMtuZero_emit {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {out out' : Slice U8}
    (hz : HostLinkMtuZero s)
    (h : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s now out = ok (s', out')) :
    HostLinkMtuZero s' := by
  change Tcp.write_chosen mem s now out = ok (s', out') at h
  unfold Tcp.write_chosen at h
  obtain ⟨⟨now1, s1⟩, hclk, h⟩ := bind_ok_inv h
  have hz1 := hostLinkMtuZero_step_clock mem hz hclk
  simp only [uncurry_apply_pair] at h
  cases hprep : s1.prepared with
  | Nothing =>
    rw [hprep] at h
    obtain ⟨hs, _⟩ := Prod.mk.inj (ok_inj h)
    subst hs; exact hz1
  | Reset =>
    rw [hprep] at h
    obtain ⟨⟨s2, out1⟩, hwr, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨hs, _⟩ := Prod.mk.inj (ok_inj h)
    subst hs
    unfold Tcp.write_reset at hwr
    obtain ⟨⟨_, s3⟩, htk, hwr⟩ := bind_ok_inv hwr
    simp only [uncurry_apply_pair] at hwr
    have hz3 : HostLinkMtuZero s3 := by
      unfold Tcp.take_owed at htk
      obtain ⟨_, _, htk⟩ := bind_ok_inv htk
      obtain ⟨_, _, htk⟩ := bind_ok_inv htk
      obtain ⟨_, _, htk⟩ := bind_ok_inv htk
      obtain ⟨_, _, htk⟩ := bind_ok_inv htk
      simp only [lift, bind_ok] at htk
      split at htk <;> (obtain ⟨_, hs3⟩ := Prod.mk.inj (ok_inj htk); subst hs3; exact hz1)
    obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
    obtain ⟨⟨_, _⟩, _, hwr⟩ := bind_ok_inv hwr
    simp only [uncurry_apply_pair] at hwr
    obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
    obtain ⟨⟨_, _⟩, _, hwr⟩ := bind_ok_inv hwr
    simp only [uncurry_apply_pair] at hwr
    obtain ⟨hs, _⟩ := Prod.mk.inj (ok_inj hwr)
    subst hs; exact hz3
  | Row at_ =>
    rw [hprep] at h
    obtain ⟨⟨o, back⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨t, out1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> (obtain ⟨hs, _⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1)

theorem hostLinkMtuZero_deferred {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (hz : HostLinkMtuZero s)
    (h : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem s now = ok s') :
    HostLinkMtuZero s' := by
  change Tcp.deferred_chosen mem s now = ok s' at h
  unfold Tcp.deferred_chosen at h
  obtain ⟨⟨now1, s1⟩, hclk, h⟩ := bind_ok_inv h
  have hz1 := hostLinkMtuZero_step_clock mem hz hclk
  simp only [uncurry_apply_pair] at h
  cases hprep : s1.prepared with
  | Nothing => rw [hprep] at h; obtain rfl := ok_inj h; exact hz1
  | Reset =>
    rw [hprep] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := ok_inj h; exact hz1
  | Row at_ =>
    rw [hprep] at h
    obtain ⟨⟨o, back⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨t, b⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> (obtain rfl := ok_inj h; exact hz1)

/-- With `HostLinkMtuZero s`, `icmp.Conn.path_mtu` with `mtu = 0#u32` and zero
quoted length is a pure identity on `conn`. -/
theorem path_mtu_zero_noop {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    icmp.Conn.path_mtu bR bM eR eM row 0#u32 0#u16 0#u16 = ok row := by
  unfold icmp.Conn.path_mtu
  have hbelow4 : 0#u32 < icmp.MTU_MIN_V4 := by simp [icmp.MTU_MIN_V4]
  have hbelow6 : 0#u32 < icmp.MTU_MIN_V6 := by simp [icmp.MTU_MIN_V6]
  have hrow_id : ∀ n s, n = row.incarnation.ends.network → s = row.incarnation.agreed.stamps →
      ({ row with incarnation := { row.incarnation with
          ends := { row.incarnation.ends with network := n },
          agreed := { row.incarnation.agreed with stamps := s } } } : conn.Conn B E) = row := by
    intro n s hn hs; cases row; simp [hn, hs]
  cases hst : row.incarnation.agreed.stamps <;>
    cases hnet : row.incarnation.ends.network <;>
    simp only [hst, hnet, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      hbelow4, hbelow6, hrow_id _ _ hnet.symm hst.symm]

/-- Under `HostLinkMtuZero s`, `Tcp.refused_chosen` on `Prepared.Row at_`
reduces to `Tcp.unsent_chosen` on `{ s with rows := t }` for a `Rows`-equivalent
table `t`. -/
theorem refused_chosen_row_eq_unsent_chosen {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s : Tcp M Bf Rn Rw Ow} {now : U64} {at_ : Usize} {row : conn.Conn Bf Rn}
    (hz : HostLinkMtuZero s)
    (hp : s.prepared = Prepared.Row at_)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row)) :
    ∃ t : Rw,
      (∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count t =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      Tcp.refused_chosen mem s now = Tcp.unsent_chosen mem { s with rows := t } now := by
  obtain ⟨found, back, hread, hmut⟩ := hRows.1 s.rows at_
  rw [hrow] at hread
  obtain rfl := ok_inj hread
  obtain ⟨hcnt_t, hrow_t⟩ := hRows.2.1 s.rows at_ row back hmut row
  refine ⟨back (some row), ?_, hcnt_t, ?_⟩
  · intro j
    rw [hrow_t j]
    split
    · rename_i hj; subst hj; exact hrow.symm
    · rfl
  · unfold Tcp.refused_chosen
    rw [hp]
    dsimp only
    unfold Tcp.link_mtu_of Tcp.too_large_chosen
    rw [hp]
    simp only [hrow, hmut, bind_ok, uncurry_apply_pair]
    have hnot : ¬ (row.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss) :=
      Nat.lt_irrefl _
    have hz_eq : s.link_mtu = (0#u32, 0#u32) := hz
    rw [hz_eq]
    cases hnet : row.incarnation.ends.network <;>
      simp only [hnet, bind_ok, uncurry_apply_pair, path_mtu_zero_noop, hnot, ↓reduceIte]

end Section1_LinkMtuZero

section Section2_PrepareAndWrite

/-- `tx_ip_fields` with `COLD_TX = 0` matches `(0#u8, none)` under `ColdMaskSound`. -/
theorem cold_tx_zero_ip_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (pl : output.Plan)
    (hcm : ColdMaskSound row)
    (hzero : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8) :
    tx_ip_fields bR bM eR eM row pl = ok (0#u8, none) := by
  have hct_false : coldTx row = false := by
    by_contra htrue
    have hnz := hcm.1 (Bool.eq_true_of_not_eq_false htrue)
    apply hnz
    exact congrArg UScalar.val hzero
  unfold coldTx at hct_false
  simp only [Bool.or_eq_false_iff] at hct_false
  have htos0 : row.settings.tos = 0#u8 := by
    have h1 := hct_false.1.1.1.1.1.1.1.1.1.1.1.1.1
    simpa [bne_eq_false_iff_eq] using h1
  have hhop : row.settings.hop_limit = none := by
    have h2 := hct_false.1.1.1.1.1.1.1.1.1.1.1.1.2
    cases hh : row.settings.hop_limit <;> simp_all
  have hecn : row.incarnation.agreed.ecn = .Off := by
    have h3 := hct_false.1.1.1.1.1.1.1.1.1.1.2
    cases he : row.incarnation.agreed.ecn <;> simp_all
  unfold tx_ip_fields conn.Conn.tx_tos
  simp only [hecn, htos0, hhop, bind_ok, Bool.false_eq_true, ↓reduceIte]
  congr 2

/-- Exact provenance of `s'.built`, `row`, and `hd.requested` when
`prepare` returns `some hd` with `s'.prepared = .Row at_`. -/
theorem prepare_row_origin {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hsel : s'.prepared = Prepared.Row at_)
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h) :
    ∃ (row : conn.Conn Bf Rn) (tos : U8) (hop : Option U8),
      SlotSome mem s' at_ row ∧
      PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len ∧
      tx_ip_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built.plan = ok (tos, hop) ∧
      send_of_with row.incarnation.ends.network hd.len tos hop = ok hd.requested ∧
      hd.len.val = s'.built.header.val + (UScalar.cast UScalarTy.Usize s'.built.plan.text).val := by
  obtain ⟨_, hres | ⟨j, row, hj, hslot, hready⟩⟩ := prepare_some_spec now hd hRel hprep
  · rw [hsel] at hres; cases hres
  · have hj_eq : j = at_ := Prepared.Row.inj (hj.symm.trans hsel)
    subst j
    obtain ⟨n_slot, hn_cnt, hn_lt, hn_row⟩ := hslot
    have hslot_keep : SlotSome mem s' at_ row := ⟨n_slot, hn_cnt, hn_lt, hn_row⟩
    obtain ⟨_, _, rows', _, _⟩ := hRel'.witness
    have hcm := rows'.cold_mask_sound at_ row hslot_keep
    have hprep_eq := hprep
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
      ok (some hd, s') at hprep_eq
    unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep_eq
    obtain ⟨⟨o, s1⟩, -, hprep_eq⟩ := bind_ok_inv hprep_eq
    simp only [uncurry_apply_pair] at hprep_eq
    cases o with
    | none => simp at hprep_eq
    | some len =>
      have hs1_prep : s1.prepared = Prepared.Row at_ := by
        cases hp1 : s1.prepared with
        | Nothing => simp only [hp1] at hprep_eq; simp at hprep_eq
        | Reset =>
          simp only [hp1] at hprep_eq
          obtain ⟨_, _, hprep_eq⟩ := bind_ok_inv hprep_eq
          obtain ⟨_, _, hprep_eq⟩ := bind_ok_inv hprep_eq
          obtain ⟨_, _, hprep_eq⟩ := bind_ok_inv hprep_eq
          obtain ⟨_, hs'⟩ := Prod.mk.inj (ok_inj hprep_eq)
          subst hs'; rw [hp1] at hsel; cases hsel
        | Row j' =>
          simp only [hp1] at hprep_eq
          obtain ⟨o1, _, hprep_eq⟩ := bind_ok_inv hprep_eq
          cases o1 with
          | none => simp at hprep_eq
          | some r1 =>
            obtain ⟨_, _, hprep_eq⟩ := bind_ok_inv hprep_eq
            obtain ⟨_, _, hprep_eq⟩ := bind_ok_inv hprep_eq
            obtain ⟨_, _, hprep_eq⟩ := bind_ok_inv hprep_eq
            obtain ⟨_, hs'⟩ := Prod.mk.inj (ok_inj hprep_eq)
            subst hs'
            exact hsel
      simp only [hs1_prep] at hprep_eq
      obtain ⟨o1, hr1, hprep_eq⟩ := bind_ok_inv hprep_eq
      cases o1 with
      | none => simp at hprep_eq
      | some r1 =>
        obtain ⟨i_mask, hi_mask, hprep_eq⟩ := bind_ok_inv hprep_eq
        simp only [lift] at hi_mask
        obtain rfl : i_mask = (r1.incarnation.cold_mask &&& conn.COLD_TX) := (ok_inj hi_mask).symm
        obtain ⟨⟨b, ⟨tos, hop⟩⟩, hpair, hprep_eq⟩ := bind_ok_inv hprep_eq
        simp only [uncurry_apply_pair] at hprep_eq
        obtain ⟨rq, hrq, hprep_eq⟩ := bind_ok_inv hprep_eq
        obtain ⟨hhd, hs'⟩ := Prod.mk.inj (ok_inj hprep_eq)
        have hhd' := Option.some.inj hhd
        have hs1_rows : s1.rows = s'.rows := by rw [← hs']
        have hs1_built : b = s'.built := by rw [← hs']
        have hlen_eq : len = hd.len := congrArg fictionet_core.layer.Header.len hhd'
        have hrq_eq : rq = hd.requested := congrArg fictionet_core.layer.Header.requested hhd'
        have hr1_eq : r1 = row := by
          rw [hs1_rows] at hr1
          have hslot_r := hn_row
          rw [hr1] at hslot_r
          exact Option.some.inj (ok_inj hslot_r)
        rw [hr1_eq] at hi_mask hpair hrq
        subst hs1_built hlen_eq hrq_eq
        have hbuilt_len : hd.len.val =
            s'.built.header.val + (UScalar.cast UScalarTy.Usize s'.built.plan.text).val :=
          hready.len_eq
        by_cases hnz : ((row.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true
        · simp only [hnz, ↓reduceIte] at hpair
          obtain ⟨p, hp_ip, hpair⟩ := bind_ok_inv hpair
          obtain ⟨hb_eq, hp_eq⟩ := Prod.mk.inj (ok_inj hpair)
          rw [hp_eq] at hp_ip
          rw [hb_eq] at hp_ip
          exact ⟨row, tos, hop, hslot_keep, hready, hp_ip, hrq, hbuilt_len⟩
        · have hzero : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
            apply UScalar.eq_of_val_eq
            simpa [bne_iff_ne] using hnz
          simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hpair
          obtain ⟨hb_eq, hp_eq⟩ := Prod.mk.inj (ok_inj hpair)
          obtain ⟨htos, hhop⟩ := Prod.mk.inj hp_eq
          subst htos hhop
          exact ⟨row, 0#u8, none, hslot_keep, hready,
            cold_tx_zero_ip_fields _ _ _ _ row s'.built.plan hcm hzero, hrq, hbuilt_len⟩

end Section2_PrepareAndWrite

section Section3_WriteTotalAndReading

private theorem u64_add_val {a b c : U64} (h : a + b = ok c) : c.val = a.val + b.val :=
  add_ok a b c h

private theorem wire_total (x : U64) : ∃ w : U32, seq.wire x = ok w ∧ w.val = x.val % 4294967296 := by
  unfold seq.wire
  simp only [lift, bind_ok]
  refine ⟨UScalar.cast .U32 (x &&& 4294967295#u64), rfl, ?_⟩
  rw [UScalar.cast_val_eq, TcpLayerAcceptable.and_low]
  simp only [UScalarTy.numBits]
  rw [show (2 ^ 32 : Nat) = 4294967296 from rfl, Nat.mod_mod]

private theorem tx_tsval_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ ts : U32, conn.Conn.tx_tsval bR bM eR eM row = ok ts := by
  unfold conn.Conn.tx_tsval
  obtain ⟨w, hw, _⟩ := wire_total row.now
  rw [hw, bind_ok]
  exact ⟨_, rfl⟩

private theorem seal_total (header : Slice U8) (sum : fictionet_codec.checksum.Internet)
    (hlen : 18 ≤ header.length) :
    ∃ out : Slice U8, fictionet_proto_tcp.segment.seal header sum = ok out ∧ out.length = header.length := by
  unfold fictionet_proto_tcp.segment.seal
  obtain ⟨c, hc, -⟩ := ok_of_spec (CodecMeaning.value_spec sum)
  rw [hc, bind_ok]
  obtain ⟨out, hout, _⟩ := ok_of_spec (TcpSegmentRfc.put16_spec header 16#usize c (by simpa using hlen))
  refine ⟨out, hout, TcpLayerSegmentOut.seal_length header sum out hlen ?_⟩
  unfold fictionet_proto_tcp.segment.seal
  rw [hc, bind_ok, hout]

private theorem pseudo_const_bound (net : fictionet_proto_tcp.segment.Network) (pc : U64)
    (h : fictionet_proto_tcp.segment.pseudo_const net = ok pc) :
    pc.val < 68719476743 := by
  have hb : ∀ u : U32, (UScalar.cast UScalarTy.U64 u).val ≤ 4294967295 := by
    intro u
    have hbu := u.hBounds
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    · simp [U32.max] at hbu; omega
    · simp [U32.max, UScalarTy.numBits] at hbu ⊢; omega
  have hp : (UScalar.cast UScalarTy.U64 fictionet_proto_tcp.segment.PROTOCOL).val = 6 := by
    simp [fictionet_proto_tcp.segment.PROTOCOL]
  have hquads : ∀ (a : Std.U128) (q : U64),
      fictionet_proto_tcp.segment.quads a = ok q → q.val ≤ 4 * 4294967295 := by
    intro a q hq
    unfold fictionet_proto_tcp.segment.quads at hq
    obtain ⟨i, _, hq⟩ := bind_ok_inv hq
    simp only [lift, bind_ok] at hq
    obtain ⟨i3, _, hq⟩ := bind_ok_inv hq
    obtain ⟨i6, hi6, hq⟩ := bind_ok_inv hq
    obtain ⟨i7, _, hq⟩ := bind_ok_inv hq
    obtain ⟨i10, hi10, hq⟩ := bind_ok_inv hq
    have := add_ok _ _ _ hi6
    have := add_ok _ _ _ hi10
    have := add_ok _ _ _ hq
    have h1 := hb (UScalar.cast UScalarTy.U32 i)
    have h2 := hb (UScalar.cast UScalarTy.U32 i3)
    have h3 := hb (UScalar.cast UScalarTy.U32 i7)
    have h4 := hb (UScalar.cast UScalarTy.U32 a)
    omega
  cases net with
  | V4 s d =>
    unfold fictionet_proto_tcp.segment.pseudo_const at h
    simp only [lift, bind_ok] at h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have := add_ok _ _ _ hi2
    have := add_ok _ _ _ h
    have := hb s
    have := hb d
    omega
  | V6 s d =>
    unfold fictionet_proto_tcp.segment.pseudo_const at h
    obtain ⟨q1, hq1, h⟩ := bind_ok_inv h
    obtain ⟨q2, hq2, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    have := hquads s q1 hq1
    have := hquads d q2 hq2
    have := add_ok _ _ _ hi2
    have := add_ok _ _ _ h
    omega

/-- `output.Conn.write` succeeds with `true` on a fresh slice of length `hd.len`
whenever `row` satisfies `PreparedRowReady`, `HasFourTuple`, `RingWf`, and `send_max_le_buf`. -/
theorem write_total_of_built {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {row : conn.Conn Bf Rn} {b : output.Built} {len : Usize}
    (hready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row b len)
    (_hft : HasFourTuple row.state)
    (hwf : RingWf (bufLaw laws) row.send_buffer)
    (hbuf_bound : b.plan.text.val = 0 ∨
      (row.send.una.val ≤ b.plan.seq.val ∧
        (b.plan.seq.val - row.send.una.val) + b.plan.text.val ≤ row.send_buffer.len.val)) :
    ∃ out' : Slice U8,
      let out0 : Slice U8 := Slice.from (List.replicate len.val 0#u8)
        (by rw [List.length_replicate]; scalar_tac)
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row b out0 = ok (true, out') ∧
      out'.length = len.val := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  let out0 : Slice U8 := Slice.from (List.replicate len.val 0#u8)
    (by rw [List.length_replicate]; scalar_tac)
  have hout0_len : out0.length = len.val := by simp [out0, Slice.length]
  obtain ⟨hpl, htot_le, hml_hi, hhdr_fast, hhdr_full⟩ :=
    build_header_and_len bR bM eR eM row b.plan b hready.cold_tx_sound hready.tx_ok hready.built_ok
  have husize_size : UScalar.max .Usize < UScalar.size .Usize := by
    simp only [UScalar.max, UScalar.size]
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
  have husize_eq : Usize.max = UScalar.max .Usize := TcpLayerTopDataRing.usize_max_eq.symm
  have htext_v : (UScalar.cast UScalarTy.Usize b.plan.text).val = b.plan.text.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    rcases hbuf_bound with h0 | ⟨_, hspan⟩
    · rw [h0]; rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
    · exact lt_of_le_of_lt (by omega : b.plan.text.val ≤ row.send_buffer.len.val) row.send_buffer.len.hBounds
  have hsum_add : b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val ≤ UScalar.max .Usize := by
    have h1 : b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val ≤ row.tx_max_len.val := htot_le
    have husize_ge : 65535 ≤ UScalar.max .Usize := by
      simp only [UScalar.max]
      rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := b.header)
    (y := UScalar.cast UScalarTy.Usize b.plan.text) hsum_add)
  have hlen_eq : Slice.len out0 = i1 := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, hout0_len, hready.len_eq, hi1v]
  have hlen_eq' : ∀ pf, ((Slice.from (List.replicate len.val 0#u8) pf : Slice U8).len != i1) = false := by
    intro pf
    rw [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len_val, Slice.length, hi1v, hready.len_eq]
  have hcopy_step : ∀ (out_mid : Slice U8) (sum_in : fictionet_codec.checksum.Internet),
      out_mid.length = len.val →
      ∃ out_after sum_after,
        (if (UScalar.cast UScalarTy.Usize b.plan.text) > 0#usize then do
          let i4 ← seq.sub0 b.plan.seq row.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out_mid
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text bR bM eR eM row sum_in (UScalar.cast .Usize i4) s4
          ok (index_mut_back1 s6, s5)
        else ok (out_mid, sum_in)) = ok (out_after, sum_after) ∧
        out_after.length = len.val := by
    intro out_mid sum_in hmid_len
    by_cases hgt : (UScalar.cast UScalarTy.Usize b.plan.text) > 0#usize
    · have hgt_v : 0 < b.plan.text.val := by
        have : 0 < (UScalar.cast UScalarTy.Usize b.plan.text).val := hgt
        omega
      rcases hbuf_bound with h0 | ⟨huna_le, hspan_le⟩
      · omega
      have hsub_ok : seq.sub0 b.plan.seq row.incarnation.send.una =
          ok (core.num.U64.saturating_sub b.plan.seq row.incarnation.send.una) := rfl
      let off64 := core.num.U64.saturating_sub b.plan.seq row.incarnation.send.una
      have hoff64 : off64.val = b.plan.seq.val - row.incarnation.send.una.val := by
        simp [off64, RttProofs.saturating_sub_u64_val]
      let offset : Usize := UScalar.cast .Usize off64
      have hoff_v : offset.val = b.plan.seq.val - row.incarnation.send.una.val := by
        rw [UScalar.cast_val_eq, hoff64, Nat.mod_eq_of_lt]
        dsimp only [conn.Conn.send] at huna_le hspan_le
        exact lt_of_le_of_lt (by omega : b.plan.seq.val - row.incarnation.send.una.val ≤ row.send_buffer.len.val)
          row.send_buffer.len.hBounds
      obtain ⟨⟨s4, back4⟩, hs4, _, hs4_len, hback4⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          out_mid (by show b.header.val ≤ out_mid.length; rw [hmid_len, hready.len_eq]; omega))
      simp only at hs4_len hback4
      have hs4_len' : s4.length = b.plan.text.val := by
        rw [hs4_len, hmid_len, hready.len_eq, htext_v]; omega
      have hspan' : offset.val + s4.length ≤ row.send_buffer.len.val := by
        rw [hoff_v, hs4_len']; exact hspan_le
      have hbounded : s4.length + 8 ≤ Usize.max := by
        have : 65543 ≤ Usize.max := by
          rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
        omega
      obtain ⟨sum', out', hcopy, hout'_len, -⟩ :=
        TcpLayerTopDataRing.copy_text_total eR eM (bufLaw laws) row sum_in offset s4 hwf hspan' hbounded
      dsimp only [offset, off64] at hcopy
      simp only [hgt, ↓reduceIte, hsub_ok, lift, bind_ok,
        Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs4, uncurry_apply_pair]
      rw [hcopy, bind_ok]
      refine ⟨back4 out', sum', rfl, ?_⟩
      change (back4 out').val.length = len.val
      rw [hback4]
      have hmid_v : out_mid.val.length = len.val := hmid_len
      have hbh_le : b.header.val ≤ out_mid.val.length := by rw [hmid_v, hready.len_eq]; omega
      have hout'_v : out'.val.length = s4.val.length := hout'_len
      simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
      omega
    · simp only [hgt, ↓reduceIte]
      exact ⟨out_mid, sum_in, rfl, hmid_len⟩
  have htail_step : ∀ (out_mid : Slice U8) (sum_in : fictionet_codec.checksum.Internet),
      out_mid.length = len.val → 20 ≤ b.header.val →
      ∃ out_fin : Slice U8,
        (do
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out_mid
              { «end» := b.header }
          let s5 ← fictionet_proto_tcp.segment.seal s4 sum_in
          ok (true, index_mut_back1 s5)) = ok (true, out_fin) ∧
        out_fin.length = len.val := by
    intro out_mid sum_in hmid_len hhdr20
    obtain ⟨⟨s4, back4⟩, hs4, _, hs4_len, hback4⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
        out_mid (by show b.header.val ≤ out_mid.length; rw [hmid_len, hready.len_eq]; omega))
    simp only at hs4_len hback4
    obtain ⟨s5, hs5, hs5_len⟩ := seal_total s4 sum_in (by omega)
    simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs4, bind_ok, uncurry_apply_pair, hs5]
    refine ⟨back4 s5, rfl, ?_⟩
    change (back4 s5).val.length = len.val
    rw [hback4]
    have hmid_v : out_mid.val.length = len.val := hmid_len
    have hs5_v : s5.val.length = b.header.val := hs5_len.trans hs4_len
    simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
    omega
  change ∃ out', output.Conn.write bR bM eR eM row b out0 = ok (true, out') ∧ out'.length = len.val
  unfold output.Conn.write
  simp only [lift, bind_ok, hi1, hlen_eq, hlen_eq', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨nf, hnf, -⟩ : ∃ nf, output.Conn.needs_full_header bR bM eR eM row b.plan = ok nf ∧ True := by
    unfold output.Conn.needs_full_header; simp [lift]
  rw [hnf, bind_ok]
  cases nf with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨outg, houtg, hhl⟩ := hhdr_full hnf
    have hhdr20 : 20 ≤ b.header.val := by have := hhl.2.2.1; omega
    obtain ⟨⟨s1, back1⟩, hs1, _, hs1_len, hback1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
        out0 (by show b.header.val ≤ out0.length; rw [hout0_len, hready.len_eq]; omega))
    simp only at hs1_len hback1
    obtain ⟨r0, hr0, hp0⟩ := ok_of_spec
      (TcpSegmentRfc.begin_spec row.incarnation.ends.network outg
        (Array.to_slice (Std.Array.empty U8)) s1 (UScalar.cast UScalarTy.Usize b.plan.text))
    have hbeg : output.Conn.begin_syn bR bM eR eM row b s1
        (UScalar.cast UScalarTy.Usize b.plan.text) = ok r0 := by
      unfold output.Conn.begin_syn
      simp only [lift, bind_ok, houtg]
      exact hr0
    have hsum_some : ∃ sum s2, r0 = (some sum, s2) := by
      cases r0 with
      | mk osum s2 =>
        cases osum with
        | none =>
          exfalso
          have hemp : (Array.to_slice (Std.Array.empty U8)).length = 0 := by simp [Std.Array.empty]
          have hsl : Slice.len s1 = b.header := UScalar.eq_of_val_eq (by rw [Slice.len_val, hs1_len])
          rw [hemp, hsl] at hp0
          exact hp0.2 hhl
        | some sum => exact ⟨sum, s2, rfl⟩
    obtain ⟨sum, s2, rfl⟩ := hsum_some
    simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1, bind_ok, uncurry_apply_pair, hbeg]
    have hs2_len : s2.length = b.header.val := by
      rcases hp0 with ⟨_, hs2v, _⟩
      change s2.val.length = b.header.val
      have hopt : 20 + (TcpSegmentRfc.optBytesR outg.options).length +
          (Array.to_slice (Std.Array.empty U8)).val.length ≤ s1.length := by
        have hlen_opt := hhl.2.2.1
        have hdiv : (TcpSegmentRfc.optBytesR outg.options).length ≤
            ((TcpSegmentRfc.optBytesR outg.options).length + 0 + 3) / 4 * 4 := by omega
        have hemp : (Array.to_slice (Std.Array.empty U8)).val.length = 0 := by simp [Std.Array.empty]
        rw [hs1_len, hlen_opt, hemp]; omega
      rw [hs2v, TcpLayerSegmentOut.hdrR_length _ _ _ hopt]
      exact hs1_len
    have hback1_len : (back1 s2).length = len.val := by
      change (back1 s2).val.length = len.val
      rw [hback1]
      have hs2_v : s2.val.length = b.header.val := hs2_len
      change out0.val.length = len.val at hout0_len
      simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
      rw [hout0_len, hready.len_eq]
      omega
    obtain ⟨out_mid, sum_mid, hmid, hmid_len⟩ := hcopy_step (back1 s2) sum hback1_len
    rw [hmid, bind_ok]
    simp only [uncurry_apply_pair]
    exact htail_step out_mid sum_mid hmid_len hhdr20
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hhdr_v := hhdr_fast hnf
    have hhdr20 : 20 ≤ b.header.val := by
      cases hs : row.incarnation.agreed.stamps <;> simp [hs] at hhdr_v <;> omega
    have hack_branch : ∃ ack : U32,
        (if (b.plan.flags &&& arrive.ACK) != 0#u8 then do
          let ack1 ← seq.wire row.incarnation.recv.next
          ok (row, ack1)
        else ok (row, 0#u32)) = ok (row, ack) := by
      split
      · obtain ⟨w, hw, _⟩ := wire_total row.incarnation.recv.next
        rw [hw, bind_ok]; exact ⟨w, rfl⟩
      · exact ⟨0#u32, rfl⟩
    obtain ⟨ack, hack_eq⟩ := hack_branch
    rw [hack_eq, bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨sq32, hsq32, _⟩ := wire_total b.plan.seq
    obtain ⟨⟨s1, back1⟩, hs1, _, hs1_len, hback1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
        out0 (by show b.header.val ≤ out0.length; rw [hout0_len, hready.len_eq]; omega))
    simp only at hs1_len hback1
    have hbase_bound : row.incarnation.tx_base_sum.val < 137438953472 := by
      obtain ⟨pc, hpc, hsum⟩ := hready.tx_ok.1
      change fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc at hpc
      change row.incarnation.tx_base_sum.val = pc.val + row.incarnation.ends.local_port.val +
        row.incarnation.ends.remote_port.val at hsum
      have hpc_v : pc.val < 68719476743 := pseudo_const_bound row.incarnation.ends.network pc hpc
      have hp1 : row.incarnation.ends.local_port.val ≤ 65535 := by have := row.incarnation.ends.local_port.hBounds; simp [U16.max] at this; omega
      have hp2 : row.incarnation.ends.remote_port.val ≤ 65535 := by have := row.incarnation.ends.remote_port.hBounds; simp [U16.max] at this; omega
      omega
    have hag_stamps_on_eq : row.incarnation.agreed.stamps = conn.Stamps.On →
        { row with incarnation := { row.incarnation with
            agreed := { row.incarnation.agreed with stamps := conn.Stamps.On } } } = row := by
      intro hs
      have hag_id : ∀ (a : conn.Agreed), a.stamps = conn.Stamps.On →
          { a with stamps := conn.Stamps.On } = a := by
        intro a ha; cases a; dsimp only at ha; simp [ha]
      have hinc_id : ∀ (inc : conn.Incarnation), { inc with agreed := inc.agreed } = inc := by
        intro inc; cases inc; rfl
      have hconn_id : ∀ (r : conn.Conn Bf Rn), { r with incarnation := r.incarnation } = r := by
        intro r; cases r; rfl
      rw [hag_id row.incarnation.agreed hs]
    have hts_step : ∃ ts : Option (U32 × U32),
        (do
          let (s, b1) ← match row.incarnation.agreed.stamps with
            | .Off => ok (conn.Stamps.Off, false)
            | .On => ok (conn.Stamps.On, true)
          let timestamps ← if b1 = true then do
              let i3 ← conn.Conn.tx_tsval bR bM eR eM
                { row with incarnation := { row.incarnation with agreed := { row.incarnation.agreed with stamps := s } } }
              ok (some (i3, row.incarnation.ts_recent))
            else ok none
          ok timestamps) = ok ts ∧
        s1.length = if ts.isSome then 32 else 20 := by
      cases hs : row.incarnation.agreed.stamps
      · simp [hs, hs1_len, hhdr_v]
      · obtain ⟨ts_v, hts_v⟩ := tx_tsval_total bR bM eR eM row
        simp [hs, hag_stamps_on_eq hs, hts_v, hs1_len, hhdr_v]
    obtain ⟨ts, hts_eq, hhdr_sz⟩ := hts_step
    have hpkt_sz : s1.length + (UScalar.cast UScalarTy.Usize b.plan.text).val ≤ row.incarnation.tx_max_len.val := by
      rw [hs1_len]; exact htot_le
    obtain ⟨sum, s3, hbeg, hs3_len⟩ := TcpLayerSegmentOut.begin_established_total
      row.incarnation.tx_base_sum row.incarnation.tx_max_len
      row.incarnation.ends.local_port row.incarnation.ends.remote_port
      sq32 ack b.plan.flags b.window ts s1 (UScalar.cast UScalarTy.Usize b.plan.text)
      hbase_bound hml_hi hhdr_sz hpkt_sz
    have hfinish_after_beg :
        ∃ out', (do
          let (out_mid, sum_mid) ←
            if (UScalar.cast UScalarTy.Usize b.plan.text) > 0#usize then do
              let i4 ← seq.sub0 b.plan.seq row.incarnation.send.una
              let (s4, index_mut_back1) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) (back1 s3)
                  { start := b.header }
              let (s5, s6) ← output.Conn.copy_text bR bM eR eM row sum
                (UScalar.cast UScalarTy.Usize i4) s4
              ok (index_mut_back1 s6, s5)
            else ok (back1 s3, sum)
          let (s4, index_mut_back1) ←
            core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := b.header } out_mid
          let s5 ← fictionet_proto_tcp.segment.seal s4 sum_mid
          ok (true, index_mut_back1 s5)) = ok (true, out') ∧ out'.length = len.val := by
      have hback1_len : (back1 s3).length = len.val := by
        change (back1 s3).val.length = len.val
        rw [hback1]
        have hs3_v : s3.val.length = b.header.val := hs3_len.trans hs1_len
        change out0.val.length = len.val at hout0_len
        simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
        rw [hout0_len, hready.len_eq]
        omega
      obtain ⟨out_mid, sum_mid, hmid, hmid_len⟩ := hcopy_step (back1 s3) sum hback1_len
      obtain ⟨out_fin, htail_eq, htail_len⟩ := htail_step out_mid sum_mid hmid_len hhdr20
      refine ⟨out_fin, ?_, htail_len⟩
      rw [hmid, bind_ok]
      simp only [uncurry_apply_pair]
      simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] at htail_eq
      exact htail_eq
    cases hs_m : row.incarnation.agreed.stamps <;> simp only [hs_m, bind_ok, uncurry_apply_pair]
    · simp only [Bool.false_eq_true, ↓reduceIte, hsq32, bind_ok,
        Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1, uncurry_apply_pair]
      have hts_none : ts = none := by
        cases ts with | none => rfl | some _ => simp [hs_m, hhdr_v, hs1_len] at hhdr_sz
      subst hts_none
      rw [hbeg, bind_ok]; simp only [uncurry_apply_pair]
      have hag_stamps_off_eq : { row with incarnation := { row.incarnation with
          agreed := { row.incarnation.agreed with stamps := conn.Stamps.Off } } } = row := by
        have hag_id : ∀ (a : conn.Agreed), a.stamps = conn.Stamps.Off →
            { a with stamps := conn.Stamps.Off } = a := by
          intro a ha; cases a; dsimp only at ha; simp [ha]
        rw [hag_id row.incarnation.agreed hs_m]
      rw [hag_stamps_off_eq]
      exact hfinish_after_beg
    · obtain ⟨ts_v, hts_v⟩ := tx_tsval_total bR bM eR eM row
      simp only [↓reduceIte, hag_stamps_on_eq hs_m, hts_v, bind_ok, hsq32,
        Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1, uncurry_apply_pair]
      have hts_some : ts = some (ts_v, row.incarnation.ts_recent) := by
        simp [hs_m, hag_stamps_on_eq hs_m, hts_v] at hts_eq; exact hts_eq.symm
      rw [← hts_some, hbeg, bind_ok]; simp only [uncurry_apply_pair]
      exact hfinish_after_beg

end Section3_WriteTotalAndReading

section Section4A_SentTotal

private theorem resend_waits_total {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {row : conn.Conn Bf Rn}
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (huna_le : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (pl : output.Plan) :
    ∃ b : Bool, output.Conn.resend_waits mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row pl = ok b := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  unfold output.Conn.resend_waits
  split
  · exact ⟨false, rfl⟩
  · split
    · exact ⟨false, rfl⟩
    · split
      · cases hs : row.incarnation.agreed.stamps
        · simp [hs]
        · simp only [hs, ↓reduceIte, bind_ok]
          cases hst : row.incarnation.state <;> simp only [hst, bind_ok]
          all_goals
            first
            | exact ⟨false, rfl⟩
            | (
                let row' : conn.Conn Bf Rn :=
                  { row with incarnation := { row.incarnation with
                      agreed := { row.incarnation.agreed with stamps := conn.Stamps.On } } }
                have hsack' : TcpLayerSackInv.SackBoardInv (runsLaw laws) row' := by
                  cases row; exact hsack
                have hp_res : ∃ o, output.Conn.plan_resend bR bM eR eM row' = ok o := by
                  unfold output.Conn.plan_resend
                  cases hres : row.incarnation.resend
                  · simp only [row', hres, bind_ok]
                    exact TcpLayerTopTimersPlan.plan_first_total bR bM eR eM (runsLaw laws) row' hsack' hmax_lt huna_le
                  · simp only [row', hres, bind_ok]
                    exact TcpLayerTopTimersPlan.plan_first_total bR bM eR eM (runsLaw laws) row' hsack' hmax_lt huna_le
                  · simp only [row', hres, bind_ok]
                    exact TcpLayerTopTimersPlan.plan_lost_total bR bM eR eM (runsLaw laws) row' hsack' hmss hmax_lt hspan
                obtain ⟨o, ho⟩ := hp_res
                have hrow_eq :
                    ({ row with incarnation := { row.incarnation with
                        state := row.incarnation.state,
                        agreed := { row.incarnation.agreed with stamps := conn.Stamps.On } } } :
                        conn.Conn Bf Rn) = row' := by
                  cases row; rfl
                change ∃ b, (do
                  let o1 ← output.Conn.plan_resend bR bM eR eM
                    { row with incarnation := { row.incarnation with
                        state := row.incarnation.state,
                        agreed := { row.incarnation.agreed with stamps := conn.Stamps.On } } }
                  match o1 with
                  | none => ok false
                  | some rs => if rs.text > 0#u64 then ok true else ok false) = ok b
                rw [hrow_eq, ho, bind_ok]
                cases o with
                | none => exact ⟨false, rfl⟩
                | some rs =>
                  dsimp only
                  by_cases h : rs.text > 0#u64
                  · simp only [h, ↓reduceIte]; exact ⟨true, rfl⟩
                  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact ⟨false, rfl⟩)
      · exact ⟨false, rfl⟩

private theorem u64_add_exists {a b : U64} (hle : a.val + b.val ≤ U64.max) :
    ∃ c : U64, a + b = ok c ∧ c.val = a.val + b.val := by
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by simpa using hle))
  exact ⟨c, hc, hcv⟩

private theorem resent_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (start text prev_max : U64)
    (hadd : start.val < prev_max.val → start.val + text.val ≤ U64.max) :
    ∃ c1, output.Conn.resent bR bM eR eM row start text prev_max = ok c1 ∧
      c1.incarnation.state = row.incarnation.state ∧
      c1.incarnation.send = row.incarnation.send ∧
      c1.incarnation.agreed = row.incarnation.agreed ∧
      c1.incarnation.congestion.cwnd = row.incarnation.congestion.cwnd ∧
      c1.incarnation.congestion.ssthresh = row.incarnation.congestion.ssthresh ∧
      c1.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      c1.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      c1.incarnation.rtt = row.incarnation.rtt ∧
      c1.incarnation.recv = row.incarnation.recv ∧
      c1.incarnation.cold_mask = row.incarnation.cold_mask ∧
      c1.settings = row.settings ∧
      c1.incarnation.idle = row.incarnation.idle ∧
      c1.incarnation.last_send = row.incarnation.last_send ∧
      c1.incarnation.timers = row.incarnation.timers ∧
      c1.incarnation.keep_alive_from = row.incarnation.keep_alive_from ∧
      c1.incarnation.outstanding_since = row.incarnation.outstanding_since ∧
      c1.incarnation.keep_alive_at = row.incarnation.keep_alive_at ∧
      c1.incarnation.user_timeout_at = row.incarnation.user_timeout_at ∧
      c1.incarnation.probes_unanswered = row.incarnation.probes_unanswered ∧
      c1.incarnation.probe_answered = row.incarnation.probe_answered ∧
      c1.incarnation.retrans = row.incarnation.retrans ∧
      c1.incarnation.ecn = row.incarnation.ecn ∧
      c1.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
      c1.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
      c1.incarnation.send_cold.ts_offset = row.incarnation.send_cold.ts_offset ∧
      c1.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      c1.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      c1.incarnation.send_cold.limited_credit = row.incarnation.send_cold.limited_credit ∧
      c1.incarnation.send_cold.limited_sent = row.incarnation.send_cold.limited_sent ∧
      c1.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent ∧
      c1.incarnation.send_cold.largest_flight_segment = row.incarnation.send_cold.largest_flight_segment ∧
      c1.incarnation.recv_cold = row.incarnation.recv_cold ∧
      c1.send_buffer = row.send_buffer ∧
      c1.recv_buffer = row.recv_buffer ∧
      c1.early = row.early ∧
      c1.sacked = row.sacked ∧
      c1.reset = row.reset ∧
      c1.reopen = row.reopen ∧
      c1.reports = row.reports ∧
      c1.now = row.now := by
  unfold output.Conn.resent
  by_cases hskip : ((start >= prev_max) || (text = 0#u64)) = true
  · simp only [hskip, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩; repeat (first | exact rfl | constructor)
  · have hlt : start.val < prev_max.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hskip
      have h1 : ¬ (prev_max.val ≤ start.val) := hskip.1
      omega
    obtain ⟨i, hi, _⟩ := u64_add_exists (hadd hlt)
    have hsub : ∀ a b : U64, seq.sub0 a b = ok (core.num.U64.saturating_sub a b) := fun _ _ => rfl
    simp only [hskip, Bool.false_eq_true, ↓reduceIte, hi, bind_ok]
    cases hrep : row.incarnation.congestion.repair <;>
      cases hres : row.incarnation.resend <;>
      simp only [hrep, hres, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, uncurry_apply_pair, hsub]
    all_goals
      first
      | (refine ⟨_, rfl, ?_⟩; repeat (first | exact rfl | constructor))
      | (split <;> (refine ⟨_, rfl, ?_⟩; repeat (first | exact rfl | constructor)))

private theorem coldMaskSound_of {Bf Rn : Type} {r r' : conn.Conn Bf Rn}
    (hcm : ColdMaskSound r)
    (hmask : r'.incarnation.cold_mask = r.incarnation.cold_mask)
    (htx : coldTx r' = coldTx r)
    (hrx : coldRx r' = true → coldRx r = true) :
    ColdMaskSound r' := by
  constructor
  · intro h
    change (r'.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0
    rw [hmask]; exact hcm.1 (by rwa [← htx])
  · intro h
    change (r'.incarnation.cold_mask.val &&& conn.COLD_RX.val) ≠ 0
    rw [hmask]; exact hcm.2 (hrx h)

private theorem syn_of_syn_fin_syn (flags : U8)
    (h : ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8) :
    (flags &&& arrive.SYN) ≠ 0#u8 := by
  intro hz
  apply h
  have h1 : arrive.SYN = 2#u8 := by simp [arrive.SYN]
  have h2 : arrive.FIN = 1#u8 := by simp [arrive.FIN]
  rw [h1] at hz
  rw [h1, h2]
  apply UScalar.eq_of_val_eq
  have hzv : (flags &&& 2#u8).val = 0 := congrArg UScalar.val hz
  have hband : (flags &&& 2#u8).val = flags.val &&& 2 := rfl
  have hband2 : ((flags &&& (2#u8 ||| 1#u8)) &&& 2#u8).val = (flags.val &&& (2 ||| 1)) &&& 2 := rfl
  rw [hband] at hzv
  rw [hband2]
  rw [Nat.and_assoc, show (2 ||| 1) &&& 2 = 2 from by decide]
  exact hzv

private theorem idle_on_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    alive.Conn.idle_on bR bM eR eM row =
      ok (match row.incarnation.idle with | .Off => false | .On => true) := by
  unfold alive.Conn.idle_on
  cases row.incarnation.idle <;> rfl

private theorem fromU64Bool_val (b : Bool) :
    (core.convert.num.FromU64Bool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

private theorem sent_cold_preserves_idle {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} {pl : output.Plan} {prev_max endSeq now : U64}
    (h : output.Conn.sent_cold bR bM eR eM row pl prev_max endSeq now = ok row') :
    row'.incarnation.idle = row.incarnation.idle := by
  have htail : ∀ {r0 r1 : conn.Conn B E},
      TcpLayerTopTimersEmitSent.sentColdTail bR bM eR eM r0 pl prev_max endSeq now = ok r1 →
      r0.incarnation.idle = row.incarnation.idle →
      r1.incarnation.idle = row.incarnation.idle := by
    intro r0 r1 ht hr0
    unfold TcpLayerTopTimersEmitSent.sentColdTail at ht
    obtain ⟨s1, hs1, ht⟩ := bind_ok_inv ht
    have hs1_id : s1.incarnation.idle = r0.incarnation.idle := by
      split at hs1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
        obtain rfl := ok_inj hs1
        split
        · rfl
        · dsimp only; split <;> rfl
      · obtain rfl := ok_inj hs1; rfl
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨s2, hs2, ht⟩ := bind_ok_inv ht
    have hs2_id : s2.incarnation.idle = s1.incarnation.idle := by
      split at hs2
      · obtain ⟨hs2_eq, _⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hs2
        rw [hs2_eq]
      · obtain rfl := ok_inj hs2; rfl
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    split at ht
    · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain rfl := ok_inj ht; exact hs2_id.trans (hs1_id.trans hr0)
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht; obtain rfl := ok_inj ht; exact hs2_id.trans (hs1_id.trans hr0)
    · obtain rfl := ok_inj ht; exact hs2_id.trans (hs1_id.trans hr0)
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h; rfl
    · exact htail h rfl
  · exact htail h rfl

private theorem conn_mk_eta {Bf Rn : Type} (c : conn.Conn Bf Rn) :
    ({
      incarnation := {
        state := c.incarnation.state,
        ack_owed := c.incarnation.ack_owed,
        idle := c.incarnation.idle,
        resend := c.incarnation.resend,
        keep_alive_owed := c.incarnation.keep_alive_owed,
        ts_recent := c.incarnation.ts_recent,
        cold_mask := c.incarnation.cold_mask,
        has_rx_ack_window := c.incarnation.has_rx_ack_window,
        last_rx_ack_window := c.incarnation.last_rx_ack_window,
        last_ack_sent := c.incarnation.last_ack_sent,
        last_send := c.incarnation.last_send,
        ends := c.incarnation.ends,
        tx_base_sum := c.incarnation.tx_base_sum,
        tx_max_len := c.incarnation.tx_max_len,
        agreed := c.incarnation.agreed,
        timers := {
          retransmit := c.incarnation.timers.retransmit,
          persist := c.incarnation.timers.persist,
          time_wait := c.incarnation.timers.time_wait,
          ack := c.incarnation.timers.ack,
          idle := c.incarnation.timers.idle,
          wake := c.incarnation.timers.wake
        },
        send := c.incarnation.send,
        recv := c.incarnation.recv,
        congestion := c.incarnation.congestion,
        rtt := c.incarnation.rtt,
        rtt_config := c.incarnation.rtt_config,
        opened := c.incarnation.opened,
        isn := c.incarnation.isn,
        probes_unanswered := c.incarnation.probes_unanswered,
        probe_answered := c.incarnation.probe_answered,
        last_heard := c.incarnation.last_heard,
        keep_alive_from := c.incarnation.keep_alive_from,
        outstanding_since := c.incarnation.outstanding_since,
        keep_alive_at := c.incarnation.keep_alive_at,
        user_timeout_at := c.incarnation.user_timeout_at,
        soft_error := c.incarnation.soft_error,
        retrans := c.incarnation.retrans,
        karn := c.incarnation.karn,
        challenge := c.incarnation.challenge,
        ecn := c.incarnation.ecn,
        send_cold := c.incarnation.send_cold,
        recv_cold := c.incarnation.recv_cold,
        cc := c.incarnation.cc,
        tw_at_far := c.incarnation.tw_at_far
      },
      recovery_exit := c.recovery_exit,
      settings := c.settings,
      owes := c.owes,
      changed := c.changed,
      now := c.now,
      bound := c.bound,
      reset := c.reset,
      generation := c.generation,
      reports := c.reports,
      reopen := c.reopen,
      sacked := c.sacked,
      send_buffer := c.send_buffer,
      recv_buffer := c.recv_buffer,
      early := c.early
    } : conn.Conn Bf Rn) = c := rfl

private theorem sent_tail_total {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (b : output.Built)
    (now : U64) (self1 : conn.Conn Bf Rn) (syn_fin : U8) (end1 : U64)
    (hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    ∀ (self5b : conn.Conn Bf Rn) (tc2 : Bool),
    HasFourTuple self5b.incarnation.state →
    self5b.incarnation.send.iss = row.incarnation.send.iss →
    self5b.incarnation.send.una = row.incarnation.send.una →
    self5b.incarnation.idle = row.incarnation.idle →
    self5b.incarnation.agreed = row.incarnation.agreed →
    (b.plan.text = 0#u64 → ColdMaskSound self5b) →
    ∃ (after : conn.Conn Bf Rn), (do
      let self6 : conn.Conn Bf Rn ←
        if syn_fin != 0#u8 then
          if b.plan.text = 0#u64 then
            if (self5b.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true then
              output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst self5b b.plan
                row.incarnation.send.max end1 now
            else ok self5b
          else ok self5b
        else ok self5b
      let unsent : U64 ← conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst self6
      let (i27, timer_changed2) ←
        if (unsent = 0#u64) || (self6.incarnation.send.next != self6.incarnation.send.una) then
          if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, tc2)
        else
          if self6.incarnation.timers.persist = seq.FAR then do
            let i28 : U64 ← output.Conn.persist_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst self6
            ok (core.num.U64.saturating_add now i28, true)
          else ok (self6.incarnation.timers.persist, tc2)
      let self7 : conn.Conn Bf Rn ←
        if (match self1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true then
          alive.Conn.arm_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { self6 with incarnation := { self6.incarnation with
              timers := { self6.incarnation.timers with persist := i27 } } }
        else
          ok { self6 with incarnation := { self6.incarnation with
            timers := { self6.incarnation.timers with persist := i27 } } }
      let self8 : conn.Conn Bf Rn ←
        if timer_changed2 then do
          let t1 ← conn.Timers.settle self7.incarnation.timers
          ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
        else ok self7
      let (self9, more_text) ←
        if unsent > 0#u64 then do
          let (n, b8) ← match self8.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)
          let b9 ← seq.reached self8.incarnation.timers.persist self8.now
          ok ({ self8 with settings := { self8.settings with nagle := n } },
            (((unsent >= self8.incarnation.agreed.send_mss) || b8) ||
            (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
        else ok (self8, false)
      let (f, b8) ← match self9.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)
      let (r9, b9) ← @conn.Resend.rec
        (fun _ => Result (conn.Resend × Bool)) (ok (conn.Resend.No, true))
        (ok (conn.Resend.First, false)) (ok (conn.Resend.Lost, false))
        self9.incarnation.resend
      let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r10, b11) ← match self9.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
      if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) &&
        (¬ b10)) && b11) && (self9.incarnation.send.next != self9.incarnation.send.iss) then
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9, keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          owes := false, reset := r10 }
      else
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9, keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          reset := r10 }) = ok after := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set idle : Bool := match self1.incarnation.idle with | .Off => false | .On => true
  intro self5b tc2 hs6_ft hs6_iss hs6_una hs6_id hs6_ag hcm6_zero
  have hstep7 : ∃ self6, (if syn_fin != 0#u8 then
        if b.plan.text = 0#u64 then
          if (self5b.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true then
            output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst self5b b.plan row.incarnation.send.max end1 now
          else ok self5b
        else ok self5b
      else ok self5b) = ok self6 ∧
      HasFourTuple self6.incarnation.state ∧
      self6.incarnation.send.iss = row.incarnation.send.iss ∧
      self6.incarnation.send.una = row.incarnation.send.una ∧
      self6.incarnation.idle = row.incarnation.idle ∧
      self6.incarnation.agreed = row.incarnation.agreed := by
    by_cases hsf_nz : (syn_fin != 0#u8) = true
    · simp only [hsf_nz, ↓reduceIte]
      by_cases htxt0 : b.plan.text = 0#u64
      · simp only [htxt0, ↓reduceIte]
        by_cases hm_nz : ((self5b.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true
        · obtain ⟨self6, hsc6, _, hsc_st, _, _, _, hsc_snd, _, _, _, hsc_ag, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
            TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM self5b b.plan row.incarnation.send.max end1 now (hcm6_zero htxt0)
          change output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst self5b b.plan row.incarnation.send.max end1 now = ok self6 at hsc6
          simp only [hm_nz, ↓reduceIte, hsc6]
          refine ⟨self6, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsc_st]; exact hs6_ft
          · rw [hsc_snd]; exact hs6_iss
          · rw [hsc_snd]; exact hs6_una
          · exact (sent_cold_preserves_idle bR bM eR eM hsc6).trans hs6_id
          · rw [hsc_ag]; exact hs6_ag
        · simp only [hm_nz, Bool.false_eq_true, ↓reduceIte]
          exact ⟨self5b, rfl, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag⟩
      · simp only [htxt0, ↓reduceIte]
        exact ⟨self5b, rfl, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag⟩
    · simp only [hsf_nz, Bool.false_eq_true, ↓reduceIte]
      exact ⟨self5b, rfl, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag⟩
  obtain ⟨self6, hs7_eq, hs7_ft, hs7_iss, hs7_una, hs7_id, hs7_ag⟩ := hstep7
  rw [hs7_eq, bind_ok]
  obtain ⟨unsent_v, huns_eq, _⟩ := TcpLayerTopTimersTickRto.conn_unsent_spec bR bM eR eM self6
  change conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst self6 = ok unsent_v at huns_eq
  rw [huns_eq, bind_ok]
  have hpers_ex : ∃ p_t tc3, (if (unsent_v = 0#u64) || (self6.incarnation.send.next != self6.incarnation.send.una) then
        if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
        else ok (self6.incarnation.timers.persist, tc2)
      else
        if self6.incarnation.timers.persist = seq.FAR then do
          let i28 ← output.Conn.persist_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst self6
          ok (core.num.U64.saturating_add now i28, true)
        else ok (self6.incarnation.timers.persist, tc2)) = ok (p_t, tc3) := by
    by_cases hu : ((unsent_v = 0#u64) || (self6.incarnation.send.next != self6.incarnation.send.una)) = true
    · simp only [hu, ↓reduceIte]; split <;> exact ⟨_, _, rfl⟩
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hpf : self6.incarnation.timers.persist = seq.FAR
      · obtain ⟨d, hd, _⟩ := TcpLayerTopTimersEmitRow.persist_ms_spec bR bM eR eM self6
        change output.Conn.persist_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst self6 = ok d at hd
        simp only [hpf, ↓reduceIte, hd, bind_ok]
        exact ⟨_, _, rfl⟩
      · simp only [hpf, ↓reduceIte]; exact ⟨_, _, rfl⟩
  obtain ⟨p_t, tc3, hpers_eq⟩ := hpers_ex
  rw [hpers_eq, bind_ok]; dsimp only [uncurry_apply_pair]
  set pre7 : conn.Conn Bf Rn := { self6 with
    incarnation := { self6.incarnation with
      timers := { self6.incarnation.timers with persist := p_t } } }
  have hstep8 : ∃ self7, (if idle then alive.Conn.arm_idle bR bM eR eM pre7 else ok pre7) = ok self7 := by
    cases idle
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨pre7, rfl⟩
    · obtain ⟨ka, ut, idle_t, wake_t, harm, _⟩ := TcpLayerTopTimersTickRow.arm_idle_spec bR bM eR eM pre7
        (fun _ => by rw [hs7_iss, hs7_una]; exact hiss_una)
      simp only [↓reduceIte, harm]; exact ⟨_, rfl⟩
  obtain ⟨self7, hs8_eq⟩ := hstep8
  dsimp only [bR, bM, eR, eM, pre7, idle] at hs8_eq
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
    [uncurry_apply_pair]
  rw [hs8_eq, bind_ok]
  have hstep9 : ∃ self8, (if tc3 then do
      let t1 ← conn.Timers.settle self7.incarnation.timers
      ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
    else ok self7) = ok self8 := by
    cases tc3
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨self7, rfl⟩
    · obtain ⟨w, hw, _⟩ := TcpLayerTopTimersTickRow.timers_settle_spec self7.incarnation.timers
      simp only [↓reduceIte, hw, bind_ok]; exact ⟨_, rfl⟩
  obtain ⟨self8, hs9_eq⟩ := hstep9
  rw [hs9_eq, bind_ok]
  have hstep10 : ∃ self9 more_text, (if unsent_v > 0#u64 then do
        let (n, b8) ← match self8.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)
        let b9 ← seq.reached self8.incarnation.timers.persist self8.now
        ok ({ self8 with settings := { self8.settings with nagle := n } },
          (((unsent_v >= self8.incarnation.agreed.send_mss) || b8) ||
          (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
      else ok (self8, false)) = ok (self9, more_text) := by
    by_cases hu : unsent_v > 0#u64
    · simp only [hu, ↓reduceIte]
      have hn : ∃ n b8, (match self8.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)) = ok (n, b8) := by
        cases self8.settings.nagle <;> exact ⟨_, _, rfl⟩
      obtain ⟨n, b8, hn⟩ := hn
      rw [hn, bind_ok]
      simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
      have hrc : ∃ b9, seq.reached self8.incarnation.timers.persist self8.now = ok b9 := by
        unfold seq.reached; exact ⟨_, rfl⟩
      obtain ⟨b9, hrc⟩ := hrc
      rw [hrc, bind_ok]
      exact ⟨_, _, rfl⟩
    · simp only [hu, ↓reduceIte]; exact ⟨self8, false, rfl⟩
  obtain ⟨self9, more_text, hs10_eq⟩ := hstep10
  rw [hs10_eq, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  have hf_ex : ∃ f b8, (match self9.incarnation.send.fin with
      | conn.Fin.None => ok (conn.Fin.None, true)
      | conn.Fin.Queued => ok (conn.Fin.Queued, false)
      | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)) = ok (f, b8) := by
    cases self9.incarnation.send.fin <;> exact ⟨_, _, rfl⟩
  obtain ⟨f, b8, hf_ex⟩ := hf_ex
  have hr9_ex : ∃ r9 b9, (conn.Resend.rec (ok (conn.Resend.No, true))
      (ok (conn.Resend.First, false)) (ok (conn.Resend.Lost, false))
      self9.incarnation.resend) = ok (r9, b9) := by
    cases self9.incarnation.resend <;> exact ⟨_, _, rfl⟩
  obtain ⟨r9, b9, hr9_ex⟩ := hr9_ex
  have hka1_ex : ∃ ka1 b10, (match self9.incarnation.keep_alive_owed with
      | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
      | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)) = ok (ka1, b10) := by
    cases self9.incarnation.keep_alive_owed <;> exact ⟨_, _, rfl⟩
  obtain ⟨ka1, b10, hka1_ex⟩ := hka1_ex
  have hr10_ex : ∃ r10 b11, (match self9.reset with
      | conn.Reset.None => ok (conn.Reset.None, true)
      | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)) = ok (r10, b11) := by
    cases self9.reset <;> exact ⟨_, _, rfl⟩
  obtain ⟨r10, b11, hr10_ex⟩ := hr10_ex
  rw [hf_ex, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  rw [hr9_ex, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  rw [hka1_ex, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  rw [hr10_ex, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  split <;> exact ⟨_, rfl⟩

private theorem sent_rearm_total {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (b : output.Built)
    (now : U64) (self1 : conn.Conn Bf Rn) (syn_fin : U8) (end1 : U64)
    (hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    ∀ (self5 self5a : conn.Conn Bf Rn) (tc2a : Bool) (rto : U64) (b2 : Bool),
    ColdMaskSound self5 →
    HasFourTuple self5a.incarnation.state →
    self5a.incarnation.send.iss = row.incarnation.send.iss →
    self5a.incarnation.send.una = row.incarnation.send.una →
    self5a.incarnation.idle = row.incarnation.idle →
    self5a.incarnation.agreed = row.incarnation.agreed →
    (b.plan.text = 0#u64 → self5a = self5) →
    ∃ (after : conn.Conn Bf Rn), (do
      let (s1, b2, i4, r1, ka, i5, i6, b3, i7, i8, i9, e, i10, i11, a, i12, i13,
        i14, i15, i16, i17, s2, r2, c, t, tc_v, o, i18, i19, a1, i20, i21, i22, i23,
        i24, o1, rl, kr, cl, es, sc, rc, c1, b4, rexA, s3, b5, b6, i25, b7, r3, i26, r4,
        rs, r5, r6, r7, r8, timer_changed1) ← do
        let (i49, rl2, es2, b14) ←
          if (end1 != b.plan.seq) &&
              ((self5.incarnation.timers.retransmit = seq.FAR) ||
               (row.incarnation.send.max = self5.incarnation.send.una)) then do
            let (fh, first_deferred) ←
              match self5a.incarnation.retrans.first_handoff with
              | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
              | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
            let (i50, i51, fh1, b15, es3) ←
              if first_deferred then do
                let fh2 : conn.FirstHandoff ← if end1 > row.incarnation.send.max
                  then ok conn.FirstHandoff.None else ok fh
                ok (self5a.incarnation.retrans.una_since, self5a.incarnation.retrans.retransmissions,
                  fh2, self5a.incarnation.retrans.r1_advised, self5a.incarnation.ecn)
              else do
                let (i52, i53, b16) ←
                  if (self5a.incarnation.timers.retransmit = seq.FAR) ||
                    self5a.incarnation.ecn.timer_hold
                  then ok (now, 0#u8, false)
                  else ok (self5a.incarnation.retrans.una_since, self5a.incarnation.retrans.retransmissions,
                    self5a.incarnation.retrans.r1_advised)
                ok (i52, i53, fh, b16, self5a.incarnation.ecn)
            let (es4, at1) ← if first_deferred then do
                let i52 : U64 ← if es3.timer_hold then ok self5a.incarnation.timers.retransmit
                  else ok (core.num.U64.saturating_add now rto)
                ok (es3, i52)
              else ok (es3, core.num.U64.saturating_add now rto)
            let (i52, b16) ← if ((self5a.incarnation.timers.retransmit = seq.FAR) && (¬ es4.timer_hold)) ||
                (at1 > self5a.incarnation.timers.retransmit) then ok (at1, true)
              else ok (self5a.incarnation.timers.retransmit, tc2a)
            ok (i52,
              { self5a.incarnation.retrans with
                una_since := i50,
                retransmissions := i51,
                first_handoff := fh1,
                r1_advised := b15 }, es4, b16)
          else do
            let (i50, b16) ←
              if (((((end1 != b.plan.seq) && (b.plan.seq = self5.incarnation.send.una)) &&
                (b.plan.seq < row.incarnation.send.max)) && (self5.incarnation.send.window > 0#u64)) &&
                (¬ self5.incarnation.ecn.timer_hold)) && b2
              then
                if core.num.U64.saturating_add now rto > self5a.incarnation.timers.retransmit
                then ok (core.num.U64.saturating_add now rto, true)
                else ok (self5a.incarnation.timers.retransmit, tc2a)
              else ok (self5a.incarnation.timers.retransmit, tc2a)
            ok (i50, self5a.incarnation.retrans, self5a.incarnation.ecn, b16)
        ok (self5a.incarnation.state, self5a.incarnation.ack_owed,
          self5a.incarnation.idle, self5a.incarnation.resend,
          self5a.incarnation.keep_alive_owed, self5a.incarnation.ts_recent,
          self5a.incarnation.cold_mask, self5a.incarnation.has_rx_ack_window,
          self5a.incarnation.last_rx_ack_window, self5a.incarnation.last_ack_sent,
          self5a.incarnation.last_send, self5a.incarnation.ends,
          self5a.incarnation.tx_base_sum, self5a.incarnation.tx_max_len,
          self5a.incarnation.agreed, i49,
          self5a.incarnation.timers.persist, self5a.incarnation.timers.time_wait,
          self5a.incarnation.timers.ack, self5a.incarnation.timers.idle,
          self5a.incarnation.timers.wake, self5a.incarnation.send,
          self5a.incarnation.recv, self5a.incarnation.congestion,
          self5a.incarnation.rtt, self5a.incarnation.rtt_config,
          self5a.incarnation.opened, self5a.incarnation.isn,
          self5a.incarnation.probes_unanswered, self5a.incarnation.probe_answered,
          self5a.incarnation.last_heard, self5a.incarnation.keep_alive_from,
          self5a.incarnation.outstanding_since, self5a.incarnation.keep_alive_at,
          self5a.incarnation.user_timeout_at, self5a.incarnation.soft_error,
          rl2, self5a.incarnation.karn, self5a.incarnation.challenge,
          es2, self5a.incarnation.send_cold,
          self5a.incarnation.recv_cold, self5a.incarnation.cc,
          self5a.incarnation.tw_at_far, self5a.recovery_exit, self5a.settings,
          self5a.owes, self5a.changed, self5a.now, self5a.bound, self5a.reset,
          self5a.generation, self5a.reports, self5a.reopen, self5a.sacked,
          self5a.send_buffer, self5a.recv_buffer, self5a.early, b14)
      let self6 : conn.Conn Bf Rn ←
        if syn_fin != 0#u8 then
          if b.plan.text = 0#u64 then
            if (i6 &&& conn.COLD_TX != 0#u8) = true then
              output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                {
                  incarnation := {
                    state := s1, ack_owed := b2, idle := i4, resend := r1,
                    keep_alive_owed := ka, ts_recent := i5, cold_mask := i6,
                    has_rx_ack_window := b3, last_rx_ack_window := i7,
                    last_ack_sent := i8, last_send := i9, ends := e,
                    tx_base_sum := i10, tx_max_len := i11, agreed := a,
                    timers := {
                      retransmit := i12, persist := i13,
                      time_wait := i14, ack := i15, idle := i16, wake := i17
                    },
                    send := s2, recv := r2, congestion := c, rtt := t,
                    rtt_config := tc_v, opened := o, isn := i18,
                    probes_unanswered := i19, probe_answered := a1,
                    last_heard := i20, keep_alive_from := i21,
                    outstanding_since := i22, keep_alive_at := i23,
                    user_timeout_at := i24, soft_error := o1, retrans := rl,
                    karn := kr, challenge := cl, ecn := es, send_cold := sc,
                    recv_cold := rc, cc := c1, tw_at_far := b4
                  },
                  recovery_exit := rexA,
                  settings := s3, owes := b5, changed := b6, now := i25,
                  bound := b7, reset := r3, generation := i26, reports := r4,
                  reopen := rs, sacked := r5, send_buffer := r6,
                  recv_buffer := r7, early := r8
                }
                b.plan row.incarnation.send.max end1 now
            else
              ok ({
                  incarnation := {
                    state := s1, ack_owed := b2, idle := i4, resend := r1,
                    keep_alive_owed := ka, ts_recent := i5, cold_mask := i6,
                    has_rx_ack_window := b3, last_rx_ack_window := i7,
                    last_ack_sent := i8, last_send := i9, ends := e,
                    tx_base_sum := i10, tx_max_len := i11, agreed := a,
                    timers := {
                      retransmit := i12, persist := i13,
                      time_wait := i14, ack := i15, idle := i16, wake := i17
                    },
                    send := s2, recv := r2, congestion := c, rtt := t,
                    rtt_config := tc_v, opened := o, isn := i18,
                    probes_unanswered := i19, probe_answered := a1,
                    last_heard := i20, keep_alive_from := i21,
                    outstanding_since := i22, keep_alive_at := i23,
                    user_timeout_at := i24, soft_error := o1, retrans := rl,
                    karn := kr, challenge := cl, ecn := es, send_cold := sc,
                    recv_cold := rc, cc := c1, tw_at_far := b4
                  },
                  recovery_exit := rexA,
                  settings := s3, owes := b5, changed := b6, now := i25,
                  bound := b7, reset := r3, generation := i26, reports := r4,
                  reopen := rs, sacked := r5, send_buffer := r6,
                  recv_buffer := r7, early := r8
                } : conn.Conn Bf Rn)
          else
            ok ({
                incarnation := {
                  state := s1, ack_owed := b2, idle := i4, resend := r1,
                  keep_alive_owed := ka, ts_recent := i5, cold_mask := i6,
                  has_rx_ack_window := b3, last_rx_ack_window := i7,
                  last_ack_sent := i8, last_send := i9, ends := e,
                  tx_base_sum := i10, tx_max_len := i11, agreed := a,
                  timers := {
                    retransmit := i12, persist := i13,
                    time_wait := i14, ack := i15, idle := i16, wake := i17
                  },
                  send := s2, recv := r2, congestion := c, rtt := t,
                  rtt_config := tc_v, opened := o, isn := i18,
                  probes_unanswered := i19, probe_answered := a1,
                  last_heard := i20, keep_alive_from := i21,
                  outstanding_since := i22, keep_alive_at := i23,
                  user_timeout_at := i24, soft_error := o1, retrans := rl,
                  karn := kr, challenge := cl, ecn := es, send_cold := sc,
                  recv_cold := rc, cc := c1, tw_at_far := b4
                },
                recovery_exit := rexA,
                settings := s3, owes := b5, changed := b6, now := i25,
                bound := b7, reset := r3, generation := i26, reports := r4,
                reopen := rs, sacked := r5, send_buffer := r6,
                recv_buffer := r7, early := r8
              } : conn.Conn Bf Rn)
        else
          ok ({
              incarnation := {
                state := s1, ack_owed := b2, idle := i4, resend := r1,
                keep_alive_owed := ka, ts_recent := i5, cold_mask := i6,
                has_rx_ack_window := b3, last_rx_ack_window := i7,
                last_ack_sent := i8, last_send := i9, ends := e,
                tx_base_sum := i10, tx_max_len := i11, agreed := a,
                timers := {
                  retransmit := i12, persist := i13,
                  time_wait := i14, ack := i15, idle := i16, wake := i17
                },
                send := s2, recv := r2, congestion := c, rtt := t,
                rtt_config := tc_v, opened := o, isn := i18,
                probes_unanswered := i19, probe_answered := a1,
                last_heard := i20, keep_alive_from := i21,
                outstanding_since := i22, keep_alive_at := i23,
                user_timeout_at := i24, soft_error := o1, retrans := rl,
                karn := kr, challenge := cl, ecn := es, send_cold := sc,
                recv_cold := rc, cc := c1, tw_at_far := b4
              },
              recovery_exit := rexA,
              settings := s3, owes := b5, changed := b6, now := i25,
              bound := b7, reset := r3, generation := i26, reports := r4,
              reopen := rs, sacked := r5, send_buffer := r6,
              recv_buffer := r7, early := r8
            } : conn.Conn Bf Rn)
      let unsent : U64 ← conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst self6
      let (i27, timer_changed2) ←
        if (unsent = 0#u64) || (self6.incarnation.send.next != self6.incarnation.send.una) then
          if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, timer_changed1)
        else
          if self6.incarnation.timers.persist = seq.FAR then do
            let i28 : U64 ← output.Conn.persist_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst self6
            ok (core.num.U64.saturating_add now i28, true)
          else ok (self6.incarnation.timers.persist, timer_changed1)
      let self7 : conn.Conn Bf Rn ←
        if (match self1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true then
          alive.Conn.arm_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { self6 with incarnation := { self6.incarnation with
              timers := { self6.incarnation.timers with persist := i27 } } }
        else
          ok { self6 with incarnation := { self6.incarnation with
            timers := { self6.incarnation.timers with persist := i27 } } }
      let self8 : conn.Conn Bf Rn ←
        if timer_changed2 then do
          let t1 ← conn.Timers.settle self7.incarnation.timers
          ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
        else ok self7
      let (self9, more_text) ←
        if unsent > 0#u64 then do
          let (n, b8) ← match self8.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)
          let b9 ← seq.reached self8.incarnation.timers.persist self8.now
          ok ({ self8 with settings := { self8.settings with nagle := n } },
            (((unsent >= self8.incarnation.agreed.send_mss) || b8) ||
            (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
        else ok (self8, false)
      let (f, b8) ← match self9.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)
      let (r9, b9) ← @conn.Resend.rec
        (fun _ => Result (conn.Resend × Bool)) (ok (conn.Resend.No, true))
        (ok (conn.Resend.First, false)) (ok (conn.Resend.Lost, false))
        self9.incarnation.resend
      let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r10, b11) ← match self9.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
      if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) &&
        (¬ b10)) && b11) && (self9.incarnation.send.next != self9.incarnation.send.iss) then
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9, keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          owes := false, reset := r10 }
      else
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9, keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          reset := r10 }) = ok after := by
  let htail := sent_tail_total mem row b now self1 syn_fin end1 hiss_una
  intro self5 self5a tc2a rto b2 hcold5 h5a_ft h5a_iss h5a_una h5a_id h5a_ag h5a_zero
  by_cases hrearm : ((end1 != b.plan.seq) && ((self5.incarnation.timers.retransmit = seq.FAR) ||
      (row.incarnation.send.max = self5.incarnation.send.una))) = true
  · simp only [hrearm, ↓reduceIte]
    have hfh_ex : ∃ fh fd, (match self5a.incarnation.retrans.first_handoff with
        | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
        | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)) = ok (fh, fd) := by
      cases self5a.incarnation.retrans.first_handoff <;> exact ⟨_, _, rfl⟩
    obtain ⟨fh, fd, hfh_ex⟩ := hfh_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hfh_ex, bind_ok, uncurry_apply_pair]
    have hm1_ex : ∃ i50 i51 fh1 b15 es3, (if fd then do
          let fh2 ← if end1 > row.incarnation.send.max
            then ok conn.FirstHandoff.None else ok fh
          ok (self5a.incarnation.retrans.una_since, self5a.incarnation.retrans.retransmissions,
            fh2, self5a.incarnation.retrans.r1_advised, self5a.incarnation.ecn)
        else do
          let (i52, i53, b16) ← if (self5a.incarnation.timers.retransmit = seq.FAR) ||
              self5a.incarnation.ecn.timer_hold
            then ok (now, 0#u8, false)
            else ok (self5a.incarnation.retrans.una_since, self5a.incarnation.retrans.retransmissions,
              self5a.incarnation.retrans.r1_advised)
          ok (i52, i53, fh, b16, self5a.incarnation.ecn)) = ok (i50, i51, fh1, b15, es3) ∧
        (b15 = true → self5a.incarnation.retrans.r1_advised = true) ∧
        es3 = self5a.incarnation.ecn := by
      cases fd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> simp only [bind_ok, uncurry_apply_pair]
        · exact ⟨_, _, _, _, _, rfl, (fun h => by cases h), rfl⟩
        · exact ⟨_, _, _, _, _, rfl, id, rfl⟩
      · simp only [↓reduceIte]
        split <;> simp only [bind_ok, uncurry_apply_pair] <;> exact ⟨_, _, _, _, _, rfl, id, rfl⟩
    obtain ⟨i50, i51, fh1, b15, es3, hm1_eq, hb15, hes3⟩ := hm1_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hm1_eq, bind_ok, uncurry_apply_pair]
    have hm2_ex : ∃ es4 at1, (if fd then do
          let i52 ← if es3.timer_hold then ok self5a.incarnation.timers.retransmit
            else ok (core.num.U64.saturating_add now rto)
          ok (es3, i52)
        else ok (es3, core.num.U64.saturating_add now rto)) = ok (es4, at1) ∧
        es4 = self5a.incarnation.ecn := by
      cases fd
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨es3, _, rfl, hes3⟩
      · simp only [↓reduceIte]; split <;> simp only [bind_ok] <;> exact ⟨es3, _, rfl, hes3⟩
    obtain ⟨es4, at1, hm2_eq, hes4⟩ := hm2_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hm2_eq, bind_ok, uncurry_apply_pair]
    have hm3_ex : ∃ i52 b16, (if ((self5a.incarnation.timers.retransmit = seq.FAR) && (¬ es4.timer_hold)) ||
        (at1 > self5a.incarnation.timers.retransmit) then ok (at1, true)
        else ok (self5a.incarnation.timers.retransmit, tc2a)) = ok (i52, b16) := by
      split <;> exact ⟨_, _, rfl⟩
    obtain ⟨i52, b16, hm3_eq⟩ := hm3_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hm3_eq, bind_ok, uncurry_apply_pair]
    have h5b_ex : ∃ (self5b : conn.Conn Bf Rn),
        (self5a.incarnation.state, self5a.incarnation.ack_owed,
          self5a.incarnation.idle, self5a.incarnation.resend,
          self5a.incarnation.keep_alive_owed, self5a.incarnation.ts_recent,
          self5a.incarnation.cold_mask, self5a.incarnation.has_rx_ack_window,
          self5a.incarnation.last_rx_ack_window, self5a.incarnation.last_ack_sent,
          self5a.incarnation.last_send, self5a.incarnation.ends,
          self5a.incarnation.tx_base_sum, self5a.incarnation.tx_max_len,
          self5a.incarnation.agreed, i52,
          self5a.incarnation.timers.persist, self5a.incarnation.timers.time_wait,
          self5a.incarnation.timers.ack, self5a.incarnation.timers.idle,
          self5a.incarnation.timers.wake, self5a.incarnation.send,
          self5a.incarnation.recv, self5a.incarnation.congestion,
          self5a.incarnation.rtt, self5a.incarnation.rtt_config,
          self5a.incarnation.opened, self5a.incarnation.isn,
          self5a.incarnation.probes_unanswered, self5a.incarnation.probe_answered,
          self5a.incarnation.last_heard, self5a.incarnation.keep_alive_from,
          self5a.incarnation.outstanding_since, self5a.incarnation.keep_alive_at,
          self5a.incarnation.user_timeout_at, self5a.incarnation.soft_error,
          { self5a.incarnation.retrans with
            una_since := i50, retransmissions := i51,
            first_handoff := fh1, r1_advised := b15 },
          self5a.incarnation.karn, self5a.incarnation.challenge,
          es4, self5a.incarnation.send_cold,
          self5a.incarnation.recv_cold, self5a.incarnation.cc,
          self5a.incarnation.tw_at_far, self5a.recovery_exit, self5a.settings,
          self5a.owes, self5a.changed, self5a.now, self5a.bound, self5a.reset,
          self5a.generation, self5a.reports, self5a.reopen, self5a.sacked,
          self5a.send_buffer, self5a.recv_buffer, self5a.early, b16) =
        (self5b.incarnation.state, self5b.incarnation.ack_owed,
          self5b.incarnation.idle, self5b.incarnation.resend,
          self5b.incarnation.keep_alive_owed, self5b.incarnation.ts_recent,
          self5b.incarnation.cold_mask, self5b.incarnation.has_rx_ack_window,
          self5b.incarnation.last_rx_ack_window, self5b.incarnation.last_ack_sent,
          self5b.incarnation.last_send, self5b.incarnation.ends,
          self5b.incarnation.tx_base_sum, self5b.incarnation.tx_max_len,
          self5b.incarnation.agreed, self5b.incarnation.timers.retransmit,
          self5b.incarnation.timers.persist, self5b.incarnation.timers.time_wait,
          self5b.incarnation.timers.ack, self5b.incarnation.timers.idle,
          self5b.incarnation.timers.wake, self5b.incarnation.send,
          self5b.incarnation.recv, self5b.incarnation.congestion,
          self5b.incarnation.rtt, self5b.incarnation.rtt_config,
          self5b.incarnation.opened, self5b.incarnation.isn,
          self5b.incarnation.probes_unanswered, self5b.incarnation.probe_answered,
          self5b.incarnation.last_heard, self5b.incarnation.keep_alive_from,
          self5b.incarnation.outstanding_since, self5b.incarnation.keep_alive_at,
          self5b.incarnation.user_timeout_at, self5b.incarnation.soft_error,
          self5b.incarnation.retrans, self5b.incarnation.karn,
          self5b.incarnation.challenge, self5b.incarnation.ecn,
          self5b.incarnation.send_cold, self5b.incarnation.recv_cold,
          self5b.incarnation.cc, self5b.incarnation.tw_at_far, self5b.recovery_exit, self5b.settings,
          self5b.owes, self5b.changed, self5b.now, self5b.bound, self5b.reset,
          self5b.generation, self5b.reports, self5b.reopen, self5b.sacked,
          self5b.send_buffer, self5b.recv_buffer, self5b.early, b16) ∧
        HasFourTuple self5b.incarnation.state ∧
        self5b.incarnation.send.iss = row.incarnation.send.iss ∧
        self5b.incarnation.send.una = row.incarnation.send.una ∧
        self5b.incarnation.idle = row.incarnation.idle ∧
        self5b.incarnation.agreed = row.incarnation.agreed ∧
        (b.plan.text = 0#u64 → ColdMaskSound self5b) := by
      refine ⟨{ self5a with incarnation := { self5a.incarnation with
          timers := { self5a.incarnation.timers with retransmit := i52 },
          retrans := { self5a.incarnation.retrans with
            una_since := i50, retransmissions := i51,
            first_handoff := fh1, r1_advised := b15 },
          ecn := es4 } }, rfl, h5a_ft, h5a_iss, h5a_una, h5a_id, h5a_ag, fun h0 => ?_⟩
      have h5a_eq5 : self5a = self5 := h5a_zero h0
      apply coldMaskSound_of hcold5 (by simp [h5a_eq5])
      · unfold coldTx; simp [h5a_eq5, hes4]
      · intro hrx
        unfold coldRx at hrx ⊢
        simp only [h5a_eq5, hes4, Bool.or_eq_true] at hrx ⊢
        rcases hrx with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h5a_eq5 ▸ hb15 h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    obtain ⟨self5b, h5b_tup, h5b_ft, h5b_iss, h5b_una, h5b_id, h5b_ag, h5b_cm⟩ := h5b_ex
    have h5b_conn :
        ({
          incarnation := {
            state := self5a.incarnation.state, ack_owed := self5a.incarnation.ack_owed,
            idle := self5a.incarnation.idle, resend := self5a.incarnation.resend,
            keep_alive_owed := self5a.incarnation.keep_alive_owed,
            ts_recent := self5a.incarnation.ts_recent, cold_mask := self5a.incarnation.cold_mask,
            has_rx_ack_window := self5a.incarnation.has_rx_ack_window,
            last_rx_ack_window := self5a.incarnation.last_rx_ack_window,
            last_ack_sent := self5a.incarnation.last_ack_sent,
            last_send := self5a.incarnation.last_send, ends := self5a.incarnation.ends,
            tx_base_sum := self5a.incarnation.tx_base_sum,
            tx_max_len := self5a.incarnation.tx_max_len, agreed := self5a.incarnation.agreed,
            timers := {
              retransmit := i52, persist := self5a.incarnation.timers.persist,
              time_wait := self5a.incarnation.timers.time_wait,
              ack := self5a.incarnation.timers.ack, idle := self5a.incarnation.timers.idle,
              wake := self5a.incarnation.timers.wake },
            send := self5a.incarnation.send, recv := self5a.incarnation.recv,
            congestion := self5a.incarnation.congestion, rtt := self5a.incarnation.rtt,
            rtt_config := self5a.incarnation.rtt_config, opened := self5a.incarnation.opened,
            isn := self5a.incarnation.isn,
            probes_unanswered := self5a.incarnation.probes_unanswered,
            probe_answered := self5a.incarnation.probe_answered,
            last_heard := self5a.incarnation.last_heard,
            keep_alive_from := self5a.incarnation.keep_alive_from,
            outstanding_since := self5a.incarnation.outstanding_since,
            keep_alive_at := self5a.incarnation.keep_alive_at,
            user_timeout_at := self5a.incarnation.user_timeout_at,
            soft_error := self5a.incarnation.soft_error,
            retrans := {
              r2_syn_ms := self5a.incarnation.retrans.r2_syn_ms, una_since := i50,
              probe_since := self5a.incarnation.retrans.probe_since, retransmissions := i51,
              first_handoff := fh1, r1_advised := b15,
              probe_seen := self5a.incarnation.retrans.probe_seen,
              negative_advice_owed := self5a.incarnation.retrans.negative_advice_owed },
            karn := self5a.incarnation.karn, challenge := self5a.incarnation.challenge,
            ecn := es4, send_cold := self5a.incarnation.send_cold,
            recv_cold := self5a.incarnation.recv_cold, cc := self5a.incarnation.cc,
            tw_at_far := self5a.incarnation.tw_at_far },
          recovery_exit := self5a.recovery_exit,
          settings := self5a.settings, owes := self5a.owes, changed := self5a.changed,
          now := self5a.now, bound := self5a.bound, reset := self5a.reset,
          generation := self5a.generation, reports := self5a.reports, reopen := self5a.reopen,
          sacked := self5a.sacked, send_buffer := self5a.send_buffer,
          recv_buffer := self5a.recv_buffer, early := self5a.early } : conn.Conn Bf Rn) = self5b :=
      (congrArg (fun (s1, b2, i4, r1, ka, i5, i6, b3, i7, i8, i9, e, i10, i11, a,
          i12, i13, i14, i15, i16, i17, s2, r2, c, t, tc_v, o, i18, i19, a1,
          i20, i21, i22, i23, i24, o1, rl, kr, cl, es, sc, rc, c1, b4, rexA,
          s3, b5, b6, i25, b7, r3, i26, r4, rs, r5, r6, r7, r8, _b) =>
        ({
          incarnation := {
            state := s1, ack_owed := b2, idle := i4, resend := r1, keep_alive_owed := ka,
            ts_recent := i5, cold_mask := i6, has_rx_ack_window := b3,
            last_rx_ack_window := i7, last_ack_sent := i8, last_send := i9, ends := e,
            tx_base_sum := i10, tx_max_len := i11, agreed := a,
            timers := { retransmit := i12, persist := i13, time_wait := i14, ack := i15, idle := i16, wake := i17 },
            send := s2, recv := r2, congestion := c, rtt := t, rtt_config := tc_v, opened := o,
            isn := i18, probes_unanswered := i19, probe_answered := a1, last_heard := i20,
            keep_alive_from := i21, outstanding_since := i22, keep_alive_at := i23,
            user_timeout_at := i24, soft_error := o1, retrans := rl, karn := kr, challenge := cl,
            ecn := es, send_cold := sc, recv_cold := rc, cc := c1, tw_at_far := b4 },
          recovery_exit := rexA,
          settings := s3, owes := b5, changed := b6, now := i25, bound := b7, reset := r3,
          generation := i26, reports := r4, reopen := rs, sacked := r5, send_buffer := r6,
          recv_buffer := r7, early := r8 } : conn.Conn Bf Rn)) h5b_tup).trans (conn_mk_eta self5b)
    have h5b_cm_eq : self5a.incarnation.cold_mask = self5b.incarnation.cold_mask :=
      congrArg (fun p => p.2.2.2.2.2.2.1) h5b_tup
    rw [h5b_conn, h5b_cm_eq]
    exact htail self5b b16 h5b_ft h5b_iss h5b_una h5b_id h5b_ag h5b_cm
  · simp only [hrearm, Bool.false_eq_true, ↓reduceIte]
    -- no first rearm: the fast-retransmit rearm (N14) may move only the retransmit deadline
    have hm4_ex : ∃ i50 b16, (if (((((end1 != b.plan.seq) && (b.plan.seq = self5.incarnation.send.una)) &&
          (b.plan.seq < row.incarnation.send.max)) && (self5.incarnation.send.window > 0#u64)) &&
          (¬ self5.incarnation.ecn.timer_hold)) && b2
        then
          if core.num.U64.saturating_add now rto > self5a.incarnation.timers.retransmit
          then ok (core.num.U64.saturating_add now rto, true)
          else ok (self5a.incarnation.timers.retransmit, tc2a)
        else ok (self5a.incarnation.timers.retransmit, tc2a)) = ok (i50, b16) := by
      split
      · split <;> exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    obtain ⟨i50, b16, hm4_eq⟩ := hm4_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hm4_eq, bind_ok, uncurry_apply_pair]
    exact htail { self5a with incarnation := { self5a.incarnation with
        timers := { self5a.incarnation.timers with retransmit := i50 } } } b16
      h5a_ft h5a_iss h5a_una h5a_id h5a_ag
      (fun h0 => coldMaskSound_of (by rw [← h5a_zero h0] at hcold5; exact hcold5) rfl rfl id)


private theorem sent_step1_total {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (row : conn.Conn Bf Rn) (b : output.Built)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (huna_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hp_add_le : b.plan.seq.val + b.plan.text.val + 2 ≤ U64.max)
    (br_b : Bool)
    (hbr_b_eq : br_b = (match row.incarnation.resend with | .No => true | _ => false)) :
    ∃ self1,
    (if br_b then ok (row, b.plan)
    else do
      let c ← if b.plan.text > 0#u64 then
          output.Conn.resent mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row
            b.plan.seq b.plan.text row.incarnation.send.max
        else do
          let b1 ← output.Conn.resend_waits mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row b.plan
          if b1 then ok row
          else (output.Conn.resent mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row
            b.plan.seq b.plan.text row.incarnation.send.max)
      ok (c, b.plan)) = ok (self1, b.plan) ∧
    self1.incarnation.state = row.incarnation.state ∧
    self1.incarnation.send = row.incarnation.send ∧
    self1.incarnation.agreed = row.incarnation.agreed ∧
    self1.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self1.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self1.incarnation.rtt = row.incarnation.rtt ∧
    self1.incarnation.recv = row.incarnation.recv ∧
    self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self1.settings = row.settings ∧
    self1.incarnation.idle = row.incarnation.idle ∧
    self1.incarnation.last_send = row.incarnation.last_send ∧
    self1.incarnation.timers = row.incarnation.timers ∧
    self1.incarnation.retrans = row.incarnation.retrans ∧
    self1.incarnation.ecn = row.incarnation.ecn ∧
    self1.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self1.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self1.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self1.send_buffer = row.send_buffer ∧
    self1.recv_buffer = row.recv_buffer ∧
    self1.early = row.early ∧
    self1.sacked = row.sacked ∧
    self1.reopen = row.reopen ∧
    self1.now = row.now := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have hlim_lt : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  have hu64max : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  cases hres : row.incarnation.resend
  · have hbr_t : br_b = true := by rw [hbr_b_eq, hres]
    simp only [hbr_t, ↓reduceIte]
    refine ⟨row, rfl, ?_⟩; repeat (first | exact rfl | constructor)
  all_goals
    have hbr_f : br_b = false := by rw [hbr_b_eq, hres]
    simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
    by_cases htxt : b.plan.text > 0#u64
    · obtain ⟨c1, hc1, h1, h2, h3, _, _, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, _, _, _, _,
        h21, h22, _, _, _, h26, h27, _, _, _, _, h32, h33, h34, h35, h36, _, h38, _, h40⟩ :=
        resent_total bR bM eR eM row b.plan.seq b.plan.text row.incarnation.send.max (fun _ => by omega)
      dsimp only [bR, bM, eR, eM] at hc1
      simp only [htxt, ↓reduceIte, hc1, bind_ok]
      exact ⟨c1, rfl, h1, h2, h3, h6, h7, h8, h9, h10, h11, h12, h13, h14, h21, h22, h26, h27,
        h32, h33, h34, h35, h36, h38, h40⟩
    · obtain ⟨b1, hb1⟩ := resend_waits_total hsack hmss hmax_lt huna_max hspan b.plan
      simp only [htxt, Bool.false_eq_true, ↓reduceIte, hb1, bind_ok]
      cases b1
      · obtain ⟨c1, hc1, h1, h2, h3, _, _, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, _, _, _, _,
          h21, h22, _, _, _, h26, h27, _, _, _, _, h32, h33, h34, h35, h36, _, h38, _, h40⟩ :=
          resent_total bR bM eR eM row b.plan.seq b.plan.text row.incarnation.send.max (fun _ => by omega)
        dsimp only [bR, bM, eR, eM] at hc1
        simp only [Bool.false_eq_true, ↓reduceIte, hc1, bind_ok]
        exact ⟨c1, rfl, h1, h2, h3, h6, h7, h8, h9, h10, h11, h12, h13, h14, h21, h22, h26, h27,
          h32, h33, h34, h35, h36, h38, h40⟩
      · simp only [↓reduceIte, bind_ok]
        refine ⟨row, rfl, ?_⟩; repeat (first | exact rfl | constructor)

private theorem sent_step6_cold_total {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (b : output.Built)
    (now end1 i49 : U64) (self5 : conn.Conn Bf Rn)
    (hcm5 : ColdMaskSound self5)
    (hs5_ft : HasFourTuple self5.incarnation.state)
    (hs5_iss : self5.incarnation.send.iss = row.incarnation.send.iss)
    (hs5_una : self5.incarnation.send.una = row.incarnation.send.una)
    (hs5_id : self5.incarnation.idle = row.incarnation.idle)
    (hs5_ag : self5.incarnation.agreed = row.incarnation.agreed)
    (hs5_mss : self5.incarnation.congestion.mss = row.incarnation.congestion.mss) :
    ∃ self6, (if ((self5.incarnation.cold_mask &&&
      ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8) = true then
      output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { self5 with incarnation := { self5.incarnation with
          send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
        b.plan row.incarnation.send.max end1 now
    else ok { self5 with incarnation := { self5.incarnation with
      send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }) = ok self6 ∧
    HasFourTuple self6.incarnation.state ∧
    self6.incarnation.send.iss = row.incarnation.send.iss ∧
    self6.incarnation.send.una = row.incarnation.send.una ∧
    self6.incarnation.idle = row.incarnation.idle ∧
    self6.incarnation.agreed = row.incarnation.agreed ∧
    self6.incarnation.congestion.mss = row.incarnation.congestion.mss := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set pre6 : conn.Conn Bf Rn := { self5 with incarnation := { self5.incarnation with
    send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
  have hcm_pre6 : ColdMaskSound pre6 := coldMaskSound_of hcm5 rfl
    (by unfold coldTx; rfl) (fun h => by unfold coldRx at h ⊢; exact h)
  by_cases hmask_nz : ((self5.incarnation.cold_mask &&&
      ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8) = true
  · obtain ⟨self6, hsc6, _, hsc_st, _, _, _, hsc_snd, _, hsc_cg, _, hsc_ag, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM pre6 b.plan row.incarnation.send.max end1 now hcm_pre6
    dsimp only [bR, bM, eR, eM] at hsc6
    simp only [hmask_nz, ↓reduceIte, hsc6]
    refine ⟨self6, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsc_st]; exact hs5_ft
    · rw [hsc_snd]; exact hs5_iss
    · rw [hsc_snd]; exact hs5_una
    · exact (sent_cold_preserves_idle bR bM eR eM hsc6).trans hs5_id
    · rw [hsc_ag]; exact hs5_ag
    · rw [hsc_cg]; exact hs5_mss
  · simp only [hmask_nz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨pre6, rfl, hs5_ft, hs5_iss, hs5_una, hs5_id, hs5_ag, hs5_mss⟩

private theorem sent_step2_total {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (row : conn.Conn Bf Rn) (b : output.Built) (now : U64) (self1 : conn.Conn Bf Rn)
    (idle : Bool)
    (hcold : ColdMaskSound row)
    (h1_rest :
      self1.incarnation.state = row.incarnation.state ∧
      self1.incarnation.send = row.incarnation.send ∧
      self1.incarnation.agreed = row.incarnation.agreed ∧
      self1.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      self1.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      self1.incarnation.rtt = row.incarnation.rtt ∧
      self1.incarnation.recv = row.incarnation.recv ∧
      self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self1.settings = row.settings ∧
      self1.incarnation.idle = row.incarnation.idle ∧
      self1.incarnation.last_send = row.incarnation.last_send ∧
      self1.incarnation.timers = row.incarnation.timers ∧
      self1.incarnation.retrans = row.incarnation.retrans ∧
      self1.incarnation.ecn = row.incarnation.ecn ∧
      self1.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      self1.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      self1.incarnation.recv_cold = row.incarnation.recv_cold ∧
      self1.send_buffer = row.send_buffer ∧
      self1.recv_buffer = row.recv_buffer ∧
      self1.early = row.early ∧
      self1.sacked = row.sacked ∧
      self1.reopen = row.reopen ∧
      self1.now = row.now) :
  ∃ self2, (if idle then alive.Conn.idle_sent bR bM eR eM self1 b.plan now else ok self1) = ok self2 ∧
    self2.incarnation.state = row.incarnation.state ∧
    self2.incarnation.send = row.incarnation.send ∧
    self2.incarnation.agreed = row.incarnation.agreed ∧
    self2.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self2.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self2.incarnation.rtt = row.incarnation.rtt ∧
    self2.incarnation.recv = row.incarnation.recv ∧
    self2.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self2.settings = row.settings ∧
    self2.incarnation.idle = row.incarnation.idle ∧
    self2.incarnation.last_send = row.incarnation.last_send ∧
    self2.incarnation.timers = row.incarnation.timers ∧
    self2.incarnation.retrans = row.incarnation.retrans ∧
    self2.incarnation.ecn = row.incarnation.ecn ∧
    self2.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self2.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self2.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self2.send_buffer = row.send_buffer ∧
    self2.recv_buffer = row.recv_buffer ∧
    self2.early = row.early ∧
    self2.sacked = row.sacked ∧
    self2.reopen = row.reopen ∧
    self2.now = row.now ∧
    ColdMaskSound self2 := by
  rcases h1_rest with ⟨hs1_st, hs1_snd, hs1_ag, hs1_mss, hs1_rec, hs1_rtt, hs1_rcv,
    hs1_cm, hs1_set, hs1_id, hs1_ls, hs1_tm, hs1_rt, hs1_ecn, hs1_ua, hs1_pl, hs1_rc,
    hs1_sb, hs1_rb, hs1_ea, hs1_sk, hs1_reo, hs1_now⟩
  have hcm1 : ColdMaskSound self1 := coldMaskSound_of hcold hs1_cm
    (by unfold coldTx conn.Conn.tos conn.Conn.hop_limit; simp [hs1_set, hs1_ag, hs1_ecn, hs1_ua, hs1_pl, hs1_rec, hs1_st, hs1_snd, hs1_ea])
    (fun h => by unfold coldRx at h ⊢; simpa [hs1_ua, hs1_pl, hs1_rec, hs1_sk, hs1_reo, hs1_rt, hs1_ecn, hs1_ag, hs1_set, hs1_rc] using h)
  cases hi : idle
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨self1, rfl, hs1_st, hs1_snd, hs1_ag, hs1_mss, hs1_rec, hs1_rtt, hs1_rcv, hs1_cm,
      hs1_set, hs1_id, hs1_ls, hs1_tm, hs1_rt, hs1_ecn, hs1_ua, hs1_pl, hs1_rc, hs1_sb,
      hs1_rb, hs1_ea, hs1_sk, hs1_reo, hs1_now, hcm1⟩
  · simp only [↓reduceIte, TcpLayerTopTimersEmitSent.idle_sent_spec bR bM eR eM self1 b.plan now]
    refine ⟨_, rfl, hs1_st, hs1_snd, hs1_ag, hs1_mss, hs1_rec, hs1_rtt, hs1_rcv, hs1_cm,
      hs1_set, hs1_id, hs1_ls, hs1_tm, hs1_rt, hs1_ecn, hs1_ua, hs1_pl, hs1_rc, hs1_sb,
      hs1_rb, hs1_ea, hs1_sk, hs1_reo, hs1_now, coldMaskSound_of hcm1 rfl ?_ ?_⟩
    · unfold coldTx conn.Conn.tos conn.Conn.hop_limit conn.Conn.ecn conn.Conn.agreed
        conn.Conn.send_cold conn.Conn.congestion conn.Conn.state conn.Conn.send conn.Conn.early
      simp [hs1_set, hs1_ag, hs1_ecn, hs1_ua, hs1_pl, hs1_rec, hs1_st, hs1_snd, hs1_ea]
    · intro h
      unfold coldRx conn.Conn.send_cold conn.Conn.congestion conn.Conn.sacked conn.Conn.reopen
        conn.Conn.retrans conn.Conn.ecn conn.Conn.agreed conn.Conn.recv_cold at h ⊢
      simpa [hs1_ua, hs1_pl, hs1_rec, hs1_sk, hs1_reo, hs1_rt, hs1_ecn, hs1_ag, hs1_set, hs1_rc] using h

private theorem sent_step3_total {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (row : conn.Conn Bf Rn) (b : output.Built) (syn_fin : U8) (self2 : conn.Conn Bf Rn)
    (hft : HasFourTuple row.state)
    (hp_add_le : b.plan.seq.val + b.plan.text.val + 2 ≤ U64.max)
    (h2_rest :
      self2.incarnation.state = row.incarnation.state ∧
      self2.incarnation.send = row.incarnation.send ∧
      self2.incarnation.agreed = row.incarnation.agreed ∧
      self2.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      self2.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      self2.incarnation.rtt = row.incarnation.rtt ∧
      self2.incarnation.recv = row.incarnation.recv ∧
      self2.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self2.settings = row.settings ∧
      self2.incarnation.idle = row.incarnation.idle ∧
      self2.incarnation.last_send = row.incarnation.last_send ∧
      self2.incarnation.timers = row.incarnation.timers ∧
      self2.incarnation.retrans = row.incarnation.retrans ∧
      self2.incarnation.ecn = row.incarnation.ecn ∧
      self2.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      self2.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      self2.incarnation.recv_cold = row.incarnation.recv_cold ∧
      self2.send_buffer = row.send_buffer ∧
      self2.recv_buffer = row.recv_buffer ∧
      self2.early = row.early ∧
      self2.sacked = row.sacked ∧
      self2.reopen = row.reopen ∧
      self2.now = row.now ∧
      ColdMaskSound self2) :
  ∃ (self3 : conn.Conn Bf Rn) (end1 : U64), (if syn_fin = 0#u8 then do
      let end1 ← b.plan.seq + b.plan.text
      ok (self2, end1)
    else do
      let i1 ← lift (syn_fin &&& arrive.FIN)
      let fin ← lift (core.convert.num.FromU64Bool.from (i1 != 0#u8))
      let i2 ← lift (syn_fin &&& arrive.SYN)
      let syn ← lift (core.convert.num.FromU64Bool.from (i2 != 0#u8))
      let self4 ← if fin != 0#u64 then do
          let i3 ← b.plan.seq + b.plan.text
          output.Conn.after_fin_sent bR bM eR eM { self2 with
            incarnation := { self2.incarnation with
              send := { self2.incarnation.send with fin := conn.Fin.Sent i3 } } }
        else ok self2
      let i3 ← b.plan.seq + b.plan.text
      let i4 ← i3 + syn
      let end1 ← i4 + fin
      ok (self4, end1)) = ok (self3, end1) ∧
    end1.val ≤ b.plan.seq.val + b.plan.text.val + 2 ∧
    HasFourTuple self3.incarnation.state ∧
    self3.incarnation.send.iss = row.incarnation.send.iss ∧
    self3.incarnation.send.una = row.incarnation.send.una ∧
    self3.incarnation.send.next = row.incarnation.send.next ∧
    self3.incarnation.send.max = row.incarnation.send.max ∧
    self3.incarnation.send.window = row.incarnation.send.window ∧
    self3.incarnation.agreed = row.incarnation.agreed ∧
    self3.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self3.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self3.incarnation.rtt = row.incarnation.rtt ∧
    self3.incarnation.recv = row.incarnation.recv ∧
    self3.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self3.settings = row.settings ∧
    self3.incarnation.idle = row.incarnation.idle ∧
    self3.incarnation.last_send = row.incarnation.last_send ∧
    self3.incarnation.timers = row.incarnation.timers ∧
    self3.incarnation.retrans = row.incarnation.retrans ∧
    self3.incarnation.ecn = row.incarnation.ecn ∧
    self3.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self3.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self3.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self3.send_buffer = row.send_buffer ∧
    self3.recv_buffer = row.recv_buffer ∧
    self3.early = row.early ∧
    self3.sacked = row.sacked ∧
    self3.now = row.now ∧
    ColdMaskSound self3 := by
  rcases h2_rest with ⟨hs2_st, hs2_snd, hs2_ag, hs2_mss, hs2_rec, hs2_rtt, hs2_rcv, hs2_cm,
    hs2_set, hs2_id, hs2_ls, hs2_tm, hs2_rt, hs2_ecn, hs2_ua, hs2_pl, hs2_rc, hs2_sb, hs2_rb,
    hs2_ea, hs2_sk, _hs2_reo, hs2_now, hcm2⟩
  obtain ⟨baseEnd, hbase, hbase_v⟩ := u64_add_exists (by omega : b.plan.seq.val + b.plan.text.val ≤ U64.max)
  by_cases hsf0 : syn_fin = 0#u8
  · simp only [hsf0, ↓reduceIte, hbase, bind_ok]
    refine ⟨self2, baseEnd, rfl, by omega, by rwa [hs2_st], ?_, ?_, ?_, ?_, ?_, hs2_ag, hs2_mss,
      hs2_rec, hs2_rtt, hs2_rcv, hs2_cm, hs2_set, hs2_id, hs2_ls, hs2_tm, hs2_rt, hs2_ecn, hs2_ua,
      hs2_pl, hs2_rc, hs2_sb, hs2_rb, hs2_ea, hs2_sk, hs2_now, hcm2⟩ <;> simp [hs2_snd]
  · set fin : U64 := core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.FIN) != 0#u8)
    set syn : U64 := core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.SYN) != 0#u8)
    have hfin_le : fin.val ≤ 1 := by simp [fin, fromU64Bool_val]; split <;> omega
    have hsyn_le : syn.val ≤ 1 := by simp [syn, fromU64Bool_val]; split <;> omega
    obtain ⟨i4, hi4, hi4_v⟩ := u64_add_exists (by omega : baseEnd.val + syn.val ≤ U64.max)
    obtain ⟨end1, hend1, hend1_v⟩ := u64_add_exists (by omega : i4.val + fin.val ≤ U64.max)
    have hs4_ex : ∃ self4, (if fin != 0#u64 then do
          let i3 ← b.plan.seq + b.plan.text
          output.Conn.after_fin_sent bR bM eR eM { self2 with
            incarnation := { self2.incarnation with
              send := { self2.incarnation.send with fin := conn.Fin.Sent i3 } } }
        else ok self2) = ok self4 ∧
        HasFourTuple self4.incarnation.state ∧
        self4.incarnation.send.iss = row.incarnation.send.iss ∧
        self4.incarnation.send.una = row.incarnation.send.una ∧
        self4.incarnation.send.next = row.incarnation.send.next ∧
        self4.incarnation.send.max = row.incarnation.send.max ∧
        self4.incarnation.send.window = row.incarnation.send.window ∧
        self4.incarnation.agreed = row.incarnation.agreed ∧
        self4.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
        self4.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
        self4.incarnation.rtt = row.incarnation.rtt ∧
        self4.incarnation.recv = row.incarnation.recv ∧
        self4.incarnation.cold_mask = row.incarnation.cold_mask ∧
        self4.settings = row.settings ∧
        self4.incarnation.idle = row.incarnation.idle ∧
        self4.incarnation.last_send = row.incarnation.last_send ∧
        self4.incarnation.timers = row.incarnation.timers ∧
        self4.incarnation.retrans = row.incarnation.retrans ∧
        self4.incarnation.ecn = row.incarnation.ecn ∧
        self4.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
        self4.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
        self4.incarnation.recv_cold = row.incarnation.recv_cold ∧
        self4.send_buffer = row.send_buffer ∧
        self4.recv_buffer = row.recv_buffer ∧
        self4.early = row.early ∧
        self4.sacked = row.sacked ∧
        self4.now = row.now ∧
        ColdMaskSound self4 := by
      by_cases hfin0 : (fin != 0#u64) = true
      · simp only [hfin0, ↓reduceIte, hbase, bind_ok,
          TcpLayerTopTimersEmitSent.after_fin_sent_spec]
        have hft_after : HasFourTuple (match self2.incarnation.state with
            | .SynReceived | .Established => conn.State.FinWait1
            | .CloseWait => conn.State.LastAck
            | s => s) := by
          have hst2 : HasFourTuple self2.incarnation.state := by rwa [hs2_st]
          cases hst : self2.incarnation.state <;> simp [HasFourTuple, hst] at hst2 ⊢
        refine ⟨_, rfl, hft_after, ?_, ?_, ?_, ?_, ?_, hs2_ag, hs2_mss, hs2_rec, hs2_rtt,
          hs2_rcv, hs2_cm, hs2_set, hs2_id, hs2_ls, hs2_tm, hs2_rt, hs2_ecn, hs2_ua, hs2_pl,
          hs2_rc, hs2_sb, hs2_rb, hs2_ea, hs2_sk, hs2_now, coldMaskSound_of hcm2 rfl ?_ ?_⟩
        · simp [hs2_snd]
        · simp [hs2_snd]
        · simp [hs2_snd]
        · simp [hs2_snd]
        · simp [hs2_snd]
        · unfold coldTx
          cases hst : self2.incarnation.state <;> simp [hst, hs2_st]
        · intro h
          unfold coldRx at h ⊢
          have hreo : (match self2.incarnation.state with
              | .SynReceived => if self2.reopen.from_tw then
                  { self2.reopen with saved := none, from_tw := false } else self2.reopen
              | _ => self2.reopen).from_tw = true → self2.reopen.from_tw = true := by
            cases self2.incarnation.state <;> dsimp only
            · exact id
            · exact id
            · exact id
            · by_cases htw : self2.reopen.from_tw <;> simp [htw]
            all_goals exact id
          simpa [Bool.or_eq_true] using by
            rcases by simpa [Bool.or_eq_true] using h with
              ((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hreo h4))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h5))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr h6)))
            · exact Or.inl (Or.inl (Or.inr h7))
            · exact Or.inl (Or.inr h8)
            · exact Or.inr h9
      · simp only [hfin0, Bool.false_eq_true, ↓reduceIte]
        refine ⟨self2, rfl, by rwa [hs2_st], ?_, ?_, ?_, ?_, ?_, hs2_ag, hs2_mss, hs2_rec,
          hs2_rtt, hs2_rcv, hs2_cm, hs2_set, hs2_id, hs2_ls, hs2_tm, hs2_rt, hs2_ecn, hs2_ua,
          hs2_pl, hs2_rc, hs2_sb, hs2_rb, hs2_ea, hs2_sk, hs2_now, hcm2⟩ <;> simp [hs2_snd]
    obtain ⟨self4, hs4_eq, hs4_rest⟩ := hs4_ex
    dsimp only [fin] at hs4_eq hend1
    dsimp only [syn] at hi4
    simp only [hsf0, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    rw [hs4_eq, bind_ok, hbase, bind_ok, hi4, bind_ok, hend1, bind_ok]
    exact ⟨self4, end1, rfl, by omega, hs4_rest⟩

private theorem sent_step4_total {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (row : conn.Conn Bf Rn) (b : output.Built) (now end1 : U64) (self3 : conn.Conn Bf Rn)
    (h3_rest :
      HasFourTuple self3.incarnation.state ∧
      self3.incarnation.send.iss = row.incarnation.send.iss ∧
      self3.incarnation.send.una = row.incarnation.send.una ∧
      self3.incarnation.send.next = row.incarnation.send.next ∧
      self3.incarnation.send.max = row.incarnation.send.max ∧
      self3.incarnation.send.window = row.incarnation.send.window ∧
      self3.incarnation.agreed = row.incarnation.agreed ∧
      self3.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      self3.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      self3.incarnation.rtt = row.incarnation.rtt ∧
      self3.incarnation.recv = row.incarnation.recv ∧
      self3.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self3.settings = row.settings ∧
      self3.incarnation.idle = row.incarnation.idle ∧
      self3.incarnation.last_send = row.incarnation.last_send ∧
      self3.incarnation.timers = row.incarnation.timers ∧
      self3.incarnation.retrans = row.incarnation.retrans ∧
      self3.incarnation.ecn = row.incarnation.ecn ∧
      self3.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      self3.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      self3.incarnation.recv_cold = row.incarnation.recv_cold ∧
      self3.send_buffer = row.send_buffer ∧
      self3.recv_buffer = row.recv_buffer ∧
      self3.early = row.early ∧
      self3.sacked = row.sacked ∧
      self3.now = row.now ∧
      ColdMaskSound self3) :
  ∃ self4, (do
    let (s, b1) ← match self3.incarnation.agreed.stamps with
      | conn.Stamps.Off => ok (conn.Stamps.Off, true)
      | conn.Stamps.On => ok (conn.Stamps.On, false)
    if (end1 != b.plan.seq) && b1 then
      output.Conn.sent_karn bR bM eR eM { self3 with
        incarnation := { self3.incarnation with
          agreed := { self3.incarnation.agreed with stamps := s } } }
        b.plan.seq end1 row.incarnation.send.max now
    else ok { self3 with
        incarnation := { self3.incarnation with
          agreed := { self3.incarnation.agreed with stamps := s } } }) = ok self4 ∧
    HasFourTuple self4.incarnation.state ∧
    self4.incarnation.send.iss = row.incarnation.send.iss ∧
    self4.incarnation.send.una = row.incarnation.send.una ∧
    self4.incarnation.send.next = row.incarnation.send.next ∧
    self4.incarnation.send.max = row.incarnation.send.max ∧
    self4.incarnation.send.window = row.incarnation.send.window ∧
    self4.incarnation.agreed = row.incarnation.agreed ∧
    self4.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self4.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self4.incarnation.rtt = row.incarnation.rtt ∧
    self4.incarnation.recv = row.incarnation.recv ∧
    self4.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self4.settings = row.settings ∧
    self4.incarnation.idle = row.incarnation.idle ∧
    self4.incarnation.last_send = row.incarnation.last_send ∧
    self4.incarnation.timers = row.incarnation.timers ∧
    self4.incarnation.retrans = row.incarnation.retrans ∧
    self4.incarnation.ecn = row.incarnation.ecn ∧
    self4.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self4.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self4.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self4.send_buffer = row.send_buffer ∧
    self4.recv_buffer = row.recv_buffer ∧
    self4.early = row.early ∧
    self4.sacked = row.sacked ∧
    self4.now = row.now ∧
    ColdMaskSound self4 := by
  rcases h3_rest with ⟨hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
    hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
    hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now, hcm3⟩
  have hag_id : ∀ s, s = self3.incarnation.agreed.stamps →
      ({ self3 with incarnation := { self3.incarnation with
        agreed := { self3.incarnation.agreed with stamps := s } } } : conn.Conn Bf Rn) = self3 := by
    intro s hs; cases self3; simp [hs]
  cases hst_s : self3.incarnation.agreed.stamps
  · simp only [hst_s, bind_ok, uncurry_apply_pair, hag_id _ hst_s.symm]
    by_cases hk : (end1 != b.plan.seq) = true
    · simp only [hk, Bool.and_true, ↓reduceIte,
        TcpLayerTopTimersEmitSent.sent_karn_spec bR bM eR eM self3 b.plan.seq end1 row.incarnation.send.max now]
      split
      · exact ⟨_, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
          hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
          hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now,
          coldMaskSound_of hcm3 rfl (by unfold coldTx; rfl) (fun h => h)⟩
      · split
        · exact ⟨_, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
            hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
            hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now,
            coldMaskSound_of hcm3 rfl (by unfold coldTx; rfl) (fun h => h)⟩
        · exact ⟨_, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
            hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
            hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now, hcm3⟩
    · simp only [hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨self3, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
        hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
        hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now, hcm3⟩
  · simp only [hst_s, bind_ok, uncurry_apply_pair, hag_id _ hst_s.symm, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨self3, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
      hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
      hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now, hcm3⟩

private theorem sent_step5_offer_window_total {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem)
    (row : conn.Conn Bf Rn) (b : output.Built) (syn_fin : U8)
    (hsyn_fin : syn_fin = b.plan.flags &&& (arrive.SYN ||| arrive.FIN))
    (i1_s5 i2_s5 i4 : U64) (self4 : conn.Conn Bf Rn)
    (hack : ((b.plan.flags &&& arrive.ACK) != 0#u8) = true)
    (hsyn_f : ((syn_fin &&& arrive.SYN) != 0#u8) = true)
    (hsend_mss : ((b.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (b.plan.flags &&& arrive.SYN) ≠ 0#u8) →
      row.agreed.send_mss.val ≤ 65535)
    (hrecv_le : row.recv_buffer.len.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length)
    (hrsh : row.agreed.receive_shift.val ≤ 14)
    (hedge_next : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hnxt_lt : row.recv.next.val < seq.LIMIT.val - 1)
    (hs4_ag : self4.incarnation.agreed = row.incarnation.agreed)
    (hs4_rcv : self4.incarnation.recv = row.incarnation.recv)
    (hs4_rb : self4.recv_buffer = row.recv_buffer)
    (hcm_b5 : ColdMaskSound { self4 with
      incarnation := { self4.incarnation with
        ack_owed := false,
        last_ack_sent := self4.incarnation.recv.next,
        timers := { self4.incarnation.timers with ack := i4 },
        send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
        recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }) :
    ∃ edge' : U64, arrive.Conn.offer_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } } =
      ok { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8, edge := edge' } } } ∧
      ColdMaskSound { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8, edge := edge' } } } := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set base5 : conn.Conn Bf Rn := { self4 with
    incarnation := { self4.incarnation with
      ack_owed := false,
      last_ack_sent := self4.incarnation.recv.next,
      timers := { self4.incarnation.timers with ack := i4 },
      send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
      recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
  have hsmss : row.agreed.send_mss.val ≤ 65535 := by
    apply hsend_mss
    constructor
    · simpa [bne_iff_ne] using hack
    · exact syn_of_syn_fin_syn b.plan.flags (by simpa [hsyn_fin, bne_iff_ne] using hsyn_f)
  have hpow_lim : 65535 * 2 ^ 14 = 1073725440 := by decide
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hu64max : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  obtain ⟨edge', hoff, -, -, -⟩ := TcpLayerTopHandshakeConnOps.offer_window_spec bR bM eR eM
    (bufLaw laws) base5 (by simpa [base5, hs4_rb] using hrecv_le) (by simpa [base5, hs4_ag] using hrsh)
    (by have hsmss' : row.incarnation.agreed.send_mss.val ≤ 65535 := hsmss
        have hedge' : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824 := hedge_next
        simp [base5, conn.Conn.agreed, conn.Conn.recv, hs4_rcv, hs4_ag]; omega)
    (by have hnxt' : row.incarnation.recv.next.val < seq.LIMIT.val - 1 := hnxt_lt
        simp [base5, conn.Conn.recv, hs4_rcv]; omega)
  dsimp only [bR, bM, eR, eM] at hoff
  exact ⟨edge', hoff, coldMaskSound_of hcm_b5 rfl (by unfold coldTx; rfl) (fun h => by unfold coldRx at h ⊢; exact h)⟩

private theorem sent_step5_offered_total {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (row : conn.Conn Bf Rn) (b : output.Built)
    (i1_s5 i2_s5 i4 : U64) (self4 : conn.Conn Bf Rn)
    (hrsh : row.agreed.receive_shift.val ≤ 14)
    (hnxt_lt : row.recv.next.val < seq.LIMIT.val - 1)
    (hs4_ag : self4.incarnation.agreed = row.incarnation.agreed)
    (hs4_rcv : self4.incarnation.recv = row.incarnation.recv)
    (hcm_b5 : ColdMaskSound { self4 with
      incarnation := { self4.incarnation with
        ack_owed := false,
        last_ack_sent := self4.incarnation.recv.next,
        timers := { self4.incarnation.timers with ack := i4 },
        send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
        recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }) :
    ∃ edge' : U64, arrive.Conn.offered mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } } b.window =
      ok { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8, edge := edge' } } } ∧
      ColdMaskSound { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8, edge := edge' } } } := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set base5 : conn.Conn Bf Rn := { self4 with
    incarnation := { self4.incarnation with
      ack_owed := false,
      last_ack_sent := self4.incarnation.recv.next,
      timers := { self4.incarnation.timers with ack := i4 },
      send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
      recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
  obtain ⟨edge', hoff, -⟩ := TcpLayerTopTimersEmitSent.offered_spec bR bM eR eM
    base5 b.window (by simpa [base5, hs4_ag] using hrsh) (by simpa [base5, hs4_rcv] using hnxt_lt)
  dsimp only [bR, bM, eR, eM] at hoff
  exact ⟨edge', hoff, coldMaskSound_of hcm_b5 rfl (by unfold coldTx; rfl) (fun h => by unfold coldRx at h ⊢; exact h)⟩

private theorem sent_step5_total {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem)
    (row : conn.Conn Bf Rn) (b : output.Built) (syn_fin : U8)
    (hsyn_fin : syn_fin = b.plan.flags &&& (arrive.SYN ||| arrive.FIN))
    (idle : Bool) (i1_s5 i2_s5 : U64) (self4 : conn.Conn Bf Rn)
    (hsend_mss : ((b.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (b.plan.flags &&& arrive.SYN) ≠ 0#u8) →
      row.agreed.send_mss.val ≤ 65535)
    (hrecv_le : row.recv_buffer.len.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length)
    (hrsh : row.agreed.receive_shift.val ≤ 14)
    (hedge_next : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hnxt_lt : row.recv.next.val < seq.LIMIT.val - 1)
    (h4_rest :
      HasFourTuple self4.incarnation.state ∧
      self4.incarnation.send.iss = row.incarnation.send.iss ∧
      self4.incarnation.send.una = row.incarnation.send.una ∧
      self4.incarnation.send.next = row.incarnation.send.next ∧
      self4.incarnation.send.max = row.incarnation.send.max ∧
      self4.incarnation.send.window = row.incarnation.send.window ∧
      self4.incarnation.agreed = row.incarnation.agreed ∧
      self4.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      self4.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      self4.incarnation.rtt = row.incarnation.rtt ∧
      self4.incarnation.recv = row.incarnation.recv ∧
      self4.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self4.settings = row.settings ∧
      self4.incarnation.idle = row.incarnation.idle ∧
      self4.incarnation.last_send = row.incarnation.last_send ∧
      self4.incarnation.timers = row.incarnation.timers ∧
      self4.incarnation.retrans = row.incarnation.retrans ∧
      self4.incarnation.ecn = row.incarnation.ecn ∧
      self4.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      self4.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      self4.incarnation.recv_cold = row.incarnation.recv_cold ∧
      self4.send_buffer = row.send_buffer ∧
      self4.recv_buffer = row.recv_buffer ∧
      self4.early = row.early ∧
      self4.sacked = row.sacked ∧
      self4.now = row.now ∧
      ColdMaskSound self4) :
  ∃ self5 tc1, (do
    let i3 ← lift (b.plan.flags &&& arrive.ACK)
    if i3 != 0#u8 then do
      let (i4, timer_changed1) ← if self4.incarnation.timers.ack != seq.FAR
        then ok (seq.FAR, true) else ok (self4.incarnation.timers.ack, idle)
      let i5 ← lift (syn_fin &&& arrive.SYN)
      let c ← if i5 != 0#u8 then
          arrive.Conn.offer_window
            mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { self4 with
            incarnation := { self4.incarnation with
              ack_owed := false,
              last_ack_sent := self4.incarnation.recv.next,
              timers := { self4.incarnation.timers with ack := i4 },
              send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
              recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
        else
          arrive.Conn.offered
            mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { self4 with
            incarnation := { self4.incarnation with
              ack_owed := false,
              last_ack_sent := self4.incarnation.recv.next,
              timers := { self4.incarnation.timers with ack := i4 },
              send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
              recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } } b.window
      ok (c, timer_changed1)
    else ok ({ self4 with
        incarnation := { self4.incarnation with
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 } } }, idle)) = ok (self5, tc1) ∧
    HasFourTuple self5.incarnation.state ∧
    self5.incarnation.send.iss = row.incarnation.send.iss ∧
    self5.incarnation.send.una = row.incarnation.send.una ∧
    self5.incarnation.send.window = row.incarnation.send.window ∧
    self5.incarnation.agreed = row.incarnation.agreed ∧
    self5.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self5.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self5.incarnation.rtt = row.incarnation.rtt ∧
    self5.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self5.settings = row.settings ∧
    self5.incarnation.idle = row.incarnation.idle ∧
    self5.incarnation.last_send = row.incarnation.last_send ∧
    self5.incarnation.retrans = row.incarnation.retrans ∧
    self5.incarnation.ecn = row.incarnation.ecn ∧
    self5.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self5.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self5.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self5.send_buffer = row.send_buffer ∧
    self5.early = row.early ∧
    self5.sacked = row.sacked ∧
    self5.now = row.now ∧
    ColdMaskSound self5 := by
  rcases h4_rest with ⟨hs4_ft, hs4_iss, hs4_una, _hs4_nxt, _hs4_max, hs4_wnd, hs4_ag, hs4_mss,
    hs4_rec, hs4_rtt, hs4_rcv, hs4_cm, hs4_set, hs4_id, hs4_ls, _hs4_tm, hs4_rt, hs4_ecn,
    hs4_ua, hs4_pl, hs4_rc, hs4_sb, hs4_rb, hs4_ea, hs4_sk, hs4_now, hcm4⟩
  simp only [lift, bind_ok]
  by_cases hack : ((b.plan.flags &&& arrive.ACK) != 0#u8) = true
  · simp only [hack, ↓reduceIte]
    have htm_ok : ∃ i4 tc1, (if self4.incarnation.timers.ack != seq.FAR
        then ok (seq.FAR, true) else ok (self4.incarnation.timers.ack, idle)) = ok (i4, tc1) := by
      split <;> exact ⟨_, _, rfl⟩
    obtain ⟨i4, tc1, htm_ok⟩ := htm_ok
    simp only [htm_ok, bind_ok, uncurry_apply_pair]
    set base5 : conn.Conn Bf Rn := { self4 with
      incarnation := { self4.incarnation with
        ack_owed := false,
        last_ack_sent := self4.incarnation.recv.next,
        timers := { self4.incarnation.timers with ack := i4 },
        send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
        recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
    have hcm_b5 : ColdMaskSound base5 := coldMaskSound_of hcm4 rfl
      (by unfold coldTx; simp [base5])
      (fun h => by unfold coldRx at h ⊢; exact h)
    by_cases hsyn_f : ((syn_fin &&& arrive.SYN) != 0#u8) = true
    · obtain ⟨edge', hoff, hcm_e⟩ := sent_step5_offer_window_total laws row b syn_fin hsyn_fin
        i1_s5 i2_s5 i4 self4 hack hsyn_f hsend_mss hrecv_le hrsh hedge_next hnxt_lt
        hs4_ag hs4_rcv hs4_rb hcm_b5
      dsimp only [base5]
      simp only [hsyn_f, ↓reduceIte, hoff, bind_ok]
      exact ⟨_, tc1, rfl, hs4_ft, hs4_iss, hs4_una, hs4_wnd, hs4_ag, hs4_mss, hs4_rec, hs4_rtt,
        hs4_cm, hs4_set, hs4_id, hs4_ls, hs4_rt, hs4_ecn, hs4_ua, hs4_pl, hs4_rc, hs4_sb,
        hs4_ea, hs4_sk, hs4_now, hcm_e⟩
    · obtain ⟨edge', hoff, hcm_e⟩ := sent_step5_offered_total (mem := mem) row b i1_s5 i2_s5 i4 self4
        hrsh hnxt_lt hs4_ag hs4_rcv hcm_b5
      dsimp only [base5]
      simp only [hsyn_f, Bool.false_eq_true, ↓reduceIte, hoff, bind_ok]
      exact ⟨_, tc1, rfl, hs4_ft, hs4_iss, hs4_una, hs4_wnd, hs4_ag, hs4_mss, hs4_rec, hs4_rtt,
        hs4_cm, hs4_set, hs4_id, hs4_ls, hs4_rt, hs4_ecn, hs4_ua, hs4_pl, hs4_rc, hs4_sb,
        hs4_ea, hs4_sk, hs4_now, hcm_e⟩
  · simp only [hack, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, idle, rfl, hs4_ft, hs4_iss, hs4_una, hs4_wnd, hs4_ag, hs4_mss, hs4_rec, hs4_rtt,
      hs4_cm, hs4_set, hs4_id, hs4_ls, hs4_rt, hs4_ecn, hs4_ua, hs4_pl, hs4_rc, hs4_sb, hs4_ea,
      hs4_sk, hs4_now, coldMaskSound_of hcm4 rfl (by unfold coldTx; simp [hs4_wnd]) (fun h => by unfold coldRx at h ⊢; exact h)⟩

/-- `output.Conn.sent` always succeeds on a `PreparedRowReady` row satisfying
`RowsInv.slot_wf` bounds. -/
theorem sent_total_of_built {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {row : conn.Conn Bf Rn} {b : output.Built} {len : Usize}
    (now : U64)
    (hready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row b len)
    (_hft : HasFourTuple row.state)
    (hcold : ColdMaskSound row)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (htxt_le : b.plan.text.val ≤ 65535)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hsend_mss : ((b.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (b.plan.flags &&& arrive.SYN) ≠ 0#u8) →
      row.agreed.send_mss.val ≤ 65535)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hrecv_le : row.recv_buffer.len.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length)
    (hrsh : row.agreed.receive_shift.val ≤ 14)
    (hedge_next : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hnxt_lt : row.recv.next.val < seq.LIMIT.val - 1) :
    ∃ after, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row b now = ok after := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hready.iss_una
  have huna_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := hready.una_max
  have hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val := hready.max_lt
  have hlim_lt : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  have hu64max : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  have hp_seq_le : b.plan.seq.val ≤ row.incarnation.send.max.val := hready.plan_facts.seq_le_max
  have hp_add_le : b.plan.seq.val + b.plan.text.val + 2 ≤ U64.max := by omega
  unfold output.Conn.sent
  dsimp only [bR, bM, eR, eM]
  -- Step 1: `resent` / `resend_waits`
  have hrow_res : ∀ r, r = row.incarnation.resend →
      ({ row with incarnation := { row.incarnation with resend := r } } : conn.Conn Bf Rn) = row := by
    intro r hr; cases row; simp [hr]
  have hbr_bind : ∀ (m : Result (conn.Resend × Bool))
      (k : conn.Resend → Bool → Result (conn.Conn Bf Rn)),
      (∃ r br, m = ok (r, br) ∧ r = row.incarnation.resend ∧
        br = (match row.incarnation.resend with | .No => true | _ => false)) →
      (∀ r br, r = row.incarnation.resend →
        br = (match row.incarnation.resend with | .No => true | _ => false) →
        ∃ after, k r br = ok after) →
      ∃ after, Std.bind m (Std.uncurry k) = ok after := by
    rintro m k ⟨r, br, hm, hr, hbr⟩ hk
    rw [hm, bind_ok, uncurry_apply_pair]
    exact hk r br hr hbr
  apply hbr_bind
  · cases row.incarnation.resend <;> exact ⟨_, _, rfl, rfl, rfl⟩
  intro r_b br_b hr_b_eq hbr_b_eq
  rw [hrow_res r_b hr_b_eq]
  have hstep1 := sent_step1_total mem laws row b hsack huna_max hmax_lt hmss hspan hp_add_le br_b hbr_b_eq
  obtain ⟨self1, hs1_eq, h1_rest⟩ := hstep1
  rw [hs1_eq, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  -- Step 2: `idle_on` + `idle_sent`
  set idle : Bool := match self1.incarnation.idle with | .Off => false | .On => true
  rw [idle_on_total _ _ _ _ self1]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok]
  have hstep2 := sent_step2_total bR bM eR eM row b now self1 idle hcold h1_rest
  obtain ⟨self2, hs2_eq, h2_rest⟩ := hstep2
  dsimp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [bR, bM, eR, eM] at hs2_eq
  rw [hs2_eq, bind_ok]
  -- Step 3: `end1` + `after_fin_sent`
  set syn_fin : U8 := b.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  have hstep3 := sent_step3_total bR bM eR eM row b syn_fin self2 _hft hp_add_le h2_rest
  obtain ⟨self3, end1, hs3_eq, _hend1_le, h3_rest⟩ := hstep3
  simp only [lift, bind_ok] at hs3_eq
  rw [hs3_eq]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [bind_ok, uncurry_apply_pair]
  -- Step 4: `sent_karn`
  have hstep4 := sent_step4_total bR bM eR eM row b now end1 self3 h3_rest
  obtain ⟨self4, hs4_eq, h4_rest⟩ := hstep4
  have hr_bind_assoc_uncurry : ∀ {α₁ α₂ β γ : Type} (x : Result (α₁ × α₂))
      (f : α₁ → α₂ → Result β) (g : β → Result γ),
      Std.bind x (Std.uncurry fun a b => Std.bind (f a b) g) =
      Std.bind (Std.bind x (Std.uncurry fun a b => f a b)) g := fun x f g =>
    (Std.bind_assoc x (Std.uncurry fun a b => f a b) g).symm ▸
      congrArg (Std.bind x) (funext fun ⟨_a, _b⟩ => rfl)
  have hstep4_bind : ∀ (m : Result (conn.Conn Bf Rn)) (k : conn.Conn Bf Rn → Result (conn.Conn Bf Rn)),
      m = ok self4 → (∃ after, k self4 = ok after) → ∃ after, Std.bind m k = ok after := by
    intro m k hm hk; rw [hm, bind_ok]; exact hk
  rw [hr_bind_assoc_uncurry]
  apply hstep4_bind
  · cases hst_s : self3.incarnation.agreed.stamps
    all_goals {
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hst_s, uncurry_apply_pair] at hs4_eq ⊢
    rw [bind_ok] at hs4_eq ⊢
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hs4_eq ⊢
    have hs4_eq' := hs4_eq
    try dsimp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [bR, bM, eR, eM] at hs4_eq'
    rw [hs4_eq']
    }
  -- Step 5: `send.{next, max}`, `ack` / `offer_window` / `offered`
  set i1_s5 : U64 := if (end1 != b.plan.seq) && (end1 > self4.incarnation.send.next)
    then end1 else self4.incarnation.send.next
  set i2_s5 : U64 := if end1 > self4.incarnation.send.max
    then end1 else self4.incarnation.send.max
  have hi1_ok : (if (end1 != b.plan.seq) && (end1 > self4.incarnation.send.next)
      then ok end1 else ok self4.incarnation.send.next) = ok i1_s5 := by
    by_cases hc : ((end1 != b.plan.seq) && (end1 > self4.incarnation.send.next)) = true <;>
      simp only [i1_s5, hc, ↓reduceIte, Bool.false_eq_true]
  have hi2_ok : (if end1 > self4.incarnation.send.max
      then ok end1 else ok self4.incarnation.send.max) = ok i2_s5 := by
    by_cases hc : end1 > self4.incarnation.send.max <;>
      simp only [i2_s5, hc, ↓reduceIte]
  rw [hi1_ok, bind_ok, hi2_ok, bind_ok]
  have hstep5 := sent_step5_total laws row b syn_fin rfl idle i1_s5 i2_s5 self4
    hsend_mss hrecv_le hrsh hedge_next hnxt_lt h4_rest
  obtain ⟨self5, tc1, hs5_eq, hs5_ft, hs5_iss, hs5_una, _, hs5_ag, hs5_mss, _, _, _, _,
    hs5_id, _, _, _, _, _, _, _, _, _, _, hcm5⟩ := hstep5
  have hs5_eq' := hs5_eq
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok] at hs5_eq'
  dsimp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [bR, bM, eR, eM, idle] at hs5_eq'
  rw [hs5_eq', bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  -- the recovery read (N14's fast-retransmit guard): the same recovery back, and whether it is Fast
  have hrb : ∃ (r : congestion.Recovery) (b2 : Bool),
      (match self5.incarnation.congestion.recovery with
        | congestion.Recovery.None => ok (congestion.Recovery.None, false)
        | congestion.Recovery.Fast => ok (congestion.Recovery.Fast, true)
        | congestion.Recovery.Timeout => ok (congestion.Recovery.Timeout, false)) = ok (r, b2) ∧
      r = self5.incarnation.congestion.recovery := by
    cases self5.incarnation.congestion.recovery <;> exact ⟨_, _, rfl, rfl⟩
  obtain ⟨r1, b2, hrb_eq, hr1⟩ := hrb
  have hrec_bind : ∀ {β : Type} (m : Result (congestion.Recovery × Bool))
      (k : congestion.Recovery → Bool → Result β),
      m = ok (r1, b2) → (∃ after, k r1 b2 = ok after) →
      ∃ after, Std.bind m (Std.uncurry k) = ok after := by
    intro β m k hm hk; rw [hm, bind_ok, uncurry_apply_pair]; exact hk
  refine hrec_bind _ _ hrb_eq ?_
  subst hr1
  have hcg_id : ({ self5.incarnation.congestion with
      recovery := self5.incarnation.congestion.recovery } : congestion.Congestion) =
      self5.incarnation.congestion := rfl
  have hself5_id : ({ self5 with incarnation := { self5.incarnation with
      congestion := self5.incarnation.congestion } } : conn.Conn Bf Rn) = self5 := rfl
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [hcg_id, hself5_id]
  -- Step 6: text RTO / `sent_cold` / retransmit timer arming
  have hidle_eq : idle = (match self1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) := rfl
  have hc_unc : ∀ {α β γ : Type} {f g : α → β → γ},
      (∀ a b, f a b = g a b) → Std.uncurry f = Std.uncurry g := by
    intro α β γ f g h; funext ⟨a, b⟩; exact h a b
  have hc_bind : ∀ {α β : Type} {x y : Result α} {k₁ k₂ : α → Result β},
      x = y → (∀ a, k₁ a = k₂ a) → Std.bind x k₁ = Std.bind y k₂ := by
    intro α β x y k₁ k₂ hx hk; subst hx; exact congrArg (Std.bind x) (funext hk)
  by_cases hcond6 : (((b.plan.text > 0#u64) || ((end1 != b.plan.seq) &&
      ((self5.incarnation.timers.retransmit = seq.FAR) ||
      (row.incarnation.send.max = self5.incarnation.send.una)))) ||
      ((((((end1 != b.plan.seq) && (b.plan.seq = self5.incarnation.send.una)) &&
      (b.plan.seq < row.incarnation.send.max)) && (self5.incarnation.send.window
      > 0#u64)) && (¬ self5.incarnation.ecn.timer_hold)) && b2)) = true
  · rw [ite_eq_left hcond6]
    obtain ⟨rto, hrto, _⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec bR bM eR eM self5
    dsimp only [bR, bM, eR, eM] at hrto
    rw [hrto, bind_ok]
    have hbind_eq : ∀ {α β : Type} {x₁ x₂ : Result α} {k₁ k₂ : α → Result β},
        x₁ = x₂ → k₁ = k₂ → Std.bind x₁ k₁ = Std.bind x₂ k₂ := by
      intro α β x₁ x₂ k₁ k₂ hx hk; subst hx; subst hk; rfl
    by_cases htxt0 : b.plan.text > 0#u64
    · rw [ite_eq_left htxt0]
      obtain ⟨i49, hi49, _⟩ := TcpLayerTopTimersTickRow.seq_max64_spec
        self5.incarnation.send_cold.largest_flight_segment b.plan.text
      rw [hi49, bind_ok]
      have hs6_ex := sent_step6_cold_total mem row b now end1 i49 self5 hcm5 hs5_ft hs5_iss hs5_una hs5_id hs5_ag hs5_mss
      obtain ⟨self6, hs6_eq, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag, _⟩ := hs6_ex
      rw [hs6_eq, bind_ok]
      by_cases hpf : (self6.incarnation.timers.persist != seq.FAR) = true
      · simp only [hpf, ↓reduceIte, bind_ok, uncurry_apply_pair]
        obtain ⟨after, hafter⟩ := sent_rearm_total mem row b now self1 syn_fin end1 hiss_una self5
          { self6 with incarnation := { self6.incarnation with
              last_send := now, timers := { self6.incarnation.timers with persist := seq.FAR } } }
          true rto b2 hcm5 hs6_ft hs6_iss hs6_una hs6_id hs6_ag fun h0 => by
            have : 0#u64 < b.plan.text := htxt0
            rw [h0] at this; exact absurd this (by decide)
        refine ⟨after, Eq.trans ?_ hafter⟩
        refine hbind_eq ?_ ?_
        · rfl
        · simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok, hidle_eq]
          repeat (apply hc_unc; intro _ _)
          apply hc_bind rfl; intro _
          apply hc_bind rfl; intro _
          apply hc_bind rfl; rintro ⟨_, _⟩
          apply hc_bind rfl; intro _
          apply hc_bind rfl; intro _
          apply hc_bind rfl; rintro ⟨self9, _⟩
          apply hc_bind rfl; rintro ⟨_, _⟩
          apply hc_bind (by cases self9.incarnation.resend <;> rfl)
          rintro ⟨_, _⟩; rfl
      · simp only [hpf, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
        obtain ⟨after, hafter⟩ := sent_rearm_total mem row b now self1 syn_fin end1 hiss_una self5
          { self6 with incarnation := { self6.incarnation with
              last_send := now,
              timers := { self6.incarnation.timers with persist := self6.incarnation.timers.persist } } }
          tc1 rto b2 hcm5 hs6_ft hs6_iss hs6_una hs6_id hs6_ag fun h0 => by
            have : 0#u64 < b.plan.text := htxt0
            rw [h0] at this; exact absurd this (by decide)
        refine ⟨after, Eq.trans ?_ hafter⟩
        refine hbind_eq ?_ ?_
        · rfl
        · simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok, hidle_eq]
          repeat (apply hc_unc; intro _ _)
          apply hc_bind rfl; intro _
          apply hc_bind rfl; intro _
          apply hc_bind rfl; rintro ⟨_, _⟩
          apply hc_bind rfl; intro _
          apply hc_bind rfl; intro _
          apply hc_bind rfl; rintro ⟨self9, _⟩
          apply hc_bind rfl; rintro ⟨_, _⟩
          apply hc_bind (by cases self9.incarnation.resend <;> rfl)
          rintro ⟨_, _⟩; rfl
    · rw [ite_eq_right htxt0, bind_ok]
      simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
      obtain ⟨after, hafter⟩ := sent_rearm_total mem row b now self1 syn_fin end1 hiss_una self5 self5 tc1 rto b2 hcm5 hs5_ft hs5_iss hs5_una hs5_id hs5_ag (fun _ => rfl)
      refine ⟨after, Eq.trans ?_ hafter⟩
      refine hbind_eq ?_ ?_
      · rfl
      · simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok, hidle_eq]
        repeat (apply hc_unc; intro _ _)
        apply hc_bind rfl; intro _
        apply hc_bind rfl; intro _
        apply hc_bind rfl; rintro ⟨_, _⟩
        apply hc_bind rfl; intro _
        apply hc_bind rfl; intro _
        apply hc_bind rfl; rintro ⟨self9, _⟩
        apply hc_bind rfl; rintro ⟨_, _⟩
        apply hc_bind (by cases self9.incarnation.resend <;> rfl)
        rintro ⟨_, _⟩; rfl
  · rw [ite_eq_right hcond6, bind_ok]
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
    rw [conn_mk_eta self5]
    obtain ⟨after, hafter⟩ := sent_tail_total mem row b now self1 syn_fin end1 hiss_una self5 tc1 hs5_ft hs5_iss hs5_una hs5_id hs5_ag (fun _ => hcm5)
    refine ⟨after, Eq.trans ?_ hafter⟩
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok, hidle_eq]
    apply hc_bind rfl; intro _
    apply hc_bind rfl; intro _
    apply hc_bind rfl; rintro ⟨_, _⟩
    apply hc_bind rfl; intro _
    apply hc_bind rfl; intro _
    apply hc_bind rfl; rintro ⟨self9, _⟩
    apply hc_bind rfl; rintro ⟨_, _⟩
    apply hc_bind (by cases self9.incarnation.resend <;> rfl)
    rintro ⟨_, _⟩; rfl

end Section4A_SentTotal

/-! ## Section 4B: `prepare_row_buf_bound`, concrete `write`/`sent`/`unsent`, and relational `TcpTopRel` preservation -/

section Section4B_UnsentRel

open TcpLayerTopFrame
open TcpLayerTopFrameHost
open TcpLayerTopFrameHostRows
open TcpLayerTopFrameHostDue

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

private theorem plan_first_buf_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hpos : 0 < pl.text.val)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    c.incarnation.send.una.val ≤ pl.seq.val ∧
      (pl.seq.val - c.incarnation.send.una.val) + pl.text.val ≤ c.send_buffer.len.val := by
  unfold output.Conn.plan_first at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨fr, hfr, h⟩ := bind_ok_inv h
  have hfrv := TcpLayerSegmentOut.max64_val _ _ _ hfr
  obtain ⟨⟨hs, he⟩, hfh, h⟩ := bind_ok_inv h
  unfold assemble.Runs.first_hole at hfh
  obtain ⟨rows, -, hfh⟩ := bind_ok_inv hfh
  obtain ⟨h1, _⟩ := TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hfh
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
  have hcast : (UScalar.cast UScalarTy.U64 c.send_buffer.len).val = c.send_buffer.len.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    have hb := c.send_buffer.len.hBounds
    simp only [UScalar.size, UScalarTy.numBits] at hb ⊢
    rcases System.Platform.numBits_eq with e | e <;> simp [e] at hb <;> omega
  have hsub : ∀ a b : U64, seq.sub0 a b = ok (core.num.U64.saturating_sub a b) := fun _ _ => rfl
  have hsab : c.incarnation.send.una.val ≤ start.val ∧
      (0 < avail.val → (start.val - c.incarnation.send.una.val) + avail.val ≤ c.send_buffer.len.val) := by
    split at hsa
    · simp only [lift, bind_ok, hsub] at hsa
      obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
      obtain ⟨i4, hi4, hsa⟩ := bind_ok_inv hsa
      have hi4v := TcpLayerArrive.min64_val _ _ _ hi4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      have hheld : (core.num.U64.saturating_sub (UScalar.cast UScalarTy.U64 c.send_buffer.len)
          (core.num.U64.saturating_sub hs c.incarnation.send.una)).val =
          c.send_buffer.len.val - (hs.val - c.incarnation.send.una.val) := by
        simp [RttProofs.saturating_sub_u64_val, hcast]
      refine ⟨by omega, fun hav => by omega⟩
    · simp only [lift, bind_ok, hsub] at hsa
      obtain ⟨i3, hi3, hsa⟩ := bind_ok_inv hsa
      have hi3v := TcpLayerArrive.min64_val _ _ _ hi3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      exact ⟨le_refl _, fun _ => by omega⟩
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨room, -, h⟩ := bind_ok_inv h
  obtain ⟨dm, -, h⟩ := bind_ok_inv h
  obtain ⟨t0, ht0, h⟩ := bind_ok_inv h
  have ht0v := TcpLayerArrive.min64_val _ _ _ ht0
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have htv := TcpLayerArrive.min64_val _ _ _ ht
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · have hpeq := Option.some.inj (ok_inj h); subst hpeq
    obtain ⟨e1, e2⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM _ _ _ _ hp
    rw [e2] at hpos
    rw [e1, e2]
    exact ⟨hsab.1, by have := hsab.2 (by omega); omega⟩

private theorem plan_lost_buf_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hpos : 0 < pl.text.val)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) :
    c.incarnation.send.una.val ≤ pl.seq.val ∧
      (pl.seq.val - c.incarnation.send.una.val) + pl.text.val ≤ c.send_buffer.len.val := by
  unfold output.Conn.plan_lost at h
  obtain ⟨fr, hfr, h⟩ := bind_ok_inv h
  have hfrv := TcpLayerSegmentOut.max64_val _ _ _ hfr
  obtain ⟨edge, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hfh, h⟩ := bind_ok_inv h
  unfold assemble.Runs.first_hole at hfh
  obtain ⟨rows, -, hfh⟩ := bind_ok_inv hfh
  obtain ⟨h1, _⟩ := TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hfh
  simp only [uncurry_apply_pair] at h
  split at h
  · cases ok_inj h
  · have hcast : (UScalar.cast UScalarTy.U64 c.send_buffer.len).val = c.send_buffer.len.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
      have hb := c.send_buffer.len.hBounds
      simp only [UScalar.size, UScalarTy.numBits] at hb ⊢
      rcases System.Platform.numBits_eq with e | e <;> simp [e] at hb <;> omega
    have hsub : ∀ a b : U64, seq.sub0 a b = ok (core.num.U64.saturating_sub a b) := fun _ _ => rfl
    simp only [lift, bind_ok, hsub] at h
    obtain ⟨i3, -, h⟩ := bind_ok_inv h
    obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
    have hi4v := TcpLayerArrive.min64_val _ _ _ hi4
    obtain ⟨dm, -, h⟩ := bind_ok_inv h
    obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
    have hi6v := TcpLayerArrive.min64_val _ _ _ hi6
    obtain ⟨text, htxt, h⟩ := bind_ok_inv h
    have htxtv := TcpLayerArrive.min64_val _ _ _ htxt
    split at h
    · cases ok_inj h
    · obtain ⟨p, hp, h⟩ := bind_ok_inv h
      have hpeq := Option.some.inj (ok_inj h); subst hpeq
      obtain ⟨e1, e2⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM _ _ _ _ hp
      rw [e2] at hpos
      rw [e1, e2]
      have hheld : (core.num.U64.saturating_sub (UScalar.cast UScalarTy.U64 c.send_buffer.len)
          (core.num.U64.saturating_sub hs c.incarnation.send.una)).val =
          c.send_buffer.len.val - (hs.val - c.incarnation.send.una.val) := by
        simp [RttProofs.saturating_sub_u64_val, hcast]
      refine ⟨by omega, by omega⟩

private theorem plan_text_le_unsent {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (source : conn.Conn B E) (pl : output.Plan)
    (hpos : 0 < pl.text.val)
    (huna_next : source.incarnation.state ≠ .SynSent ∧ source.incarnation.state ≠ .SynReceived →
      source.incarnation.send.una.val ≤ source.incarnation.send.next.val)
    (hnext_max : source.incarnation.send.next.val ≤ source.incarnation.send.max.val)
    (huna_max : source.incarnation.send.una.val ≤ source.incarnation.send.max.val)
    (hp : output.Conn.plan iR iM eR eM source = ok (.Segment pl)) :
    source.incarnation.send.una.val ≤ pl.seq.val ∧
      (pl.seq.val - source.incarnation.send.una.val) + pl.text.val ≤ source.send_buffer.len.val := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl := by
    intro o ho; unfold output.segment_or_nothing at ho
    cases o with
    | none => simp at ho
    | some x => cases ok_inj ho; rfl
  have hack_text0 : ∀ (c : conn.Conn B E),
      output.Conn.plan_ack iR iM eR eM c = ok (some pl) → False := by
    intro c ho
    have hq := (TcpLayerTopTimersBurstSent.plan_ack_quiet iR iM eR eM c pl ho).1
    rw [hq] at hpos; exact Nat.lt_irrefl 0 hpos
  have hsyn_text0 : ∀ (c : conn.Conn B E) (f : U8),
      output.Conn.plan_syn iR iM eR eM c f = ok (some pl) → False := by
    intro c f hs
    unfold output.Conn.plan_syn at hs
    split at hs
    · have hq := ok_inj hs; cases hq; simp at hpos
    · exact hack_text0 c hs
  have hnew_text : ∀ (u t : U64),
      u.val = source.send_buffer.len.val - (source.incarnation.send.next.val - source.incarnation.send.una.val) →
      t.val ≤ u.val →
      output.Conn.plan_new_text iR iM eR eM source u t = ok (.Segment pl) →
      pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
    intro u t _ htu hnt
    unfold output.Conn.plan_new_text at hnt
    obtain ⟨fin, -, hnt⟩ := bind_ok_inv hnt
    split at hnt
    · obtain ⟨_, -, hnt⟩ := bind_ok_inv hnt
      split at hnt
      · obtain ⟨_, -, hnt⟩ := bind_ok_inv hnt
        have e := ok_inj hnt; simp only [output.Planned.Segment.injEq] at e; subst e
        exact ⟨rfl, htu⟩
      · have e := ok_inj hnt; simp only [output.Planned.Segment.injEq] at e; subst e
        exact ⟨rfl, htu⟩
    · obtain ⟨b, hb, hnt⟩ := bind_ok_inv hnt
      split at hnt
      · rename_i hc
        obtain ⟨f, hf, hnt⟩ := bind_ok_inv hnt
        obtain ⟨_, -, hnt⟩ := bind_ok_inv hnt
        have hfb := TcpLayerSegmentOut.fits_bounds iR iM eR eM source u source.incarnation.agreed.send_mss f hf
        have hugt : 0 < u.val := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.2
        split at hnt
        · have e := ok_inj hnt; simp only [output.Planned.Segment.injEq] at e; subst e
          exact ⟨rfl, hfb.2.2⟩
        · have e := ok_inj hnt; simp only [output.Planned.Segment.injEq] at e; subst e
          exact ⟨rfl, by show 1 ≤ u.val; omega⟩
      · obtain ⟨_, -, hnt⟩ := bind_ok_inv hnt
        split at hnt
        · obtain ⟨_, -, hnt⟩ := bind_ok_inv hnt
          have e := ok_inj hnt; simp only [output.Planned.Segment.injEq] at e; subst e
          simp at hpos
        · obtain ⟨o, ho, hnt⟩ := bind_ok_inv hnt
          split at hnt
          · split at hnt <;> simp at hnt
          · rename_i p
            have e := ok_inj hnt; simp only [output.Planned.Segment.injEq] at e; subst e
            exact (hack_text0 source ho).elim
  have hnew_tx : ∀ (u : U64) (counted : Bool),
      u.val = source.send_buffer.len.val - (source.incarnation.send.next.val - source.incarnation.send.una.val) →
      output.Conn.plan_new_tx iR iM eR eM source u counted = ok (.Segment pl) →
      pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
    intro u counted hu htx
    unfold output.Conn.plan_new_tx at htx
    split at htx
    · unfold output.Conn.plan_ecn_hold at htx
      obtain ⟨mss, -, htx⟩ := bind_ok_inv htx
      obtain ⟨ts_room, -, htx⟩ := bind_ok_inv htx
      obtain ⟨rtx, -, htx⟩ := bind_ok_inv htx
      split at htx
      · obtain ⟨i, hi, htx⟩ := bind_ok_inv htx
        have hib := TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM source u mss i hi
        obtain ⟨i1, hi1, htx⟩ := bind_ok_inv htx
        have hi1m := TcpLayerScoreboard.min64_val hi1
        obtain ⟨text, htext, htx⟩ := bind_ok_inv htx
        have htm := TcpLayerScoreboard.min64_val htext
        split at htx
        · obtain ⟨fin, -, htx⟩ := bind_ok_inv htx
          obtain ⟨_, -, htx⟩ := bind_ok_inv htx
          split at htx
          · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
            have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
            have h_ti1 : text.val ≤ i1.val := htm ▸ Nat.min_le_left _ _
            have h_i1i : i1.val ≤ i.val := hi1m ▸ Nat.min_le_left _ _
            have h_iu : i.val ≤ u.val := hib.2
            exact ⟨rfl, by dsimp only; omega⟩
          · have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
            have h_ti1 : text.val ≤ i1.val := htm ▸ Nat.min_le_left _ _
            have h_i1i : i1.val ≤ i.val := hi1m ▸ Nat.min_le_left _ _
            have h_iu : i.val ≤ u.val := hib.2
            exact ⟨rfl, by dsimp only; omega⟩
        · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
          split at htx
          · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
            have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
            simp at hpos
          · obtain ⟨b1, -, htx⟩ := bind_ok_inv htx
            split at htx
            · rename_i hc
              obtain ⟨i2, hi2, htx⟩ := bind_ok_inv htx
              obtain ⟨f, hf, htx⟩ := bind_ok_inv htx
              obtain ⟨_, -, htx⟩ := bind_ok_inv htx
              have hfb := TcpLayerSegmentOut.fits_bounds iR iM eR eM source u mss i2 hi2
              have hugt : 0 < u.val := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.2
              split at htx
              · have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
                have hfm := TcpLayerScoreboard.min64_val hf
                exact ⟨rfl, le_trans (by rw [hfm]; exact Nat.min_le_left _ _) hfb.2.2⟩
              · have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
                exact ⟨rfl, by show 1 ≤ u.val; omega⟩
            · obtain ⟨b2, -, htx⟩ := bind_ok_inv htx
              split at htx
              · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
                have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
                simp at hpos
              · obtain ⟨o, ho, htx⟩ := bind_ok_inv htx
                cases o with
                | none => dsimp only at htx; split at htx <;> cases ok_inj htx
                | some p =>
                  have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
                  exact (hack_text0 _ ho).elim
      · obtain ⟨fin, -, htx⟩ := bind_ok_inv htx
        split at htx
        · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
          have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
          simp at hpos
        · obtain ⟨b1, -, htx⟩ := bind_ok_inv htx
          split at htx
          · rename_i hc
            obtain ⟨i2, hi2, htx⟩ := bind_ok_inv htx
            obtain ⟨f, hf, htx⟩ := bind_ok_inv htx
            obtain ⟨_, -, htx⟩ := bind_ok_inv htx
            have hfb := TcpLayerSegmentOut.fits_bounds iR iM eR eM source u mss i2 hi2
            have hugt : 0 < u.val := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.2
            split at htx
            · have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
              have hfm := TcpLayerScoreboard.min64_val hf
              exact ⟨rfl, le_trans (by rw [hfm]; exact Nat.min_le_left _ _) hfb.2.2⟩
            · have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
              exact ⟨rfl, by show 1 ≤ u.val; omega⟩
          · obtain ⟨b2, -, htx⟩ := bind_ok_inv htx
            split at htx
            · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
              have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
              simp at hpos
            · obtain ⟨o, ho, htx⟩ := bind_ok_inv htx
              cases o with
              | none => dsimp only at htx; split at htx <;> cases ok_inj htx
              | some p =>
                have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
                exact (hack_text0 _ ho).elim
    · obtain ⟨mss, -, htx⟩ := bind_ok_inv htx
      obtain ⟨ts_room, -, htx⟩ := bind_ok_inv htx
      obtain ⟨⟨r, in_fast⟩, hr, htx⟩ := bind_ok_inv htx
      have hr_eq : r = source.incarnation.congestion.recovery := by
        cases hrc : source.incarnation.congestion.recovery <;> rw [hrc] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
      subst hr_eq
      simp only [uncurry_apply_pair] at htx
      obtain ⟨hold, -, htx⟩ := bind_ok_inv htx
      have handle_tail : ∀ (r1 : congestion.Repair),
          let c1 : conn.Conn B E := { source with incarnation := { source.incarnation with
              congestion := { source.incarnation.congestion with
                recovery := source.incarnation.congestion.recovery, repair := r1 } } }
          (do
            let b ← seq.reached source.incarnation.timers.persist source.now
            if (((((¬ (in_fast && hold)) && b) &&
                (u > 0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64)) then
              let i0 ← output.Conn.fits iR iM eR eM c1 u mss
              let fits ← seq.min64 i0 ts_room
              let i ← lift (arrive.ACK ||| arrive.PSH)
              if fits > 0#u64 then
                ok (output.Planned.Segment { seq := source.incarnation.send.next, text := fits, flags := i })
              else
                ok (output.Planned.Segment { seq := source.incarnation.send.next, text := 1#u64, flags := i })
            else
              let b2 ← match source.incarnation.keep_alive_owed with
                | conn.KeepAlive.No => ok false
                | conn.KeepAlive.Owed => ok true
              if (b2 && (source.incarnation.send.max = source.incarnation.send.una)) && (¬ source.incarnation.ack_owed) then
                let i ← source.incarnation.send.next - 1#u64
                ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
              else
                let o ← output.Conn.plan_ack iR iM eR eM c1
                match o with
                | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
                | some p => ok (output.Planned.Segment p)) = ok (output.Planned.Segment pl) →
          pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
        intro r1 c1 htl
        obtain ⟨b, -, htl⟩ := bind_ok_inv htl
        split at htl
        · rename_i hc
          obtain ⟨i0, hi0, htl⟩ := bind_ok_inv htl
          obtain ⟨f, hf, htl⟩ := bind_ok_inv htl
          obtain ⟨_, -, htl⟩ := bind_ok_inv htl
          have hi0b := TcpLayerSegmentOut.fits_bounds iR iM eR eM c1 u mss i0 hi0
          have hfm := TcpLayerScoreboard.min64_val hf
          have hugt : 0 < u.val := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.2
          split at htl
          · have e := ok_inj htl; simp only [output.Planned.Segment.injEq] at e; subst e
            exact ⟨rfl, le_trans (by rw [hfm]; exact Nat.min_le_left _ _) hi0b.2.2⟩
          · have e := ok_inj htl; simp only [output.Planned.Segment.injEq] at e; subst e
            exact ⟨rfl, by show 1 ≤ u.val; omega⟩
        · obtain ⟨b2, -, htl⟩ := bind_ok_inv htl
          split at htl
          · obtain ⟨_, -, htl⟩ := bind_ok_inv htl
            have e := ok_inj htl; simp only [output.Planned.Segment.injEq] at e; subst e
            simp at hpos
          · obtain ⟨o, ho, htl⟩ := bind_ok_inv htl
            split at htl
            · split at htl <;> simp at htl
            · rename_i p
              have e := ok_inj htl; simp only [output.Planned.Segment.injEq] at e; subst e
              exact (hack_text0 c1 ho).elim
      split at htx
      · obtain ⟨⟨s, r1, text⟩, htext, htx⟩ := bind_ok_inv htx
        have hst : s = source.incarnation.send ∧ text.val ≤ u.val := by
          split at htext
          · obtain ⟨i0, hi0, htext⟩ := bind_ok_inv htext
            have hi0b := TcpLayerSegmentOut.sendable_pick_val iR iM eR eM _ counted u mss i0 hi0
            obtain ⟨raw, hraw, htext⟩ := bind_ok_inv htext
            have hraw_le := TcpLayerScoreboard.min64_val hraw
            obtain ⟨⟨r2, b⟩, -, htext⟩ := bind_ok_inv htext
            simp only [uncurry_apply_pair] at htext
            obtain ⟨⟨s1, i⟩, hsi, htext⟩ := bind_ok_inv htext
            have hi0_u : i0.val ≤ u.val := by
              cases counted
              · exact (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM _ u mss i0 hi0).2
              · obtain ⟨t0, ht0, htle, _⟩ := TcpLayerSegmentOut.sendable_counted_bounds iR iM eR eM _ u mss i0 hi0
                exact le_trans htle (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM _ u mss t0 ht0).2
            have hs1_i : s1 = source.incarnation.send ∧ i.val ≤ raw.val := by
              split at hsi
              · obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                simp only [lift, bind_ok] at hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨t1, ht1, hsi⟩ := bind_ok_inv hsi
                have ht1v : t1.val ≤ raw.val := by
                  split at ht1
                  · rw [← ok_inj ht1]; exact Nat.zero_le _
                  · have := TcpLayerScoreboard.min64_val ht1
                    have := Nat.min_le_right (i.val) raw.val
                    omega
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsi)
                exact ⟨rfl, ht1v⟩
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsi)
                exact ⟨rfl, le_refl _⟩
            simp only [uncurry_apply_pair] at htext
            obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (ok_inj htext)
            exact ⟨hs1_i.1, by omega⟩
          · obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (ok_inj htext)
            exact ⟨rfl, Nat.zero_le _⟩
        obtain ⟨hse, htu⟩ := hst
        rw [hse] at htx
        simp only [uncurry_apply_pair] at htx
        obtain ⟨fin, -, htx⟩ := bind_ok_inv htx
        split at htx
        · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
          split at htx
          · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
            have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
            exact ⟨rfl, htu⟩
          · have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
            exact ⟨rfl, htu⟩
        · exact handle_tail r1 htx
      · exact handle_tail source.incarnation.congestion.repair htx
  have hopen_case : source.incarnation.state ≠ .SynSent ∧ source.incarnation.state ≠ .SynReceived →
      output.Conn.plan_open iR iM eR eM source = ok (.Segment pl) →
      source.incarnation.send.una.val ≤ pl.seq.val ∧
        (pl.seq.val - source.incarnation.send.una.val) + pl.text.val ≤ source.send_buffer.len.val := by
    intro hns hopn
    have hun := huna_next hns
    have hnew_case : output.Conn.plan_new iR iM eR eM source = ok (.Segment pl) →
        pl.seq = source.incarnation.send.next ∧
        pl.text.val ≤ source.send_buffer.len.val - (source.incarnation.send.next.val - source.incarnation.send.una.val) := by
      intro hnw
      obtain ⟨u, hu, huv⟩ := TcpLayerTopTimersPlan.unsent_total iR iM eR eM source
      unfold output.Conn.plan_new at hnw
      rw [hu, bind_ok] at hnw
      have hfinish_cold_or_fast : ∀ (b_cold : Bool),
          (if b_cold then output.Conn.plan_new_cold iR iM eR eM source u
            else do
              let (a, text) ←
                if u > 0#u64 then do
                  let text1 ← output.Conn.sendable_unsent iR iM eR eM source u source.incarnation.agreed.send_mss
                  ok (source.incarnation.agreed, text1)
                else ok (source.incarnation.agreed, 0#u64)
              output.Conn.plan_new_text iR iM eR eM { source with incarnation := { source.incarnation with agreed := a } } u text) =
            ok (.Segment pl) →
          pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
        intro b_cold hcf
        cases b_cold with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcf
          obtain ⟨⟨a, t⟩, hat, hcf⟩ := bind_ok_inv hcf; simp only [uncurry_apply_pair] at hcf
          have ha_t : a = source.incarnation.agreed ∧ t.val ≤ u.val := by
            split at hat
            · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              exact ⟨rfl, (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM source u _ t1 ht1).2⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              exact ⟨rfl, Nat.zero_le _⟩
          obtain ⟨rfl, htu⟩ := ha_t
          exact hnew_text u t huv htu hcf
        | true =>
          simp only [↓reduceIte] at hcf
          unfold output.Conn.plan_new_cold at hcf
          obtain ⟨limited, hlimited, hcf⟩ := bind_ok_inv hcf
          cases limited with
          | some p =>
            have hp0 := ok_inj hcf; simp only [output.Planned.Segment.injEq] at hp0; subst p
            obtain ⟨_, hseq, hlen⟩ := TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM source u pl hlimited
            exact ⟨hseq, hlen⟩
          | none =>
            obtain ⟨_, -, hcf⟩ := bind_ok_inv hcf
            split at hcf
            · unfold output.Conn.plan_new_initial at hcf
              obtain ⟨_, -, hcf⟩ := bind_ok_inv hcf
              split at hcf
              · exact hnew_tx u true huv hcf
              · obtain ⟨⟨a, t⟩, hat, hcf⟩ := bind_ok_inv hcf; simp only [uncurry_apply_pair] at hcf
                have ha_t : a = source.incarnation.agreed ∧ t.val ≤ u.val := by
                  split at hat
                  · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
                    obtain ⟨t0, ht0, htle, _⟩ :=
                      TcpLayerSegmentOut.sendable_counted_bounds iR iM eR eM source u _ t1 ht1
                    have hb0 := TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM source u _ t0 ht0
                    exact ⟨rfl, le_trans htle hb0.2⟩
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
                    exact ⟨rfl, Nat.zero_le _⟩
                obtain ⟨rfl, htu⟩ := ha_t
                exact hnew_text u t huv htu hcf
            · exact hnew_tx u false huv hcf
      split at hnw
      · obtain ⟨⟨f, b⟩, hf, hnw⟩ := bind_ok_inv hnw; simp only [uncurry_apply_pair] at hnw
        obtain ⟨⟨ka, b1⟩, hka_b, hnw⟩ := bind_ok_inv hnw; simp only [uncurry_apply_pair] at hnw
        have hfk : f = source.incarnation.send.fin ∧ ka = source.incarnation.keep_alive_owed := by
          have hf1 : f = source.incarnation.send.fin := by
            cases hfc : source.incarnation.send.fin <;> rw [hfc] at hf <;> exact (Prod.mk.inj (ok_inj hf)).1.symm
          have hk1 : ka = source.incarnation.keep_alive_owed := by
            cases hkc : source.incarnation.keep_alive_owed <;> rw [hkc] at hka_b <;> exact (Prod.mk.inj (ok_inj hka_b)).1.symm
          exact ⟨hf1, hk1⟩
        obtain ⟨rfl, rfl⟩ := hfk
        have hsrc_eq : ({ source with incarnation := { source.incarnation with
            keep_alive_owed := source.incarnation.keep_alive_owed,
            send := { source.incarnation.send with fin := source.incarnation.send.fin } } } :
            conn.Conn B E) = source := by
          cases source; simp
        have hsrc_ag : ∀ a, ({ source with incarnation := { source.incarnation with
            keep_alive_owed := source.incarnation.keep_alive_owed, agreed := a,
            send := { source.incarnation.send with fin := source.incarnation.send.fin } } } :
            conn.Conn B E) = { source with incarnation := { source.incarnation with agreed := a } } := by
          intro a; cases source; simp
        rw [hsrc_eq] at hnw
        split at hnw
        · obtain ⟨o, ho, hnw⟩ := bind_ok_inv hnw
          have := son o hnw; subst this
          exact (hack_text0 _ ho).elim
        · simp only [lift, bind_ok] at hnw
          split at hnw
          · have hfin := hfinish_cold_or_fast true (by simp only [↓reduceIte]; exact hnw)
            exact ⟨hfin.1, by omega⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, hsrc_ag] at hnw
            have hfin := hfinish_cold_or_fast false (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hnw)
            exact ⟨hfin.1, by omega⟩
      · simp only [lift, bind_ok] at hnw
        split at hnw
        · have hfin := hfinish_cold_or_fast true (by simp only [↓reduceIte]; exact hnw)
          exact ⟨hfin.1, by omega⟩
        · have hfin := hfinish_cold_or_fast false (by
            simp only [Bool.false_eq_true, ↓reduceIte]; exact hnw)
          exact ⟨hfin.1, by omega⟩
    unfold output.Conn.plan_open at hopn
    split at hopn
    · obtain ⟨_, -, hopn⟩ := bind_ok_inv hopn
      obtain ⟨o, ho, hopn⟩ := bind_ok_inv hopn
      exact (hsyn_text0 source _ (son o hopn ▸ ho)).elim
    · obtain ⟨⟨r, _⟩, hr, hopn⟩ := bind_ok_inv hopn
      have hr_eq : r = source.incarnation.resend := by
        cases hrc : source.incarnation.resend <;> rw [hrc] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
      subst hr_eq
      have hce : { source with incarnation := { source.incarnation with resend := source.incarnation.resend } } = source := rfl
      simp only [uncurry_apply_pair, hce] at hopn
      split at hopn
      · obtain ⟨hseq, htu⟩ := hnew_case hopn
        rw [hseq]
        have hdiff_le : source.incarnation.send.next.val - source.incarnation.send.una.val ≤
            source.send_buffer.len.val := by omega
        omega
      · unfold output.Conn.plan_owed at hopn
        obtain ⟨o, ho, hopn⟩ := bind_ok_inv hopn
        cases o with
        | none =>
          obtain ⟨hseq, htu⟩ := hnew_case hopn
          rw [hseq]
          have hdiff_le : source.incarnation.send.next.val - source.incarnation.send.una.val ≤
              source.send_buffer.len.val := by omega
          omega
        | some p =>
          obtain ⟨_, -, hopn⟩ := bind_ok_inv hopn
          split at hopn
          · obtain ⟨o1, ho1, hopn⟩ := bind_ok_inv hopn
            cases o1 with
            | none => cases ok_inj hopn
            | some a =>
              have e := ok_inj hopn; simp only [output.Planned.Segment.injEq] at e; subst e
              exact (hack_text0 _ ho1).elim
          · have e := ok_inj hopn; simp only [output.Planned.Segment.injEq] at e; subst e
            rw [TcpLayerSackEcn.plan_resend_rfc iR iM eR eM source] at ho
            cases hr2 : source.incarnation.resend
            · simp only [hr2] at ho
              exact plan_first_buf_bound iR iM eR eM source p hpos ho
            · simp only [hr2] at ho
              exact plan_first_buf_bound iR iM eR eM source p hpos ho
            · simp only [hr2] at ho
              exact plan_lost_buf_bound iR iM eR eM source p hpos ho
  unfold output.Conn.plan at hp
  cases hst : source.incarnation.state <;> simp only [hst] at hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp; exact (hack_text0 _ (son o hp ▸ ho)).elim
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp; exact (hack_text0 _ (son o hp ▸ ho)).elim
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    exact (hsyn_text0 _ _ (son o hp ▸ ho)).elim
  · unfold output.Conn.plan_syn_received at hp
    split at hp
    · obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
      exact (hsyn_text0 _ _ (son o hp ▸ ho)).elim
    · obtain ⟨⟨_, _⟩, _, hp⟩ := bind_ok_inv hp
      simp only [uncurry_apply_pair] at hp
      split at hp
      · split at hp
        · obtain ⟨_, -, hp⟩ := bind_ok_inv hp
          have e := ok_inj hp; simp only [output.Planned.Segment.injEq] at e; subst e
          simp at hpos
        · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp; exact (hack_text0 _ (son o hp ▸ ho)).elim
      · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp; exact (hack_text0 _ (son o hp ▸ ho)).elim
  · exact hopen_case (by simp [hst]) hp
  · exact hopen_case (by simp [hst]) hp
  · exact hopen_case (by simp [hst]) hp
  · exact hopen_case (by simp [hst]) hp
  · exact hopen_case (by simp [hst]) hp
  · exact hopen_case (by simp [hst]) hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp; exact (hack_text0 _ (son o hp ▸ ho)).elim

private theorem plan_row_plan_source {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row3 : conn.Conn B E) (key : Array U8 32#usize)
    (built b5 : output.Built) (now : U64) (res : U8)
    (hres : res = 1#u8)
    (hplan : plan_row bR bM eR eM row key built now = ok (res, row3, b5))
    (hpos : 0 < b5.plan.text.val) :
    ∃ source : conn.Conn B E,
      source.incarnation.send = row3.incarnation.send ∧
      source.send_buffer = row3.send_buffer ∧
      source.sacked = row3.sacked ∧
      source.incarnation.state = row3.incarnation.state ∧
      source.incarnation.resend = row3.incarnation.resend ∧
      output.Conn.plan bR bM eR eM source = ok (.Segment b5.plan) := by
  have hres0 : res ≠ 0#u8 := by rw [hres]; decide
  have hres2 : res ≠ PLAN_AGAIN := by rw [hres]; simp [PLAN_AGAIN]
  unfold plan_row at hplan
  obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
  obtain ⟨row1, _, hplan⟩ := bind_ok_inv hplan
  obtain ⟨p, hp, hplan⟩ := bind_ok_inv hplan
  cases p with
  | Nothing =>
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact (hres0 rfl).elim
  | Held =>
    obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact (hres0 rfl).elim
  | Segment pl =>
    dsimp only at hplan
    have hfinish : ∀ (r_out : conn.Conn B E),
        r_out.incarnation.send = row1.incarnation.send →
        r_out.send_buffer = row1.send_buffer →
        r_out.sacked = row1.sacked →
        r_out.incarnation.state = row1.incarnation.state →
        r_out.incarnation.resend = row1.incarnation.resend →
        (do
          let i_now ← if now > r_out.now then ok now else ok r_out.now
          let o ← output.Conn.build bR bM eR eM { r_out with now := i_now } pl
          match o with
          | none => ok (0#u8, { r_out with now := i_now }, built)
          | some out => ok (1#u8, { r_out with now := i_now }, out)) = ok (res, row3, b5) →
        ∃ source : conn.Conn B E,
          source.incarnation.send = row3.incarnation.send ∧
          source.send_buffer = row3.send_buffer ∧
          source.sacked = row3.sacked ∧
          source.incarnation.state = row3.incarnation.state ∧
          source.incarnation.resend = row3.incarnation.resend ∧
          output.Conn.plan bR bM eR eM source = ok (.Segment b5.plan) := by
      intro r_out h1 h2 h3 h4 h5 hrun
      obtain ⟨i_now, _, hrun⟩ := bind_ok_inv hrun
      obtain ⟨o, ho, hrun⟩ := bind_ok_inv hrun
      cases o with
      | none => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hrun); exact (hres0 rfl).elim
      | some b5 =>
        obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj hrun)
        have hbf := TcpLayerSegmentOut.build_facts bR bM eR eM { r_out with now := i_now } pl b5 ho
        rw [hbf]
        exact ⟨row1, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, hp⟩
    have hcheck_branch : ∀ (r_in : conn.Conn B E),
        r_in.incarnation.send = row1.incarnation.send →
        r_in.send_buffer = row1.send_buffer →
        r_in.sacked = row1.sacked →
        r_in.incarnation.state = row1.incarnation.state →
        r_in.incarnation.resend = row1.incarnation.resend →
        (if pl.seq < r_in.incarnation.send.max then do
          let i2 ← lift (arrive.SYN ||| arrive.FIN)
          let i3 ← lift (pl.flags &&& i2)
          if (pl.text > 0#u64) || (i3 != 0#u8) then do
            let (b2, row2) ← arrive.Conn.check_retrans_r1_r2 bR bM eR eM r_in now
            if b2 then do
              let i4 ← if now > row2.now then ok now else ok row2.now
              let o ← output.Conn.build bR bM eR eM { row2 with now := i4 } pl
              match o with
              | none => ok (0#u8, { row2 with now := i4 }, built)
              | some b3 => ok (1#u8, { row2 with now := i4 }, b3)
            else do
              let b3 ← seq.reached row2.incarnation.timers.persist now
              let t ← if b3 then conn.Timers.settle { row2.incarnation.timers with persist := seq.FAR } else ok row2.incarnation.timers
              let o ← output.Conn.plan_ack bR bM eR eM { row2 with incarnation := { row2.incarnation with timers := t } }
              match o with
              | none => ok (0#u8, { row2 with incarnation := { row2.incarnation with timers := t }, owes := false }, built)
              | some ack => do
                let i4 ← if now > row2.now then ok now else ok row2.now
                let o1 ← output.Conn.build bR bM eR eM { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 } ack
                match o1 with
                | none => ok (0#u8, { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 }, built)
                | some b4 => ok (1#u8, { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 }, b4)
          else do
            let i4 ← if now > r_in.now then ok now else ok r_in.now
            let o ← output.Conn.build bR bM eR eM { r_in with now := i4 } pl
            match o with
            | none => ok (0#u8, { r_in with now := i4 }, built)
            | some b3 => ok (1#u8, { r_in with now := i4 }, b3)
        else do
          let i4 ← if now > r_in.now then ok now else ok r_in.now
          let o ← output.Conn.build bR bM eR eM { r_in with now := i4 } pl
          match o with
          | none => ok (0#u8, { r_in with now := i4 }, built)
          | some b3 => ok (1#u8, { r_in with now := i4 }, b3)) = ok (res, row3, b5) →
        ∃ source : conn.Conn B E,
          source.incarnation.send = row3.incarnation.send ∧
          source.send_buffer = row3.send_buffer ∧
          source.sacked = row3.sacked ∧
          source.incarnation.state = row3.incarnation.state ∧
          source.incarnation.resend = row3.incarnation.resend ∧
          output.Conn.plan bR bM eR eM source = ok (.Segment b5.plan) := by
      intro r_in hs1 hs2 hs3 hs4 hs5 hcb0
      split at hcb0
      · simp only [lift, bind_ok] at hcb0
        split at hcb0
        · obtain ⟨⟨allow, row2⟩, hcr, hcb1⟩ := bind_ok_inv hcb0; simp only [uncurry_apply_pair] at hcb1
          obtain ⟨_, row2', hcr', _, hallowed⟩ := TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec bR bM eR eM r_in now
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans hcr'))
          cases allow with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcb1
            obtain ⟨_, _, hcb2⟩ := bind_ok_inv hcb1
            obtain ⟨_, _, hcb3⟩ := bind_ok_inv hcb2
            obtain ⟨ack, hack, hcb4⟩ := bind_ok_inv hcb3
            cases ack with
            | none => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hcb4); exact (hres0 rfl).elim
            | some apl =>
              obtain ⟨_, _, hcb5⟩ := bind_ok_inv hcb4
              obtain ⟨o, ho, hcb6⟩ := bind_ok_inv hcb5
              cases o with
              | none => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hcb6); exact (hres0 rfl).elim
              | some b5 =>
                obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj hcb6)
                have hbf := TcpLayerSegmentOut.build_facts bR bM eR eM _ apl b5 ho
                have hq := (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ apl hack).1
                rw [hbf, hq] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
          | true =>
            simp only [↓reduceIte] at hcb1
            obtain ⟨hr_eq, _⟩ := hallowed rfl
            rw [hr_eq] at hcb1
            exact hfinish r_in hs1 hs2 hs3 hs4 hs5 hcb1
        · exact hfinish r_in hs1 hs2 hs3 hs4 hs5 hcb0
      · exact hfinish r_in hs1 hs2 hs3 hs4 hs5 hcb0
    by_cases htxt : pl.text > 0#u64
    · rw [if_true' htxt] at hplan
      obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
      obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
      split at hplan
      · obtain ⟨⟨b1, row2⟩, hrst, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
        have hr2_eq : row2.incarnation.send = row1.incarnation.send ∧
            row2.send_buffer = row1.send_buffer ∧ row2.sacked = row1.sacked ∧
            row2.incarnation.state = row1.incarnation.state ∧
            row2.incarnation.resend = row1.incarnation.resend := by
          unfold output.Conn.restart_after_idle at hrst
          obtain ⟨_, _, hrst⟩ := bind_ok_inv hrst
          obtain ⟨_, _, hrst⟩ := bind_ok_inv hrst
          obtain ⟨⟨_, _⟩, _, hrst⟩ := bind_ok_inv hrst; simp only [uncurry_apply_pair] at hrst
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrst); exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hplan
          obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact (hres2 rfl).elim
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hplan
          exact hcheck_branch row2 hr2_eq.1 hr2_eq.2.1 hr2_eq.2.2.1 hr2_eq.2.2.2.1 hr2_eq.2.2.2.2 hplan
      · exact hcheck_branch row1 rfl rfl rfl rfl rfl hplan
    · rw [if_false' htxt] at hplan
      exact hcheck_branch row1 rfl rfl rfl rfl rfl hplan

private theorem offer_tail_plan_source {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (len : Usize)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (h : (if row.owes then do
        let (r, b) ← match row.reset with
          | conn.Reset.None => ok (conn.Reset.None, true)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
        if b then do
          let (i, eff1) ← if now > s.clock then ok (now, now) else ok (s.clock, s.clock)
          let (planned, row3, b3) ←
            plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              { row with reset := r } s.key s.built eff1
          let (b4, row4, planned1) ←
            if planned = PLAN_AGAIN then do
              let (planned2, row5, b5) ←
                plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row3 s.key b3 eff1
              ok (b5, row5, planned2)
            else ok (b3, row3, planned)
          if planned1 != 1#u8 then
            let t1 := back (some row4)
            ok (none, { s with rows := t1, built := b4, clock := i })
          else do
            let i1 ← output.Built.length b4
            let t1 := back (some row4)
            ok (some i1, { s with rows := t1, prepared := Prepared.Row at_, built := b4, clock := i })
        else do
          let t1 := back (some { row with reset := r })
          Tcp.offer_reset mem { s with rows := t1 } at_ now
      else do
        let t1 := back (some row)
        ok (none, { s with rows := t1 })) = ok (some len, s1))
    (hpos : 0 < s1.built.plan.text.val) :
    s1.prepared = Prepared.Reset ∨
    (s1.prepared = Prepared.Row at_ ∧
      ∃ c : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧
        ∃ source : conn.Conn Bf Rn,
          source.incarnation.send = c.incarnation.send ∧
          source.send_buffer = c.send_buffer ∧
          source.sacked = c.sacked ∧
          source.incarnation.state = c.incarnation.state ∧
          source.incarnation.resend = c.incarnation.resend ∧
          output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst source = ok (.Segment s1.built.plan)) := by
  split at h
  · obtain ⟨⟨r, b⟩, hr, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, _, hprep, _⟩ :=
        TcpLayerTopTimersProgress.offer_reset_facts mem hRows { s with rows := back (some { row with reset := r }) }
          s1 at_ now (some len) h
      exact Or.inl (hprep len rfl)
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, eff1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨planned, row3, b3⟩, hplan1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨b4, row4, planned1⟩, hplan2, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      by_cases hne : (planned1 != 1#u8) = true
      · simp only [hne, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1
      · have hne' : (planned1 != 1#u8) = false := Bool.eq_false_iff.mpr hne
        have hp1_eq : planned1 = 1#u8 := by
          by_contra h1; exact hne (bne_iff_ne.mpr h1)
        simp only [hne', Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨_, hread⟩ := hRows.2.1 s.rows at_ row back hmut row4
        refine Or.inr ⟨rfl, row4, ?_, ?_⟩
        · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row4)) at_ = _
          rw [hread at_]; simp
        · split at hplan2
          · obtain ⟨⟨planned2, row5, b5⟩, hp2, heq2⟩ := bind_ok_inv hplan2
            obtain ⟨hb4_eq, hp_eq⟩ := Prod.mk.inj (ok_inj heq2)
            obtain ⟨hr4_eq, hpl1_eq⟩ := Prod.mk.inj hp_eq
            rw [← hpl1_eq] at hp1_eq
            rw [← hr4_eq]
            dsimp only
            rw [← hb4_eq]
            exact plan_row_plan_source _ _ _ _ row3 row5 s.key b3 b5 eff1 planned2 hp1_eq hp2 (hb4_eq ▸ hpos)
          · obtain ⟨hb4_eq, hp_eq⟩ := Prod.mk.inj (ok_inj hplan2)
            obtain ⟨hr4_eq, hpl1_eq⟩ := Prod.mk.inj hp_eq
            rw [← hpl1_eq] at hp1_eq
            rw [← hr4_eq]
            dsimp only
            rw [← hb4_eq]
            exact plan_row_plan_source _ _ _ _ { row with reset := r } row3 s.key s.built b3 eff1
              planned hp1_eq hplan1 (hb4_eq ▸ hpos)
  · cases (Prod.mk.inj (ok_inj h)).1

private theorem offer_after_tick_plan_source {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (len : Usize)
    (h : Tcp.offer_after_tick mem s at_ now eff = ok (some len, s1))
    (hpos : 0 < s1.built.plan.text.val) :
    s1.prepared = Prepared.Reset ∨
    (s1.prepared = Prepared.Row at_ ∧
      ∃ c : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧
        ∃ source : conn.Conn Bf Rn,
          source.incarnation.send = c.incarnation.send ∧
          source.send_buffer = c.send_buffer ∧
          source.sacked = c.sacked ∧
          source.incarnation.state = c.incarnation.state ∧
          source.incarnation.resend = c.incarnation.resend ∧
          output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst source = ok (.Segment s1.built.plan)) := by
  unfold Tcp.offer_after_tick at h
  obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none => cases (Prod.mk.inj (ok_inj h)).1
  | some row =>
    obtain ⟨⟨⟨_, _, _⟩, row1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨self1, _, h⟩ := bind_ok_inv h
    obtain ⟨o1, back1, _, hmut1⟩ := hRows.1 self1.rows at_
    rw [hmut1, bind_ok] at h; simp only [uncurry_apply_pair] at h
    cases o1 with
    | none => cases (Prod.mk.inj (ok_inj h)).1
    | some row2 =>
      exact offer_tail_plan_source mem hRows self1 s1 at_ now row2 back1 len hmut1 h hpos

private theorem offer_plan_source {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer mem s at_ now = ok (some len, s1))
    (hpos : 0 < s1.built.plan.text.val) :
    s1.prepared = Prepared.Reset ∨
    (s1.prepared = Prepared.Row at_ ∧
      ∃ c : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧
        ∃ source : conn.Conn Bf Rn,
          source.incarnation.send = c.incarnation.send ∧
          source.send_buffer = c.send_buffer ∧
          source.sacked = c.sacked ∧
          source.incarnation.state = c.incarnation.state ∧
          source.incarnation.resend = c.incarnation.resend ∧
          output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst source = ok (.Segment s1.built.plan)) := by
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none => cases (Prod.mk.inj (ok_inj h)).1
  | some row =>
    by_cases hwf : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwf, ↓reduceIte] at h
      obtain ⟨eff, _, h⟩ := bind_ok_inv h
      by_cases hle : row.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        exact offer_after_tick_plan_source mem hRows { s with rows := back0 (some row) } s1 at_ now eff len h hpos
      · simp only [hle, Bool.false_eq_true, ↓reduceIte] at h
        exact offer_tail_plan_source mem hRows s s1 at_ now row back0 len hmut0 h hpos
    · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at h
      exact offer_tail_plan_source mem hRows s s1 at_ now row back0 len hmut0 h hpos

private theorem choose_rows_cold_loop_plan_source {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (ridx len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_rows_cold_loop mem s now count at_ seen = ok (some (ridx, len), s1) →
      0 < s1.built.plan.text.val →
      s1.prepared = Prepared.Row ridx ∧
      ∃ c : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) ∧
        ∃ source : conn.Conn Bf Rn,
          source.incarnation.send = c.incarnation.send ∧
          source.send_buffer = c.send_buffer ∧
          source.sacked = c.sacked ∧
          source.incarnation.state = c.incarnation.state ∧
          source.incarnation.resend = c.incarnation.resend ∧
          output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst source = ok (.Segment s1.built.plan) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen ridx len hfuel hloop
    rw [Tcp.choose_rows_cold_loop] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    cases (Prod.mk.inj (ok_inj hloop)).1
  | succ fuel ih =>
    intro s s1 now count at_ seen ridx len hfuel hloop hpos
    rw [Tcp.choose_rows_cold_loop] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o0 with
      | none =>
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := TcpLayerScoreboard.add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, _, hloop⟩ := bind_ok_inv hloop
        split at hloop
        · exact ih s2 s1 now count 0#usize seen1 ridx len (by omega) hloop hpos
        · exact ih s2 s1 now count at1 seen1 ridx len (by omega) hloop hpos
      | some len0 =>
        cases hp : s2.prepared with
        | Nothing | Reset =>
          simp only [hp] at hloop; cases (Prod.mk.inj (ok_inj hloop)).1
        | Row j =>
          simp only [hp] at hloop
          obtain ⟨hpeq, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpeq)
          rcases offer_plan_source mem hRows s s2 at_ now len0 hoff hpos with hr | ⟨hrow_eq, c, hc, src⟩
          · rw [hp] at hr; cases hr
          · rw [hp] at hrow_eq; obtain rfl := Prepared.Row.inj hrow_eq
            exact ⟨hp, c, hc, src⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      cases (Prod.mk.inj (ok_inj hloop)).1

private theorem choose_len_loop0_plan_source {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop0 mem s now count at_ seen = ok (some len, s1) →
      0 < s1.built.plan.text.val →
      s1.prepared = Prepared.Reset ∨
      ∃ at_ c, s1.prepared = Prepared.Row at_ ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧
        ∃ source : conn.Conn Bf Rn,
          source.incarnation.send = c.incarnation.send ∧
          source.send_buffer = c.send_buffer ∧
          source.sacked = c.sacked ∧
          source.incarnation.state = c.incarnation.state ∧
          source.incarnation.resend = c.incarnation.resend ∧
          output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst source = ok (.Segment s1.built.plan) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen len hfuel hloop
    rw [Tcp.choose_len_loop0] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    cases (Prod.mk.inj (ok_inj hloop)).1
  | succ fuel ih =>
    intro s s1 now count at_ seen len hfuel hloop hpos
    rw [Tcp.choose_len_loop0] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o0 with
      | some len0 =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
        rcases offer_plan_source mem hRows s s2 at_ now len0 hoff hpos with hr | ⟨hp, c, hc, src⟩
        · exact Or.inl hr
        · exact Or.inr ⟨at_, c, hp, hc, src⟩
      | none =>
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := TcpLayerScoreboard.add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, _, hloop⟩ := bind_ok_inv hloop
        split at hloop
        · exact ih s2 s1 now count 0#usize seen1 len (by omega) hloop hpos
        · exact ih s2 s1 now count at1 seen1 len (by omega) hloop hpos
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      cases (Prod.mk.inj (ok_inj hloop)).1

private theorem choose_len_plan_source {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (len at_ : Usize)
    (hcl : Tcp.choose_len mem s now = ok (some len, s1))
    (hsel : s1.prepared = Prepared.Row at_)
    (hpos : 0 < s1.built.plan.text.val) :
    ∃ c : conn.Conn Bf Rn,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧
      ∃ source : conn.Conn Bf Rn,
        source.incarnation.send = c.incarnation.send ∧
        source.send_buffer = c.send_buffer ∧
        source.sacked = c.sacked ∧
        source.incarnation.state = c.incarnation.state ∧
        source.incarnation.resend = c.incarnation.resend ∧
        output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst source = ok (.Segment s1.built.plan) := by
  unfold Tcp.choose_len at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    obtain ⟨⟨eff, s1'⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
    obtain ⟨s2, _, hcl⟩ := bind_ok_inv hcl
    by_cases howed : s2.owed_len > 0#usize
    · simp only [howed, ite_true] at hcl
      obtain ⟨i, -, hcl⟩ := bind_ok_inv hcl
      by_cases hdef : (i != 0#u8) = true
      · simp only [hdef, ↓reduceIte] at hcl
        obtain ⟨⟨o, s3⟩, hcold, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
        cases o with
        | none =>
          obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
          obtain ⟨o1, -, hcl⟩ := bind_ok_inv hcl
          split at hcl
          · obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsel
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsel
        | some p =>
          rcases p with ⟨ridx, len'⟩
          obtain ⟨hopt, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          have hlen_eq : len' = len := Option.some.inj hopt
          obtain rfl := Prepared.Row.inj hsel.symm
          unfold Tcp.choose_rows_cold at hcold
          obtain ⟨count, _, hcold⟩ := bind_ok_inv hcold
          obtain ⟨at0, _, hcold⟩ := bind_ok_inv hcold
          exact (choose_rows_cold_loop_plan_source mem hRows count.val s2 s3 eff count at0 0#usize at_ len'
            (Nat.sub_le _ _) hcold hpos).2
      · have hdef' : (i != 0#u8) = false := Bool.eq_false_iff.mpr hdef
        simp only [hdef', Bool.false_eq_true, ↓reduceIte] at hcl
        obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
        obtain ⟨o, -, hcl⟩ := bind_ok_inv hcl
        split at hcl
        · obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsel
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsel
    · simp only [howed, ite_false] at hcl
      obtain ⟨count, _, hcl⟩ := bind_ok_inv hcl
      obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
      rcases choose_len_loop0_plan_source mem hRows count.val s2 s1 now count at0 0#usize len
          (Nat.sub_le _ _) hcl hpos with hr | ⟨at1, c, hp1, hc1, src⟩
      · rw [hsel] at hr; cases hr
      · rw [hsel] at hp1; obtain rfl := Prepared.Row.inj hp1; exact ⟨c, hc1, src⟩
  · have hcond' : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hcl
    obtain ⟨count, _, hcl⟩ := bind_ok_inv hcl
    obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
    rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0] at hcl
    rcases choose_len_loop0_plan_source mem hRows count.val s s1 now count at0 0#usize len
        (Nat.sub_le _ _) hcl hpos with hr | ⟨at1, c, hp1, hc1, src⟩
    · rw [hsel] at hr; cases hr
    · rw [hsel] at hp1; obtain rfl := Prepared.Row.inj hp1; exact ⟨c, hc1, src⟩

theorem prepare_row_buf_bound {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) {row : conn.Conn Bf Rn}
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hsel : s'.prepared = Prepared.Row at_)
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hslot : SlotSome mem s' at_ row) :
    s'.built.plan.text.val = 0 ∨
      (row.send.una.val ≤ s'.built.plan.seq.val ∧
        (s'.built.plan.seq.val - row.send.una.val) + s'.built.plan.text.val ≤ row.send_buffer.len.val) := by
  by_cases hpos : 0 < s'.built.plan.text.val
  · right
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
      ok (some hd, s') at hprep
    unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep
    obtain ⟨⟨o, self1⟩, hcl, hprep⟩ := bind_ok_inv hprep
    simp only [uncurry_apply_pair] at hprep
    cases o with
    | none => cases (Prod.mk.inj (ok_inj hprep)).1
    | some len =>
      cases hsp : self1.prepared with
      | Nothing => simp only [hsp] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
      | Reset =>
        simp only [hsp] at hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
        rw [hsel] at hsp; cases hsp
      | Row at1 =>
        simp only [hsp] at hprep
        obtain ⟨o1, ho1, hprep⟩ := bind_ok_inv hprep
        cases o1 with
        | none => cases (Prod.mk.inj (ok_inj hprep)).1
        | some r0 =>
          obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
          obtain ⟨⟨b, _⟩, hb, hprep⟩ := bind_ok_inv hprep
          have hb_eq : b = self1.built := by
            split at hb
            · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
              exact (Prod.mk.inj (ok_inj hb)).1.symm
            · exact (Prod.mk.inj (ok_inj hb)).1.symm
          obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
          have hbuilt_eq : ({ self1 with built := b } : Tcp M Bf Rn Rw Ow).built = self1.built := hb_eq
          have hrows_eq : ({ self1 with built := b } : Tcp M Bf Rn Rw Ow).rows = self1.rows := rfl
          simp only [hsp] at hsel
          have hat_eq : at1 = at_ := Prepared.Row.inj hsel
          rw [← hat_eq] at hslot
          rw [hbuilt_eq] at hpos ⊢
          obtain ⟨c, hc, source, hs_snd, hs_buf, hs_sack, hs_st, hs_res, hplan⟩ :=
            choose_len_plan_source mem laws.rows s self1 now len at1 hcl hsp hpos
          have ⟨_, _, _, hslot_r⟩ := hslot
          rw [hrows_eq, hslot_r] at hc
          have hc_eq : c = row := Option.some.inj (ok_inj hc.symm)
          rw [hc_eq] at hs_snd hs_buf hs_sack hs_st hs_res
          obtain ⟨_, _, hRows', _, _⟩ := hRel'.witness
          have hft : HasFourTuple row.incarnation.state := by
            by_contra hno
            have hcl_or_li : row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen := by
              cases hcs : row.incarnation.state <;> simp [HasFourTuple, hcs] at hno ⊢
            have hs_cl : source.incarnation.state = .Closed ∨ source.incarnation.state = .Listen := by
              rw [hs_st]; exact hcl_or_li
            unfold output.Conn.plan at hplan
            rcases hs_cl with h1 | h1 <;> simp only [h1] at hplan <;>
              obtain ⟨o0, ho0, hplan⟩ := bind_ok_inv hplan <;>
              unfold output.segment_or_nothing at hplan <;>
              (cases o0 with
               | none => cases ok_inj hplan
               | some p0 =>
                 have hp_eq := output.Planned.Segment.inj (ok_inj hplan)
                 have hq := (TcpLayerTopTimersBurstSent.plan_ack_quiet _ _ _ _ source p0 ho0).1
                 rw [hp_eq] at hq
                 rw [hq] at hpos; exact Nat.lt_irrefl 0 hpos)
          have hwf := (hRows'.slot_wf at1 row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          have huna_next : source.incarnation.state ≠ .SynSent ∧ source.incarnation.state ≠ .SynReceived →
              source.incarnation.send.una.val ≤ source.incarnation.send.next.val := by
            rw [hs_st, hs_snd]; exact fun _ => hwf.2.2.1
          have hnext_max : source.incarnation.send.next.val ≤ source.incarnation.send.max.val := by
            rw [hs_snd]; exact hwf.2.2.2.1
          have huna_max : source.incarnation.send.una.val ≤ source.incarnation.send.max.val := by
            rw [hs_snd]; exact le_trans hwf.2.2.1 hwf.2.2.2.1
          have hres := plan_text_le_unsent _ _ _ _ source self1.built.plan hpos huna_next hnext_max huna_max
            hplan
          rw [hs_snd, hs_buf] at hres
          exact hres
  · left; omega

private theorem plan_row_syn_no_syn_ack {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row3 : conn.Conn B E) (key : Array U8 32#usize)
    (built b5 : output.Built) (now : U64) (res : U8)
    (hres : res = 1#u8)
    (hss : row.incarnation.state = .SynSent)
    (hplan : plan_row bR bM eR eM row key built now = ok (res, row3, b5)) :
    ¬ ((b5.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (b5.plan.flags &&& arrive.SYN) ≠ 0#u8) := by
  intro ⟨hack_f, hsyn_f⟩
  have hres0 : res ≠ 0#u8 := by rw [hres]; decide
  have hres2 : res ≠ PLAN_AGAIN := by rw [hres]; simp [PLAN_AGAIN]
  unfold plan_row at hplan
  obtain ⟨syn, hsyn_call, hplan⟩ := bind_ok_inv hplan
  obtain ⟨selected, hsel_call, hplan⟩ := bind_ok_inv hplan
  have hst_sel : selected.incarnation.state = .SynSent := by
    cases syn
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsel_call
      rw [← ok_inj hsel_call]; exact hss
    · simp only [↓reduceIte] at hsel_call
      obtain ⟨_, _, seated, hseat, _, _, _, _, _, hseat_eq⟩ :=
        TcpLayerTopTimersEmitRow.seat_syn_iss_spec bR bM eR eM row key now
      rw [← ok_inj (hseat.symm.trans hsel_call), hseat_eq]; exact hss
  obtain ⟨p, hp, hplan⟩ := bind_ok_inv hplan
  have hplan_syn_ack : ∀ (c : conn.Conn B E) (pl : output.Plan),
      c.incarnation.state = .SynSent →
      output.Conn.plan bR bM eR eM c = ok (.Segment pl) →
      (pl.flags &&& arrive.ACK) ≠ 0#u8 → (pl.flags &&& arrive.SYN) ≠ 0#u8 → False := by
    intro c pl hcst hpc hfa hfs
    unfold output.Conn.plan at hpc
    simp only [hcst] at hpc
    obtain ⟨o, ho, hpc⟩ := bind_ok_inv hpc
    unfold output.segment_or_nothing at hpc
    cases o with
    | none => cases ok_inj hpc
    | some pl0 =>
      obtain rfl := output.Planned.Segment.inj (ok_inj hpc)
      unfold output.Conn.plan_syn at ho
      split at ho
      · obtain rfl := Option.some.inj (ok_inj ho)
        have hzero : (arrive.SYN &&& arrive.ACK) = 0#u8 := by unfold arrive.SYN arrive.ACK; decide
        exact hfa hzero
      · have hq := TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c pl0 ho
        have hzero : (pl0.flags &&& arrive.SYN) = 0#u8 := by
          have hq_flags : (pl0.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := hq.2
          apply UScalar.eq_of_val_eq
          have h1 := congrArg UScalar.val hq_flags
          have h1' : (pl0.flags.val &&& (2 ||| 1)) = 0 := by
            simpa [arrive.SYN, arrive.FIN, UScalar.val_and] using h1
          simp only [arrive.SYN, UScalar.val_and]
          change (pl0.flags.val &&& 2) = 0
          calc pl0.flags.val &&& 2
              = pl0.flags.val &&& ((2 ||| 1) &&& 2) := rfl
            _ = (pl0.flags.val &&& (2 ||| 1)) &&& 2 := (Nat.and_assoc _ _ _).symm
            _ = 0 &&& 2 := by rw [h1']
            _ = 0 := rfl
        exact hfs hzero
  cases p with
  | Nothing => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact hres0 rfl
  | Held =>
    obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact hres0 rfl
  | Segment pl =>
    dsimp only at hplan
    have hfin_eq : ∀ (r_out : conn.Conn B E) (pl0 : output.Plan),
        (do
          let i_now ← if now > r_out.now then ok now else ok r_out.now
          let o ← output.Conn.build bR bM eR eM { r_out with now := i_now } pl0
          match o with
          | none => ok (0#u8, { r_out with now := i_now }, built)
          | some out => ok (1#u8, { r_out with now := i_now }, out)) = ok (res, row3, b5) →
        b5.plan = pl0 := by
      intro r_out pl0 hrun
      obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
      obtain ⟨o, ho, hrun⟩ := bind_ok_inv hrun
      cases o with
      | none => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hrun); exact (hres0 rfl).elim
      | some b5 =>
        obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj hrun)
        exact TcpLayerSegmentOut.build_facts bR bM eR eM _ pl0 b5 ho
    have hcb : ∀ (r_in : conn.Conn B E),
        (if pl.seq < r_in.incarnation.send.max then do
          let i2 ← lift (arrive.SYN ||| arrive.FIN)
          let i3 ← lift (pl.flags &&& i2)
          if (pl.text > 0#u64) || (i3 != 0#u8) then do
            let (b2, row2) ← arrive.Conn.check_retrans_r1_r2 bR bM eR eM r_in now
            if b2 then do
              let i4 ← if now > row2.now then ok now else ok row2.now
              let o ← output.Conn.build bR bM eR eM { row2 with now := i4 } pl
              match o with
              | none => ok (0#u8, { row2 with now := i4 }, built)
              | some b3 => ok (1#u8, { row2 with now := i4 }, b3)
            else do
              let b3 ← seq.reached row2.incarnation.timers.persist now
              let t ← if b3 then conn.Timers.settle { row2.incarnation.timers with persist := seq.FAR } else ok row2.incarnation.timers
              let o ← output.Conn.plan_ack bR bM eR eM { row2 with incarnation := { row2.incarnation with timers := t } }
              match o with
              | none => ok (0#u8, { row2 with incarnation := { row2.incarnation with timers := t }, owes := false }, built)
              | some ack => do
                let i4 ← if now > row2.now then ok now else ok row2.now
                let o1 ← output.Conn.build bR bM eR eM { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 } ack
                match o1 with
                | none => ok (0#u8, { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 }, built)
                | some b4 => ok (1#u8, { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 }, b4)
          else do
            let i4 ← if now > r_in.now then ok now else ok r_in.now
            let o ← output.Conn.build bR bM eR eM { r_in with now := i4 } pl
            match o with
            | none => ok (0#u8, { r_in with now := i4 }, built)
            | some b3 => ok (1#u8, { r_in with now := i4 }, b3)
        else do
          let i4 ← if now > r_in.now then ok now else ok r_in.now
          let o ← output.Conn.build bR bM eR eM { r_in with now := i4 } pl
          match o with
          | none => ok (0#u8, { r_in with now := i4 }, built)
          | some b3 => ok (1#u8, { r_in with now := i4 }, b3)) = ok (res, row3, b5) →
        False := by
      intro r_in hcb0
      split at hcb0
      · simp only [lift, bind_ok] at hcb0
        split at hcb0
        · obtain ⟨⟨allow, row2⟩, _, hcb1⟩ := bind_ok_inv hcb0; simp only [uncurry_apply_pair] at hcb1
          cases allow with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcb1
            obtain ⟨_, _, hcb2⟩ := bind_ok_inv hcb1
            obtain ⟨t, _, hcb3⟩ := bind_ok_inv hcb2
            obtain ⟨ack, hack, hcb4⟩ := bind_ok_inv hcb3
            cases ack with
            | none => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hcb4); exact hres0 rfl
            | some apl =>
              dsimp only at hcb4
              have hpeq := hfin_eq { row2 with incarnation := { row2.incarnation with timers := t } } apl hcb4
              rw [hpeq] at hsyn_f
              have hq := (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ apl hack).2
              have hzero : (apl.flags &&& arrive.SYN) = 0#u8 := by
                apply UScalar.eq_of_val_eq
                have h1 := congrArg UScalar.val hq
                have h1' : (apl.flags.val &&& (2 ||| 1)) = 0 := by
                  simpa [arrive.SYN, arrive.FIN, UScalar.val_and] using h1
                simp only [arrive.SYN, UScalar.val_and]
                change (apl.flags.val &&& 2) = 0
                calc apl.flags.val &&& 2
                    = apl.flags.val &&& ((2 ||| 1) &&& 2) := rfl
                  _ = (apl.flags.val &&& (2 ||| 1)) &&& 2 := (Nat.and_assoc _ _ _).symm
                  _ = 0 &&& 2 := by rw [h1']
                  _ = 0 := rfl
              exact hsyn_f hzero
          | true =>
            simp only [↓reduceIte] at hcb1
            have hpeq := hfin_eq row2 pl hcb1
            rw [hpeq] at hack_f hsyn_f
            exact hplan_syn_ack selected pl hst_sel hp hack_f hsyn_f
        · have hpeq := hfin_eq r_in pl hcb0
          rw [hpeq] at hack_f hsyn_f
          exact hplan_syn_ack selected pl hst_sel hp hack_f hsyn_f
      · have hpeq := hfin_eq r_in pl hcb0
        rw [hpeq] at hack_f hsyn_f
        exact hplan_syn_ack selected pl hst_sel hp hack_f hsyn_f
    by_cases htxt : pl.text > 0#u64
    · rw [if_true' htxt] at hplan
      obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
      obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
      split at hplan
      · obtain ⟨⟨b1, row2⟩, _, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hplan
          obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact hres2 rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hplan
          exact hcb row2 hplan
      · exact hcb selected hplan
    · rw [if_false' htxt] at hplan
      exact hcb selected hplan

private theorem prepare_syn_no_syn_ack {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hsel : s'.prepared = Prepared.Row at_)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row))
    (hss : row.incarnation.state = .SynSent) :
    ¬ ((s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (s'.built.plan.flags &&& arrive.SYN) ≠ 0#u8) := by
  have htail : ∀ (ridx : Usize) (sx s1 : Tcp M Bf Rn Rw Ow) (r0 : conn.Conn Bf Rn)
      (back : Option (conn.Conn Bf Rn) → Rw) (len : Usize) (eff0 : U64),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut sx.rows ridx = ok (some r0, back) →
      (if r0.owes then do
          let (r, b) ← match r0.reset with
            | conn.Reset.None => ok (conn.Reset.None, true)
            | conn.Reset.Owed _ _ _ _ _ _ _ => ok (r0.reset, false)
          if b then do
            let (i, eff1) ← if eff0 > sx.clock then ok (eff0, eff0) else ok (sx.clock, sx.clock)
            let (planned, row3, b3) ←
              plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                { r0 with reset := r } sx.key sx.built eff1
            let (b4, row4, planned1) ←
              if planned = PLAN_AGAIN then do
                let (planned2, row5, b5) ←
                  plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst
                    row3 sx.key b3 eff1
                ok (b5, row5, planned2)
              else ok (b3, row3, planned)
            if planned1 != 1#u8 then
              let t1 := back (some row4)
              ok (none, { sx with rows := t1, built := b4, clock := i })
            else do
              let i1 ← output.Built.length b4
              let t1 := back (some row4)
              ok (some i1, { sx with rows := t1, prepared := Prepared.Row ridx, built := b4, clock := i })
          else do
            let t1 := back (some { r0 with reset := r })
            Tcp.offer_reset mem { sx with rows := t1 } ridx eff0
        else do
          let t1 := back (some r0)
          ok (none, { sx with rows := t1 })) = ok (some len, s1) →
      s1.prepared = Prepared.Row ridx →
      ∀ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) →
      c.incarnation.state = .SynSent →
      ¬ ((s1.built.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (s1.built.plan.flags &&& arrive.SYN) ≠ 0#u8) := by
    intro ridx sx s1 r0 back len eff0 hmut h hp1 c hc hcs
    split at h
    · obtain ⟨⟨r, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, _, hpr, _⟩ :=
          TcpLayerTopTimersProgress.offer_reset_facts mem hRows { sx with rows := back (some { r0 with reset := r }) }
            s1 ridx eff0 (some len) h
        rw [hp1] at hpr; cases hpr len rfl
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨_, eff1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain ⟨⟨planned, row3, b3⟩, hpl1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain ⟨⟨b4, row4, planned1⟩, hpl2, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        by_cases hne : (planned1 != 1#u8) = true
        · simp only [hne, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1
        · have hp1_eq : planned1 = 1#u8 := by by_contra h1; exact hne (bne_iff_ne.mpr h1)
          have hne' : (planned1 != 1#u8) = false := Bool.eq_false_iff.mpr hne
          simp only [hne', Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain ⟨_, hread⟩ := hRows.2.1 sx.rows ridx r0 back hmut row4
          have hrc : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row4)) ridx = ok (some row4) := by
            rw [hread ridx]; simp
          rw [hrc] at hc; obtain rfl := Option.some.inj (ok_inj hc)
          have hst_from : ∀ (a b : conn.Conn Bf Rn) res_in b_in b_out,
              res_in ≠ 0#u8 →
              plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst a sx.key b_in eff1 = ok (res_in, b, b_out) →
              b.incarnation.state = .SynSent → a.incarnation.state = .SynSent := by
            intro a b res_in b_in b_out hnonzero hpr hbs
            unfold plan_row at hpr
            obtain ⟨syn, _, hpr⟩ := bind_ok_inv hpr
            obtain ⟨sel, hsel_r, hpr⟩ := bind_ok_inv hpr
            have hsel_st : sel.incarnation.state = a.incarnation.state := by
              cases syn
              · simp only [Bool.false_eq_true, ↓reduceIte] at hsel_r; rw [← ok_inj hsel_r]
              · simp only [↓reduceIte] at hsel_r
                obtain ⟨_, _, seated, hseat, _, _, _, _, _, hseat_eq⟩ :=
                  TcpLayerTopTimersEmitRow.seat_syn_iss_spec _ _ _ _ a sx.key eff1
                rw [← ok_inj (hseat.symm.trans hsel_r), hseat_eq]
            obtain ⟨p, _, hpr⟩ := bind_ok_inv hpr
            cases p with
            | Nothing => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hpr); exact absurd rfl hnonzero
            | Held =>
              obtain ⟨_, _, hpr⟩ := bind_ok_inv hpr
              obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hpr); exact absurd rfl hnonzero
            | Segment pl =>
              dsimp only at hpr
              have hf : ∀ (r_out : conn.Conn Bf Rn),
                  r_out.incarnation.state = a.incarnation.state →
                  (do
                    let i_now ← if eff1 > r_out.now then ok eff1 else ok r_out.now
                    let o ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst { r_out with now := i_now } pl
                    match o with
                    | none => ok (0#u8, { r_out with now := i_now }, b_in)
                    | some out => ok (1#u8, { r_out with now := i_now }, out)) = ok (res_in, b, b_out) →
                  a.incarnation.state = .SynSent := by
                intro r_out hre hrun
                obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
                obtain ⟨o, _, hrun⟩ := bind_ok_inv hrun
                cases o <;>
                  (obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hrun); rw [← hre]; exact hbs)
              have hcb : ∀ (r_in : conn.Conn Bf Rn),
                  r_in.incarnation.state = a.incarnation.state →
                  (if pl.seq < r_in.incarnation.send.max then do
                    let i2 ← lift (arrive.SYN ||| arrive.FIN)
                    let i3 ← lift (pl.flags &&& i2)
                    if (pl.text > 0#u64) || (i3 != 0#u8) then do
                      let (b2, row2) ← arrive.Conn.check_retrans_r1_r2 mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst r_in eff1
                      if b2 then do
                        let i4 ← if eff1 > row2.now then ok eff1 else ok row2.now
                        let o ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                          mem.coreconvertAsMutSelf_BufferSliceU8Inst
                          mem.coreconvertAsRefSelf_RunsSliceRunInst
                          mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with now := i4 } pl
                        match o with
                        | none => ok (0#u8, { row2 with now := i4 }, b_in)
                        | some b3 => ok (1#u8, { row2 with now := i4 }, b3)
                      else do
                        let b3 ← seq.reached row2.incarnation.timers.persist eff1
                        let t ← if b3 then conn.Timers.settle { row2.incarnation.timers with persist := seq.FAR } else ok row2.incarnation.timers
                        let o ← output.Conn.plan_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
                          mem.coreconvertAsMutSelf_BufferSliceU8Inst
                          mem.coreconvertAsRefSelf_RunsSliceRunInst
                          mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with incarnation := { row2.incarnation with timers := t } }
                        match o with
                        | none => ok (0#u8, { row2 with incarnation := { row2.incarnation with timers := t }, owes := false }, b_in)
                        | some ack => do
                          let i4 ← if eff1 > row2.now then ok eff1 else ok row2.now
                          let o1 ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                            mem.coreconvertAsMutSelf_BufferSliceU8Inst
                            mem.coreconvertAsRefSelf_RunsSliceRunInst
                            mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 } ack
                          match o1 with
                          | none => ok (0#u8, { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 }, b_in)
                          | some b4 => ok (1#u8, { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 }, b4)
                    else do
                      let i4 ← if eff1 > r_in.now then ok eff1 else ok r_in.now
                      let o ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst { r_in with now := i4 } pl
                      match o with
                      | none => ok (0#u8, { r_in with now := i4 }, b_in)
                      | some b3 => ok (1#u8, { r_in with now := i4 }, b3)
                  else do
                    let i4 ← if eff1 > r_in.now then ok eff1 else ok r_in.now
                    let o ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst { r_in with now := i4 } pl
                    match o with
                    | none => ok (0#u8, { r_in with now := i4 }, b_in)
                    | some b3 => ok (1#u8, { r_in with now := i4 }, b3)) = ok (res_in, b, b_out) →
                  a.incarnation.state = .SynSent := by
                intro r_in hri hcb
                split at hcb
                · simp only [lift, bind_ok] at hcb
                  split at hcb
                  · obtain ⟨⟨al, r2⟩, hcr, hcb⟩ := bind_ok_inv hcb; simp only [uncurry_apply_pair] at hcb
                    obtain ⟨_, _, hcr', hdn, hda⟩ :=
                      TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst r_in eff1
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans hcr'))
                    cases al with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hcb
                      obtain ⟨_, _, hcb⟩ := bind_ok_inv hcb
                      obtain ⟨_, _, hcb⟩ := bind_ok_inv hcb
                      obtain ⟨ack, _, hcb⟩ := bind_ok_inv hcb
                      have hr2_st : r2.incarnation.state = a.incarnation.state := by
                        rw [(hdn rfl).2]; exact hri
                      cases ack with
                      | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hcb); rw [← hr2_st]; exact hbs
                      | some apl =>
                        obtain ⟨_, _, hcb⟩ := bind_ok_inv hcb
                        obtain ⟨o, _, hcb⟩ := bind_ok_inv hcb
                        cases o <;>
                          (obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hcb); rw [← hr2_st]; exact hbs)
                    | true =>
                      simp only [↓reduceIte] at hcb
                      rw [(hda rfl).1] at hcb
                      exact hf r_in hri hcb
                  · exact hf r_in hri hcb
                · exact hf r_in hri hcb
              by_cases hpt : pl.text > 0#u64
              · rw [if_true' hpt] at hpr
                obtain ⟨_, _, hpr⟩ := bind_ok_inv hpr
                obtain ⟨_, _, hpr⟩ := bind_ok_inv hpr
                split at hpr
                · obtain ⟨⟨b1, row2⟩, hrst, hpr⟩ := bind_ok_inv hpr; simp only [uncurry_apply_pair] at hpr
                  have hr2_st : row2.incarnation.state = a.incarnation.state := by
                    unfold output.Conn.restart_after_idle at hrst
                    obtain ⟨_, _, hrst⟩ := bind_ok_inv hrst
                    obtain ⟨_, _, hrst⟩ := bind_ok_inv hrst
                    obtain ⟨⟨_, _⟩, _, hrst⟩ := bind_ok_inv hrst; simp only [uncurry_apply_pair] at hrst
                    rw [← (Prod.mk.inj (ok_inj hrst)).2, hsel_st]
                  cases b1 with
                  | true =>
                    simp only [↓reduceIte] at hpr
                    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hpr); rw [← hr2_st]; exact hbs
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hpr
                    exact hcb row2 hr2_st hpr
                · exact hcb sel hsel_st hpr
              · rw [if_false' hpt] at hpr
                exact hcb sel hsel_st hpr
          split at hpl2
          · obtain ⟨⟨planned2, row5, b5⟩, hpl2_r, heq2⟩ := bind_ok_inv hpl2
            obtain ⟨hb4_eq, hp_eq⟩ := Prod.mk.inj (ok_inj heq2)
            obtain ⟨hr4_eq, hpl1_eq⟩ := Prod.mk.inj hp_eq
            rw [← hpl1_eq] at hp1_eq
            rw [← hr4_eq] at hcs
            rw [← hb4_eq]
            exact plan_row_syn_no_syn_ack _ _ _ _ row3 row5 sx.key b3 b5 eff1 planned2 hp1_eq
              (hst_from row3 row5 _ _ _ (by rw [hp1_eq]; decide) hpl2_r hcs) hpl2_r
          · obtain ⟨hb4_eq, hp_eq⟩ := Prod.mk.inj (ok_inj hpl2)
            obtain ⟨hr4_eq, hpl1_eq⟩ := Prod.mk.inj hp_eq
            rw [← hpl1_eq] at hp1_eq
            rw [← hr4_eq] at hcs
            rw [← hb4_eq]
            exact plan_row_syn_no_syn_ack _ _ _ _ { r0 with reset := r } row3 sx.key sx.built b3 eff1 planned hp1_eq
              (hst_from { r0 with reset := r } row3 _ _ _ (by rw [hp1_eq]; decide) hpl1 hcs) hpl1
    · cases (Prod.mk.inj (ok_inj h)).1
  have hoffer : ∀ (sx s1 : Tcp M Bf Rn Rw Ow) (ridx len : Usize) (eff0 : U64),
      Tcp.offer mem sx ridx eff0 = ok (some len, s1) →
      s1.prepared = Prepared.Row ridx →
      ∀ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) →
      c.incarnation.state = .SynSent →
      ¬ ((s1.built.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (s1.built.plan.flags &&& arrive.SYN) ≠ 0#u8) := by
    intro sx s1 ridx len eff0 ho hp1 c hc hcs
    unfold Tcp.offer at ho
    simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at ho
    obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 sx.rows ridx
    rw [hmut0, bind_ok] at ho; simp only [uncurry_apply_pair] at ho
    cases o0 with
    | none => cases (Prod.mk.inj (ok_inj ho)).1
    | some r0 =>
      by_cases hwf : TcpLayerTier1.offerWakeActive r0 = true
      · simp only [hwf, ↓reduceIte] at ho
        obtain ⟨eff, _, ho⟩ := bind_ok_inv ho
        by_cases hle : r0.timers.wake <= eff
        · simp only [hle, ↓reduceIte] at ho
          unfold Tcp.offer_after_tick at ho
          obtain ⟨o1, back1, _, hmut1⟩ := hRows.1 ({ sx with rows := back0 (some r0) }).rows ridx
          rw [hmut1, bind_ok] at ho; simp only [uncurry_apply_pair] at ho
          cases o1 with
          | none => cases (Prod.mk.inj (ok_inj ho)).1
          | some _ =>
            obtain ⟨⟨⟨_, _, _⟩, r1⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨self1, _, ho⟩ := bind_ok_inv ho
            obtain ⟨o2, back2, _, hmut2⟩ := hRows.1 self1.rows ridx
            rw [hmut2, bind_ok] at ho; simp only [uncurry_apply_pair] at ho
            cases o2 with
            | none => cases (Prod.mk.inj (ok_inj ho)).1
            | some r2 => exact htail ridx self1 s1 r2 back2 len eff0 hmut2 ho hp1 c hc hcs
        · simp only [hle, Bool.false_eq_true, ↓reduceIte] at ho
          exact htail ridx sx s1 r0 back0 len eff0 hmut0 ho hp1 c hc hcs
      · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at ho
        exact htail ridx sx s1 r0 back0 len eff0 hmut0 ho hp1 c hc hcs
  have hcold : ∀ (fuel : Nat) (sx s1 : Tcp M Bf Rn Rw Ow) (eff : U64) (count r0 seen ridx len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_rows_cold_loop mem sx eff count r0 seen = ok (some (ridx, len), s1) →
      ∀ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) →
      c.incarnation.state = .SynSent →
      ¬ ((s1.built.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (s1.built.plan.flags &&& arrive.SYN) ≠ 0#u8) := by
    intro fuel
    induction fuel with
    | zero =>
      intro sx s1 eff count r0 seen ridx len _ hloop
      rw [Tcp.choose_rows_cold_loop] at hloop
      have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
      simp only [hge, ↓reduceIte] at hloop; cases (Prod.mk.inj (ok_inj hloop)).1
    | succ fuel ih =>
      intro sx s1 eff count r0 seen ridx len hfuel hloop c hc hcs
      rw [Tcp.choose_rows_cold_loop] at hloop
      by_cases hlt : seen.val < count.val
      · have hlt' : seen < count := hlt
        simp only [hlt', ↓reduceIte] at hloop
        obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
        cases o0 with
        | none =>
          obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
          have hseen1v : seen1.val = seen.val + 1 := TcpLayerScoreboard.add_ok seen 1#usize seen1 hseen1
          obtain ⟨at1, _, hloop⟩ := bind_ok_inv hloop
          split at hloop
          · exact ih s2 s1 eff count 0#usize seen1 ridx len (by omega) hloop c hc hcs
          · exact ih s2 s1 eff count at1 seen1 ridx len (by omega) hloop c hc hcs
        | some len0 =>
          cases hp2 : s2.prepared with
          | Nothing | Reset => simp only [hp2] at hloop; cases (Prod.mk.inj (ok_inj hloop)).1
          | Row j =>
            simp only [hp2] at hloop
            obtain ⟨hpeq, rfl⟩ := Prod.mk.inj (ok_inj hloop)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpeq)
            obtain ⟨_, _, hs2⟩ := TcpLayerTopTimersProgress.offer_some_facts mem hRows sx s2 r0 eff len0 hoff
            rcases hs2 with hr | ⟨hrow_eq, _⟩
            · rw [hp2] at hr; cases hr
            · rw [hp2] at hrow_eq; obtain rfl := Prepared.Row.inj hrow_eq
              exact hoffer sx s2 j len0 eff hoff hp2 c hc hcs
      · have hge : ¬ (seen < count) := hlt
        simp only [hge, ↓reduceIte] at hloop; cases (Prod.mk.inj (ok_inj hloop)).1
  have hloop0 : ∀ (fuel : Nat) (sx s1 : Tcp M Bf Rn Rw Ow) (count r0 seen len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop0 mem sx now count r0 seen = ok (some len, s1) →
      s1.prepared = Prepared.Row at_ →
      ∀ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) →
      c.incarnation.state = .SynSent →
      ¬ ((s1.built.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (s1.built.plan.flags &&& arrive.SYN) ≠ 0#u8) := by
    intro fuel
    induction fuel with
    | zero =>
      intro sx s1 count r0 seen len _ hloop
      rw [Tcp.choose_len_loop0] at hloop
      have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
      simp only [hge, ↓reduceIte] at hloop; cases (Prod.mk.inj (ok_inj hloop)).1
    | succ fuel ih =>
      intro sx s1 count r0 seen len hfuel hloop hp1 c hc hcs
      rw [Tcp.choose_len_loop0] at hloop
      by_cases hlt : seen.val < count.val
      · have hlt' : seen < count := hlt
        simp only [hlt', ↓reduceIte] at hloop
        obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
        cases o0 with
        | some len0 =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          obtain ⟨_, _, hs2⟩ := TcpLayerTopTimersProgress.offer_some_facts mem hRows sx s2 r0 now len0 hoff
          rcases hs2 with hr | ⟨hrow_eq, _⟩
          · rw [hp1] at hr; cases hr
          · rw [hp1] at hrow_eq; obtain rfl := Prepared.Row.inj hrow_eq
            exact hoffer sx s2 at_ len0 now hoff hp1 c hc hcs
        | none =>
          obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
          have hseen1v : seen1.val = seen.val + 1 := TcpLayerScoreboard.add_ok seen 1#usize seen1 hseen1
          obtain ⟨at1, _, hloop⟩ := bind_ok_inv hloop
          split at hloop
          · exact ih s2 s1 count 0#usize seen1 len (by omega) hloop hp1 c hc hcs
          · exact ih s2 s1 count at1 seen1 len (by omega) hloop hp1 c hc hcs
      · have hge : ¬ (seen < count) := hlt
        simp only [hge, ↓reduceIte] at hloop; cases (Prod.mk.inj (ok_inj hloop)).1
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s') at hprep
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep
  obtain ⟨⟨o, self1⟩, hcl, hprep⟩ := bind_ok_inv hprep
  simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hsp : self1.prepared with
    | Nothing => simp only [hsp] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
    | Reset =>
      simp only [hsp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      rw [hsel] at hsp; cases hsp
    | Row at1 =>
      simp only [hsp] at hprep
      obtain ⟨o1, _, hprep⟩ := bind_ok_inv hprep
      cases o1 with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some r0 =>
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨⟨b, _⟩, hb, hprep⟩ := bind_ok_inv hprep
        have hb_eq : b = self1.built := by
          split at hb
          · obtain ⟨_, _, hb⟩ := bind_ok_inv hb; exact (Prod.mk.inj (ok_inj hb)).1.symm
          · exact (Prod.mk.inj (ok_inj hb)).1.symm
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
        have hs'_built : ({ self1 with built := b } : Tcp M Bf Rn Rw Ow).built = self1.built := hb_eq
        have hs'_rows : ({ self1 with built := b } : Tcp M Bf Rn Rw Ow).rows = self1.rows := rfl
        simp only [hsp] at hsel
        obtain rfl := Prepared.Row.inj hsel.symm
        rw [hs'_built]
        rw [hs'_rows] at hrow
        unfold Tcp.choose_len at hcl
        by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
        · simp only [hcond, ↓reduceIte] at hcl
          obtain ⟨⟨eff, _⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
          obtain ⟨s2, _, hcl⟩ := bind_ok_inv hcl
          by_cases howed : s2.owed_len > 0#usize
          · simp only [howed, ite_true] at hcl
            obtain ⟨i, -, hcl⟩ := bind_ok_inv hcl
            by_cases hdef : (i != 0#u8) = true
            · simp only [hdef, ↓reduceIte] at hcl
              obtain ⟨⟨oc, s3⟩, hcold_c, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
              cases oc with
              | none =>
                obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
                obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
                split at hcl
                · obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsp
                · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsp
              | some p =>
                rcases p with ⟨ridx, len'⟩
                obtain ⟨hopt, rfl⟩ := Prod.mk.inj (ok_inj hcl)
                have hlen_eq : len' = len := Option.some.inj hopt
                obtain rfl := Prepared.Row.inj hsp.symm
                unfold Tcp.choose_rows_cold at hcold_c
                obtain ⟨count, _, hcold_c⟩ := bind_ok_inv hcold_c
                obtain ⟨at0, _, hcold_c⟩ := bind_ok_inv hcold_c
                exact hcold count.val s2 s3 eff count at0 0#usize at_ len' (Nat.sub_le _ _) hcold_c row hrow hss
            · have hdef' : (i != 0#u8) = false := Bool.eq_false_iff.mpr hdef
              simp only [hdef', Bool.false_eq_true, ↓reduceIte] at hcl
              obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
              obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
              split at hcl
              · obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
                obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsp
              · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsp
          · simp only [howed, ite_false] at hcl
            obtain ⟨count, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
            exact hloop0 count.val s2 self1 count at0 0#usize len (Nat.sub_le _ _) hcl hsp row hrow hss
        · have hcond' : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := Bool.eq_false_iff.mpr hcond
          simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hcl
          obtain ⟨count, _, hcl⟩ := bind_ok_inv hcl
          obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
          rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0] at hcl
          exact hloop0 count.val s self1 count at0 0#usize len (Nat.sub_le _ _) hcl hsp row hrow hss

private theorem unsent_row_written {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hsel : s'.prepared = Prepared.Row at_)
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hz : HostLinkMtuZero s')
    (f : Nr) :
    ∃ (row after row' : conn.Conn Bf Rn) (tos : U8) (hop : Option U8)
      (out' : Slice U8) (seg : TcpProtoSpec.Segment) (endSeq : U64) (s'' : Tcp M Bf Rn Rw Ow),
      SlotSome mem s' at_ row ∧
      TcpLayerTopTimersBurstHost.PreparedRowReady
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len ∧
      tx_ip_fields
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built.plan = ok (tos, hop) ∧
      send_of_with row.ends.network hd.len tos hop = ok hd.requested ∧
      (let out0 : Slice U8 := Slice.from (List.replicate hd.len.val 0#u8)
          (by rw [List.length_replicate]; scalar_tac)
       output.Conn.write
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out0 = ok (true, out')) ∧
      out'.length = hd.len.val ∧
      TcpProtoSpec.Encodes net⟦row.ends.network⟧ seg ⟪out'.val⟫ ∧
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val ∧
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.recv.next.val) ∧
      seg.data.length = s'.built.plan.text.val ∧
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 ∧
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 ∧
      (tcpTakes mem).LayerInst.unsent s' now f = ok s'' ∧
      output.Conn.sent
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (TcpLayerTopTimersChosen.effNow s' now) = ok after ∧
      TcpLayerTopTimersRowEmit.SentCorePreserved row after ∧
      SlotSome mem s'' at_ row' ∧
      TcpLayerTopTimersBurstSent.SentCursor row s'.built.plan after endSeq ∧
      row' = unsentAfterSent after ∧
      s''.clock = TcpLayerTopTimersChosen.effNow s' now ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows ∧
      s''.owed = s'.owed ∧ s''.owed_start = s'.owed_start ∧ s''.owed_len = s'.owed_len ∧
      s''.deferred_mask = s'.deferred_mask ∧ s''.deferred_at = s'.deferred_at ∧
      s''.reports_owed = s'.reports_owed ∧ s''.advice_owed = s'.advice_owed ∧
      s''.prepared = Prepared.Nothing ∧
      (∀ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows = ok n → 0 < n.val → s''.turn.val < n.val) ∧
      s''.key = s'.key := by
  obtain ⟨row, tos, hop, hslot, hready, htx_ip, hrq, -⟩ :=
    prepare_row_origin now hd at_ hRel hprep hsel hRel'
  obtain ⟨_, _, hRows', _, _⟩ := hRel'.witness
  have hft := hready.live
  have hring := (hRows'.slot_wf at_ row hslot).2.1
  have hbuf_bound := prepare_row_buf_bound now hd at_ hprep hsel hRel' hslot
  obtain ⟨out', hwrite, hout'_len⟩ :=
    write_total_of_built hready hft hring hbuf_bound
  have hcast_text : (UScalar.cast UScalarTy.Usize s'.built.plan.text).val = s'.built.plan.text.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    rcases hbuf_bound with h0 | ⟨_, hsp⟩
    · rw [h0]; rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
    · have h1 := row.send_buffer.len.hBounds
      have h2 : UScalar.max UScalarTy.Usize < UScalar.size UScalarTy.Usize := by
        simp only [UScalar.max, UScalar.size]
        rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
      have h3 : row.send_buffer.len.val ≤ UScalar.max UScalarTy.Usize := by scalar_tac
      omega
  have hpayload_le := TcpLayerTopTimersBurstHost.prepare_row_payload_bound hRel hprep hsel
  have htxt_le : s'.built.plan.text.val ≤ 65535 := by
    have hbh := build_header_and_len _ _ _ _ row s'.built.plan s'.built
      hready.cold_tx_sound hready.tx_ok hready.built_ok
    have htot := hbh.2.1
    have hmax := hbh.2.2.1
    omega
  obtain ⟨n_slot, hn_cnt, hn_lt, hn_row⟩ := hslot
  have hslot_keep : SlotSome mem s' at_ row := ⟨n_slot, hn_cnt, hn_lt, hn_row⟩
  obtain ⟨preparedRow, ⟨_, _, _, hprep_row⟩, _, _, htext, hno_syn_ack, effective, rowClock, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ hRel hprep hsel hRel'
  have preparedEq : preparedRow = row :=
    Option.some.inj (ok_inj (hprep_row.symm.trans hn_row))
  subst preparedRow
  have sentClock : row.now = effNow s' now := rowClock.trans effective.symm
  have hwf := hRows'.slot_wf at_ row hslot_keep
  obtain ⟨hring_recv, _, _, _, _, _, hsack, _, _, _, _, _, _, _, _, hfour_wf⟩ := hwf
  obtain ⟨_, _, _, _, _, hspan, _, _, _, hrsh, _, _, hle_edge, _, _, hedge_lt,
    _, _, _, _, _, _, _, _, _, hcong, _, _, _, _, _, hmatch_w, _⟩ := hfour_wf hft
  have hsend_mss_le : ((s'.built.plan.flags &&& arrive.ACK) != 0#u8) = true →
      (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      row.agreed.send_mss.val ≤ 65535 := by
    intro hack hsyn
    have hns : row.state ≠ .SynSent := fun hss => hno_syn_ack ⟨hss, hack, hsyn⟩
    have hag := hmatch_w.agreed_sync hft hns
    cases hnet : row.ends.network <;> simp [hnet] at hag <;> omega
  obtain ⟨after, hsent, hcore⟩ := TcpLayerTopTimersRowEmit.sent_total_and_core
    _ _ _ _ (bufLaw laws) (runsLaw laws) row s'.built hd.len
    (TcpLayerTopTimersChosen.effNow s' now) hready
    (hRows'.cold_mask_sound at_ row hslot_keep) hring_recv hsack
    hspan htext hrsh hedge_lt hle_edge hcong.1 hsend_mss_le
  obtain ⟨t_ref, ht_row, ht_cnt, heq_unsent⟩ :=
    refused_chosen_row_eq_unsent_chosen mem laws.rows hz hsel hn_row (now := now)
  let s_ref : Tcp M Bf Rn Rw Ow := { s' with rows := t_ref }
  have hclk_ref : s_ref.clock = s'.clock := rfl
  have hsel_ref : s_ref.prepared = Prepared.Row at_ := hsel
  have hcnt_ref : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_ref.rows = ok n_slot := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.count t_ref = ok n_slot
    rw [ht_cnt]; exact hn_cnt
  have hn_row_ref : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_ref.rows at_ = ok (some row) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t_ref at_ = ok (some row)
    rw [ht_row]; exact hn_row
  have hslot_ref : SlotSome mem s_ref at_ row := ⟨n_slot, hcnt_ref, hn_lt, hn_row_ref⟩
  let s1 := TcpLayerTopTimersChosen.stepped s_ref now
  have hclk_s1 : s1.clock = TcpLayerTopTimersChosen.effNow s' now := TcpLayerTopTimersChosen.stepped_clock s_ref now
  have hprep_s1 : s1.prepared = Prepared.Row at_ := by
    unfold s1 TcpLayerTopTimersChosen.stepped; split <;> exact hsel_ref
  have hrows_s1 : s1.rows = t_ref := by
    unfold s1 TcpLayerTopTimersChosen.stepped; split <;> rfl
  have hbuilt_s1 : s1.built = s'.built := by
    unfold s1 TcpLayerTopTimersChosen.stepped; split <;> rfl
  obtain ⟨o_mut, back, hread_mut, hmut⟩ := laws.rows.1 s1.rows at_
  rw [hrows_s1, ht_row, hn_row] at hread_mut
  obtain rfl := ok_inj hread_mut
  let row' := unsentAfterSent after
  let t_back := back (some row')
  obtain ⟨hcnt_back, hread_back⟩ := laws.rows.2.1 s1.rows at_ row back hmut row'
  have hcnt_ok : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows = ok n_slot := hn_cnt
  have hlt_cnt : at_.val < n_slot.val := hn_lt
  have hnext_le : at_.val + 1 ≤ UScalar.max UScalarTy.Usize := by
    have h1 := n_slot.hBounds
    simp only [UScalar.max] at *
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e] at * <;> omega
  obtain ⟨next, hnext_ok, hnext_v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) hnext_le)
  have hcnt_t : mem.fictionet_corelayerRowsSelf_RowsConnInst.count t_back = ok n_slot := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back (some row')) = ok n_slot
    rw [hcnt_back, hrows_s1, ht_cnt, hcnt_ok]
  let s'' : Tcp M Bf Rn Rw Ow :=
    if next < n_slot then { s1 with rows := t_back, turn := next, prepared := Prepared.Nothing }
    else { s1 with rows := t_back, turn := 0#usize, prepared := Prepared.Nothing }
  have hunsent_chosen : Tcp.unsent_chosen mem s_ref now = ok s'' := by
    unfold Tcp.unsent_chosen
    rw [TcpLayerTopTimersChosen.step_clock_eq mem s_ref now, bind_ok]
    simp only [uncurry_apply_pair]
    rw [show TcpLayerTopTimersChosen.stepped s_ref now = s1 from rfl]
    change (match s1.prepared with | _ => _) = _
    rw [hprep_s1]
    have heff_ref : TcpLayerTopTimersChosen.effNow s_ref now = TcpLayerTopTimersChosen.effNow s' now := rfl
    simp only [hmut, bind_ok, uncurry_apply_pair, hbuilt_s1, hclk_s1, heff_ref,
      rowAtClock_result_same sentClock, hsent, hnext_ok]
    have hrow'_eta : unsentAfterSent after = row' := rfl
    have hcnt_back_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back (some row')) =
        ok n_slot := hcnt_t
    simp only [refused_after_sent_eq, hrow'_eta, hcnt_back_eq, bind_ok]
    dsimp only [s'', t_back]
    rw [hclk_s1]
    split <;> simp only [hbuilt_s1]
  have hunsent_layer : (tcpTakes mem).LayerInst.unsent s' now f = ok s'' := by
    change Tcp.refused_chosen mem s' now = ok s''
    rw [heq_unsent]
    exact hunsent_chosen
  have hclk'' : s''.clock = TcpLayerTopTimersChosen.effNow s' now := by
    dsimp only [s'']; split <;> exact hclk_s1
  obtain ⟨after3, row3, endSeq, hsent3, hslot', hcursor, hrow3_eq, -⟩ :=
    TcpLayerTopTimersBurstSent.unsent_chosen_row_initial_count mem laws.rows hslot_ref hsel_ref hready.rto_ge hunsent_chosen
  have sameRefClock : row.now = effNow s_ref now := sentClock
  rw [rowAtClock_same sameRefClock] at hsent3
  have hafter3 : after3 = after := ok_inj (hsent3.symm.trans hsent)
  subst after3
  have ⟨_, _, _, hrow3_s'⟩ := hslot'
  have hrow'_s'' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows at_ = ok (some row') := by
    have hs''_rows : s''.rows = t_back := by dsimp [s'']; split <;> rfl
    rw [hs''_rows]
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) at_ = ok (some row')
    rw [hread_back at_]; simp
  rw [hrow3_s'] at hrow'_s''
  have hrow_eq_3 : row3 = row' := Option.some.inj (ok_inj hrow'_s'')
  rw [hrow_eq_3] at hslot' hrow3_eq
  have hsz_mod : s'.built.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max := by
    have h1 : s'.built.plan.text.val < 2 ^ System.Platform.numBits := by
      have : 2 ^ 16 ≤ 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
      omega
    rw [Nat.mod_eq_of_lt h1]
    have h_u16 : 65543 ≤ Usize.max := by
      rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
    omega
  have hst_ex : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage = ok st :=
    ⟨(bufLaw laws).view row.send_buffer.storage, (bufLaw laws).as_ref row.send_buffer.storage⟩
  obtain ⟨_, s_w, _, _, hencs, hseq, hack, hfl_ack, hsyn, hfin, hdl, _⟩ :=
    TcpLayerSegmentOut.write_facts _ _ _ _ row s'.built
      (Slice.from (List.replicate hd.len.val 0#u8) (by rw [List.length_replicate]; scalar_tac))
      out' hsz_mod hready.tx_ok.1 hready.tx_ok.2 hst_ex hwrite
  have hdl' : (TcpProtoSpec.WireRoundTrip.sent net⟦row.ends.network⟧ s_w).data.length = s'.built.plan.text.val := by
    simp only [TcpProtoSpec.WireRoundTrip.sent]
    rw [hdl, Nat.mod_eq_of_lt]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
  have hs_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j := by
    intro j hj
    have hs''_rows : s''.rows = t_back := by dsimp [s'']; split <;> rfl
    rw [hs''_rows]
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = _
    rw [hread_back j, if_false' hj, hrows_s1]
    exact ht_row j
  have hs_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows := by
    have hs''_rows : s''.rows = t_back := by dsimp [s'']; split <;> rfl
    rw [hs''_rows, hcnt_t, ← hcnt_ok]
  have hrow_s'' : s''.owed = s'.owed ∧ s''.owed_start = s'.owed_start ∧ s''.owed_len = s'.owed_len ∧
      s''.deferred_mask = s'.deferred_mask ∧ s''.deferred_at = s'.deferred_at ∧
      s''.reports_owed = s'.reports_owed ∧ s''.advice_owed = s'.advice_owed ∧
      s''.prepared = Prepared.Nothing ∧
      (∀ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows = ok n → 0 < n.val → s''.turn.val < n.val) ∧
      s''.key = s'.key := by
    have h1 : s1.owed = s'.owed ∧ s1.owed_start = s'.owed_start ∧ s1.owed_len = s'.owed_len ∧
        s1.deferred_mask = s'.deferred_mask ∧ s1.deferred_at = s'.deferred_at ∧
        s1.reports_owed = s'.reports_owed ∧ s1.advice_owed = s'.advice_owed ∧
        s1.key = s'.key := by
      unfold s1 TcpLayerTopTimersChosen.stepped; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp [s'']; split
    · rename_i hlt
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, rfl,
        fun n hn hpos => by
          have hne_c : n_slot = n := ok_inj (hcnt_t.symm.trans hn)
          subst hne_c; exact hlt, h1.2.2.2.2.2.2.2⟩
    · exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, rfl,
        fun n hn hpos => hpos, h1.2.2.2.2.2.2.2⟩
  refine ⟨row, after, row', tos, hop, out', TcpProtoSpec.WireRoundTrip.sent net⟦row.ends.network⟧ s_w,
    endSeq, s'', hslot_keep, hready, htx_ip, hrq, hwrite, hout'_len, hencs, ?_, ?_, hdl', ?_, ?_,
    hunsent_layer, hsent, hcore, hslot', hcursor, hrow3_eq, hclk'', hs_other, hs_cnt,
    hrow_s''.1, hrow_s''.2.1, hrow_s''.2.2.1, hrow_s''.2.2.2.1, hrow_s''.2.2.2.2.1, hrow_s''.2.2.2.2.2.1,
    hrow_s''.2.2.2.2.2.2.1, hrow_s''.2.2.2.2.2.2.2.1, hrow_s''.2.2.2.2.2.2.2.2.1, hrow_s''.2.2.2.2.2.2.2.2.2⟩
  · simpa [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame] using hseq
  · intro ha
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame] at ha ⊢
    rw [hfl_ack] at ha
    exact hack ha
  · simpa [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, TcpProtoSpec.Flags.ofNat] using hsyn
  · simpa [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, TcpProtoSpec.Flags.ofNat] using hfin

private def SendStaticEq {B E : Type} (row x : conn.Conn B E) : Prop :=
  x.generation = row.generation ∧ x.incarnation.ends = row.incarnation.ends ∧
  x.bound = row.bound ∧ x.reports = row.reports ∧ x.reset = row.reset ∧
  x.now = row.now ∧
  x.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed ∧
  (x.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
  (HasFourTuple x.incarnation.state ↔ HasFourTuple row.incarnation.state) ∧
  (x.incarnation.state = .Closed ↔ row.incarnation.state = .Closed) ∧
  (x.incarnation.state = .Listen ↔ row.incarnation.state = .Listen)

private theorem sent_cold_static {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row x y : conn.Conn B E) (pl : output.Plan) (m0 e0 t0 : U64)
    (hx : SendStaticEq row x)
    (hsc : output.Conn.sent_cold iR iM eR eM x pl m0 e0 t0 = ok y) :
    SendStaticEq row y := by
  have htail : ∀ (x0 : conn.Conn B E), SendStaticEq row x0 →
      TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM x0 pl m0 e0 t0 = ok y →
      SendStaticEq row y := by
    intro x0 hx0 htl
    unfold TcpLayerTopTimersEmitSent.sentColdTail at htl
    simp only [lift, bind_ok] at htl
    obtain ⟨s1, hs1_tl, htl⟩ := bind_ok_inv htl
    have hs1_s : SendStaticEq row s1 := by
      split at hs1_tl
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1_tl
        obtain rfl := ok_inj hs1_tl
        repeat' split
        all_goals exact hx0
      · obtain rfl := ok_inj hs1_tl; exact hx0
    obtain ⟨⟨e, _⟩, _, htl⟩ := bind_ok_inv htl; simp only [uncurry_apply_pair] at htl
    obtain ⟨s2, hs2_tl, htl⟩ := bind_ok_inv htl
    have hs2_s : SendStaticEq row s2 := by
      split at hs2_tl
      · obtain ⟨mask, hmask, hdef⟩ :=
          TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
            { s1 with
              incarnation := { s1.incarnation with
                agreed := { s1.incarnation.agreed with ecn := e },
                ecn := { s1.incarnation.ecn with cwr_owed := false } } }
        rw [hmask] at hs2_tl
        obtain rfl := ok_inj hs2_tl
        exact ⟨hs1_s.1, hs1_s.2.1, hs1_s.2.2.1, hs1_s.2.2.2.1, hs1_s.2.2.2.2.1,
          hs1_s.2.2.2.2.2.1, hs1_s.2.2.2.2.2.2.1,
          hdef.trans hs1_s.2.2.2.2.2.2.2.1,
          hs1_s.2.2.2.2.2.2.2.2.1, hs1_s.2.2.2.2.2.2.2.2.2.1,
          hs1_s.2.2.2.2.2.2.2.2.2.2⟩
      · obtain rfl := ok_inj hs2_tl; exact hs1_s
    obtain ⟨⟨r, _⟩, _, htl⟩ := bind_ok_inv htl; simp only [uncurry_apply_pair] at htl
    obtain ⟨sc, _, htl⟩ := bind_ok_inv htl
    obtain ⟨b2, _, htl⟩ := bind_ok_inv htl
    obtain ⟨sc1, _, htl⟩ := bind_ok_inv htl
    obtain ⟨b3, _, htl⟩ := bind_ok_inv htl
    obtain ⟨i4, _, htl⟩ := bind_ok_inv htl
    obtain ⟨⟨s, b4⟩, _, htl⟩ := bind_ok_inv htl; simp only [uncurry_apply_pair] at htl
    split at htl
    · split at htl
      · obtain rfl := ok_inj htl; exact hs2_s
      · obtain rfl := ok_inj htl; exact hs2_s
    · obtain rfl := ok_inj htl; exact hs2_s
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at hsc
  dsimp only at hsc
  have hx' : ∀ sc', SendStaticEq row { x with incarnation := { x.incarnation with send_cold := sc' } } :=
    fun _ => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
      hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.1,
      hx.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2⟩
  split at hsc
  · split at hsc
    · obtain rfl := ok_inj hsc; exact hx
    · exact htail _ (hx' _) hsc
  · exact htail _ (hx' _) hsc

private theorem sent_static_tup {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row self5 : conn.Conn B E) (plan : output.Plan) (end1 now : U64) (tc5 b2 : Bool)
    (h5_s : SendStaticEq row self5)
    {tup : conn.State × Bool × conn.Idle × conn.Resend × conn.KeepAlive × U32 × U8 × Bool × U16 × U64 ×
      U64 × conn.Ends × U64 × Usize × conn.Agreed × U64 × U64 × U64 × U64 × U64 × U64 ×
      conn.Sending × conn.Receiving × congestion.Congestion × fictionet_core.rtt.Tcp ×
      fictionet_core.rtt.TcpConfig × conn.Opened × conn.Isn × U8 × conn.Answered × U64 ×
      U64 × U64 × U64 × U64 × Option fictionet_interface_datagrams.IcmpMessage ×
      conn.RetransLimits × conn.KarnRtt × conn.ChallengeLimit × conn.EcnState × conn.SendCold ×
      conn.RecvCold × conn.Cc × Bool × Option conn.RecoveryExit × conn.Settings × Bool × Bool × U64 × conn.Bound × conn.Reset ×
      U64 × conn.Reports × conn.ReopenState × assemble.Runs E × ring.Ring B × ring.Ring B ×
      assemble.Runs E × Bool}
    (htup : (if ((plan.text > 0#u64) || ((end1 != plan.seq) &&
        ((self5.incarnation.timers.retransmit = seq.FAR) ||
          (row.incarnation.send.max = self5.incarnation.send.una)))) ||
        ((((((end1 != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
        (plan.seq < row.incarnation.send.max)) && (self5.incarnation.send.window
        > 0#u64)) && (¬ self5.incarnation.ecn.timer_hold)) && b2) then do
      let rto ← conn.Conn.rto_ms iR iM eR eM self5
      let (s4, b8, i27, r9, ka1, i28, i29, b9, i30, i31, i32, e1, i33, i34, a2,
        «at», i35, i36, i37, i38, i39, s5, r10, c2, t1, tc1, o2, i40, i41,
        a3, i42, i43, i44, i45, i46, o3, rl1, kr1, cl1, es1, sc1, rc1, c3, b10, rexB,
        s6, b11, b12, i47, b13, r11, i48, r12, rs1, r13, r14, r15, r16,
        timer_changed2) ←
        if plan.text > 0#u64 then do
          let i49 ← seq.max64 self5.incarnation.send_cold.largest_flight_segment plan.text
          let i52 := self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)
          let self6 ←
            if i52 != 0#u8 then
              output.Conn.sent_cold iR iM eR eM { self5 with incarnation := { self5.incarnation with
                send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
                plan row.incarnation.send.max end1 now
            else
              ok { self5 with incarnation := { self5.incarnation with
                send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
          let (i53, b14) ←
            if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
            else ok (self6.incarnation.timers.persist, tc5)
          ok (self6.incarnation.state, self6.incarnation.ack_owed,
            self6.incarnation.idle, self6.incarnation.resend,
            self6.incarnation.keep_alive_owed, self6.incarnation.ts_recent,
            self6.incarnation.cold_mask, self6.incarnation.has_rx_ack_window,
            self6.incarnation.last_rx_ack_window, self6.incarnation.last_ack_sent,
            now, self6.incarnation.ends,
            self6.incarnation.tx_base_sum, self6.incarnation.tx_max_len,
            self6.incarnation.agreed, self6.incarnation.timers.retransmit, i53,
            self6.incarnation.timers.time_wait, self6.incarnation.timers.ack,
            self6.incarnation.timers.idle, self6.incarnation.timers.wake,
            self6.incarnation.send, self6.incarnation.recv,
            self6.incarnation.congestion, self6.incarnation.rtt,
            self6.incarnation.rtt_config, self6.incarnation.opened,
            self6.incarnation.isn, self6.incarnation.probes_unanswered,
            self6.incarnation.probe_answered, self6.incarnation.last_heard,
            self6.incarnation.keep_alive_from, self6.incarnation.outstanding_since,
            self6.incarnation.keep_alive_at, self6.incarnation.user_timeout_at,
            self6.incarnation.soft_error, self6.incarnation.retrans,
            self6.incarnation.karn, self6.incarnation.challenge,
            self6.incarnation.ecn, self6.incarnation.send_cold,
            self6.incarnation.recv_cold, self6.incarnation.cc,
            self6.incarnation.tw_at_far, self6.recovery_exit, self6.settings, self6.owes,
            self6.changed, self6.now, self6.bound, self6.reset,
            self6.generation, self6.reports, self6.reopen, self6.sacked,
            self6.send_buffer, self6.recv_buffer, self6.early, b14)
        else
          ok (self5.incarnation.state, self5.incarnation.ack_owed,
            self5.incarnation.idle, self5.incarnation.resend,
            self5.incarnation.keep_alive_owed, self5.incarnation.ts_recent,
            self5.incarnation.cold_mask, self5.incarnation.has_rx_ack_window,
            self5.incarnation.last_rx_ack_window, self5.incarnation.last_ack_sent,
            self5.incarnation.last_send, self5.incarnation.ends,
            self5.incarnation.tx_base_sum, self5.incarnation.tx_max_len,
            self5.incarnation.agreed, self5.incarnation.timers.retransmit,
            self5.incarnation.timers.persist, self5.incarnation.timers.time_wait,
            self5.incarnation.timers.ack, self5.incarnation.timers.idle,
            self5.incarnation.timers.wake, self5.incarnation.send,
            self5.incarnation.recv, self5.incarnation.congestion,
            self5.incarnation.rtt, self5.incarnation.rtt_config,
            self5.incarnation.opened, self5.incarnation.isn,
            self5.incarnation.probes_unanswered, self5.incarnation.probe_answered,
            self5.incarnation.last_heard, self5.incarnation.keep_alive_from,
            self5.incarnation.outstanding_since, self5.incarnation.keep_alive_at,
            self5.incarnation.user_timeout_at, self5.incarnation.soft_error,
            self5.incarnation.retrans, self5.incarnation.karn,
            self5.incarnation.challenge, self5.incarnation.ecn,
            self5.incarnation.send_cold, self5.incarnation.recv_cold,
            self5.incarnation.cc, self5.incarnation.tw_at_far, self5.recovery_exit, self5.settings,
            self5.owes, self5.changed, self5.now, self5.bound, self5.reset,
            self5.generation, self5.reports, self5.reopen, self5.sacked,
            self5.send_buffer, self5.recv_buffer, self5.early, tc5)
      let (i49, rl2, es2, b14) ←
        if (end1 != plan.seq) && ((self5.incarnation.timers.retransmit = seq.FAR) ||
            (row.incarnation.send.max = self5.incarnation.send.una)) then do
          let (fh, first_deferred) ←
            match rl1.first_handoff with
            | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
            | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
          let (i50, i51, fh1, b15, es3) ←
            if first_deferred then do
              let fh2 ← if end1 > row.incarnation.send.max then ok conn.FirstHandoff.None else ok fh
              ok (rl1.una_since, rl1.retransmissions, fh2, rl1.r1_advised, es1)
            else do
              let (i52, i53, b16) ←
                if («at» = seq.FAR) || es1.timer_hold then ok (now, 0#u8, false)
                else ok (rl1.una_since, rl1.retransmissions, rl1.r1_advised)
              ok (i52, i53, fh, b16, es1)
          let (es4, at1) ←
            if first_deferred then do
              let i52 ← if es3.timer_hold then ok «at» else ok (core.num.U64.saturating_add now rto)
              ok (es3, i52)
            else ok (es3, core.num.U64.saturating_add now rto)
          let (i52, b16) ←
            if ((«at» = seq.FAR) && (¬ es4.timer_hold)) || (at1 > «at») then ok (at1, true) else ok («at», timer_changed2)
          ok (i52, { rl1 with una_since := i50, retransmissions := i51, first_handoff := fh1, r1_advised := b15 },
            es4, b16)
        else do
          let (i50, b15) ←
            if (((((end1 != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
              (plan.seq < row.incarnation.send.max)) && (self5.incarnation.send.window > 0#u64)) &&
              (¬ self5.incarnation.ecn.timer_hold)) && b2
            then
              if core.num.U64.saturating_add now rto > «at»
              then ok (core.num.U64.saturating_add now rto, true)
              else ok («at», timer_changed2)
            else ok («at», timer_changed2)
          ok (i50, rl1, es1, b15)
      ok (s4, b8, i27, r9, ka1, i28, i29, b9, i30, i31, i32, e1, i33, i34, a2,
        i49, i35, i36, i37, i38, i39, s5, r10, c2, t1, tc1, o2, i40, i41, a3,
        i42, i43, i44, i45, i46, o3, rl2, kr1, cl1, es2, sc1, rc1, c3, b10, rexB, s6,
        b11, b12, i47, b13, r11, i48, r12, rs1, r13, r14, r15, r16, b14)
    else
      ok (self5.incarnation.state, self5.incarnation.ack_owed,
        self5.incarnation.idle, self5.incarnation.resend,
        self5.incarnation.keep_alive_owed, self5.incarnation.ts_recent,
        self5.incarnation.cold_mask, self5.incarnation.has_rx_ack_window,
        self5.incarnation.last_rx_ack_window, self5.incarnation.last_ack_sent,
        self5.incarnation.last_send, self5.incarnation.ends,
        self5.incarnation.tx_base_sum, self5.incarnation.tx_max_len,
        self5.incarnation.agreed, self5.incarnation.timers.retransmit,
        self5.incarnation.timers.persist, self5.incarnation.timers.time_wait,
        self5.incarnation.timers.ack, self5.incarnation.timers.idle,
        self5.incarnation.timers.wake, self5.incarnation.send,
        self5.incarnation.recv, self5.incarnation.congestion,
        self5.incarnation.rtt, self5.incarnation.rtt_config,
        self5.incarnation.opened, self5.incarnation.isn,
        self5.incarnation.probes_unanswered, self5.incarnation.probe_answered,
        self5.incarnation.last_heard, self5.incarnation.keep_alive_from,
        self5.incarnation.outstanding_since, self5.incarnation.keep_alive_at,
        self5.incarnation.user_timeout_at, self5.incarnation.soft_error,
        self5.incarnation.retrans, self5.incarnation.karn,
        self5.incarnation.challenge, self5.incarnation.ecn,
        self5.incarnation.send_cold, self5.incarnation.recv_cold,
        self5.incarnation.cc, self5.incarnation.tw_at_far, self5.recovery_exit, self5.settings,
        self5.owes, self5.changed, self5.now, self5.bound, self5.reset,
        self5.generation, self5.reports, self5.reopen, self5.sacked,
        self5.send_buffer, self5.recv_buffer, self5.early, tc5)) = ok tup) :
    ∃ (self5b : conn.Conn B E) (tc_b : Bool), SendStaticEq row self5b ∧
      tup = (self5b.incarnation.state, self5b.incarnation.ack_owed,
        self5b.incarnation.idle, self5b.incarnation.resend,
        self5b.incarnation.keep_alive_owed, self5b.incarnation.ts_recent,
        self5b.incarnation.cold_mask, self5b.incarnation.has_rx_ack_window,
        self5b.incarnation.last_rx_ack_window, self5b.incarnation.last_ack_sent,
        self5b.incarnation.last_send, self5b.incarnation.ends,
        self5b.incarnation.tx_base_sum, self5b.incarnation.tx_max_len,
        self5b.incarnation.agreed, self5b.incarnation.timers.retransmit,
        self5b.incarnation.timers.persist, self5b.incarnation.timers.time_wait,
        self5b.incarnation.timers.ack, self5b.incarnation.timers.idle,
        self5b.incarnation.timers.wake, self5b.incarnation.send,
        self5b.incarnation.recv, self5b.incarnation.congestion,
        self5b.incarnation.rtt, self5b.incarnation.rtt_config,
        self5b.incarnation.opened, self5b.incarnation.isn,
        self5b.incarnation.probes_unanswered, self5b.incarnation.probe_answered,
        self5b.incarnation.last_heard, self5b.incarnation.keep_alive_from,
        self5b.incarnation.outstanding_since, self5b.incarnation.keep_alive_at,
        self5b.incarnation.user_timeout_at, self5b.incarnation.soft_error,
        self5b.incarnation.retrans, self5b.incarnation.karn,
        self5b.incarnation.challenge, self5b.incarnation.ecn,
        self5b.incarnation.send_cold, self5b.incarnation.recv_cold,
        self5b.incarnation.cc, self5b.incarnation.tw_at_far, self5b.recovery_exit, self5b.settings,
        self5b.owes, self5b.changed, self5b.now, self5b.bound, self5b.reset,
        self5b.generation, self5b.reports, self5b.reopen, self5b.sacked,
        self5b.send_buffer, self5b.recv_buffer, self5b.early, tc_b) := by
  split at htup
  · obtain ⟨rto, _, htup⟩ := bind_ok_inv htup
    obtain ⟨tup1, htup1, htup⟩ := bind_ok_inv htup
    have hs5a : ∃ (self5a : conn.Conn B E) (tc_a : Bool), SendStaticEq row self5a ∧
        tup1 = (self5a.incarnation.state, self5a.incarnation.ack_owed,
          self5a.incarnation.idle, self5a.incarnation.resend,
          self5a.incarnation.keep_alive_owed, self5a.incarnation.ts_recent,
          self5a.incarnation.cold_mask, self5a.incarnation.has_rx_ack_window,
          self5a.incarnation.last_rx_ack_window, self5a.incarnation.last_ack_sent,
          self5a.incarnation.last_send, self5a.incarnation.ends,
          self5a.incarnation.tx_base_sum, self5a.incarnation.tx_max_len,
          self5a.incarnation.agreed, self5a.incarnation.timers.retransmit,
          self5a.incarnation.timers.persist, self5a.incarnation.timers.time_wait,
          self5a.incarnation.timers.ack, self5a.incarnation.timers.idle,
          self5a.incarnation.timers.wake, self5a.incarnation.send,
          self5a.incarnation.recv, self5a.incarnation.congestion,
          self5a.incarnation.rtt, self5a.incarnation.rtt_config,
          self5a.incarnation.opened, self5a.incarnation.isn,
          self5a.incarnation.probes_unanswered, self5a.incarnation.probe_answered,
          self5a.incarnation.last_heard, self5a.incarnation.keep_alive_from,
          self5a.incarnation.outstanding_since, self5a.incarnation.keep_alive_at,
          self5a.incarnation.user_timeout_at, self5a.incarnation.soft_error,
          self5a.incarnation.retrans, self5a.incarnation.karn,
          self5a.incarnation.challenge, self5a.incarnation.ecn,
          self5a.incarnation.send_cold, self5a.incarnation.recv_cold,
          self5a.incarnation.cc, self5a.incarnation.tw_at_far, self5a.recovery_exit, self5a.settings,
          self5a.owes, self5a.changed, self5a.now, self5a.bound, self5a.reset,
          self5a.generation, self5a.reports, self5a.reopen, self5a.sacked,
          self5a.send_buffer, self5a.recv_buffer, self5a.early, tc_a) := by
      split at htup1
      · obtain ⟨i49, _, htup1⟩ := bind_ok_inv htup1
        obtain ⟨self6a, hs6a, htup1⟩ := bind_ok_inv htup1
        have h6a_s : SendStaticEq row self6a := by
          split at hs6a
          · exact sent_cold_static iR iM eR eM row _ self6a _ _ _ _
              (by exact ⟨h5_s.1, h5_s.2.1, h5_s.2.2.1, h5_s.2.2.2.1, h5_s.2.2.2.2.1,
                h5_s.2.2.2.2.2.1, h5_s.2.2.2.2.2.2.1, h5_s.2.2.2.2.2.2.2.1,
                h5_s.2.2.2.2.2.2.2.2.1, h5_s.2.2.2.2.2.2.2.2.2.1,
                h5_s.2.2.2.2.2.2.2.2.2.2⟩) hs6a
          · obtain rfl := ok_inj hs6a; exact h5_s
        obtain ⟨⟨i53, b14⟩, _, htup1⟩ := bind_ok_inv htup1
        simp only [uncurry_apply_pair] at htup1
        obtain rfl := ok_inj htup1
        exact ⟨{ self6a with incarnation := { self6a.incarnation with
          last_send := now, timers := { self6a.incarnation.timers with persist := i53 } } },
          b14, h6a_s, rfl⟩
      · obtain rfl := ok_inj htup1; exact ⟨self5, _, h5_s, rfl⟩
    obtain ⟨self5a, tc_a, h5a_s, rfl⟩ := hs5a
    split at htup
    · obtain ⟨⟨i49, rl2, es2, b14⟩, hblk, htup⟩ := bind_ok_inv htup
      simp only [uncurry_apply_pair] at htup
      obtain rfl := ok_inj htup
      obtain ⟨⟨fh, first_deferred⟩, _, hblk⟩ := bind_ok_inv hblk; simp only [uncurry_apply_pair] at hblk
      obtain ⟨⟨i50, i51, fh1, b15, es3⟩, _, hblk⟩ := bind_ok_inv hblk; simp only [uncurry_apply_pair] at hblk
      obtain ⟨⟨es4, at1⟩, _, hblk⟩ := bind_ok_inv hblk; simp only [uncurry_apply_pair] at hblk
      obtain ⟨⟨i52, b16⟩, _, hblk⟩ := bind_ok_inv hblk; simp only [uncurry_apply_pair] at hblk
      obtain ⟨rfl, hrl2⟩ := Prod.mk.inj (ok_inj hblk)
      obtain ⟨rfl, hes2⟩ := Prod.mk.inj hrl2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hes2
      exact ⟨{ self5a with incarnation := { self5a.incarnation with
        timers := { self5a.incarnation.timers with retransmit := i52 },
        retrans := { self5a.incarnation.retrans with
          una_since := i50, retransmissions := i51, first_handoff := fh1, r1_advised := b15 },
        ecn := es4 } }, b16, h5a_s, rfl⟩
    · -- no first rearm: the fast-retransmit rearm (N14) moves only the retransmit deadline
      obtain ⟨⟨i49, rl2, es2, b14⟩, hblk, htup⟩ := bind_ok_inv htup
      simp only [uncurry_apply_pair] at htup
      obtain rfl := ok_inj htup
      obtain ⟨⟨i50, b16⟩, _, hblk⟩ := bind_ok_inv hblk; simp only [uncurry_apply_pair] at hblk
      obtain ⟨rfl, hrl2⟩ := Prod.mk.inj (ok_inj hblk)
      obtain ⟨rfl, hes2⟩ := Prod.mk.inj hrl2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hes2
      exact ⟨{ self5a with incarnation := { self5a.incarnation with
        timers := { self5a.incarnation.timers with retransmit := i50 } } }, b16, h5a_s, rfl⟩
  · exact ⟨self5, tc5, h5_s, (ok_inj htup).symm⟩

private theorem sent_static_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (b : output.Built) (now : U64)
    (hsent : output.Conn.sent iR iM eR eM row b now = ok after) :
    after.generation = row.generation ∧
    after.incarnation.ends = row.incarnation.ends ∧
    after.bound = row.bound ∧
    after.reports = row.reports ∧
    after.reset = row.reset ∧
    after.now = row.now ∧
    after.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed ∧
    (after.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (HasFourTuple after.incarnation.state ↔ HasFourTuple row.incarnation.state) ∧
    (after.incarnation.state = .Closed ↔ row.incarnation.state = .Closed) ∧
    (after.incarnation.state = .Listen ↔ row.incarnation.state = .Listen) := by
  unfold output.Conn.sent at hsent
  obtain ⟨⟨r1, br⟩, hr1, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  have hr1_eq : r1 = row.incarnation.resend := by
    cases h : row.incarnation.resend <;> simp [h] at hr1 <;> exact hr1.1.symm
  have hrow_r1 : ({ row with incarnation := { row.incarnation with resend := r1 } } : conn.Conn B E) = row := by
    cases row; simp [hr1_eq]
  obtain ⟨⟨self1, plan⟩, hs1, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  rw [hrow_r1] at hs1
  have h1_static : self1.generation = row.generation ∧ self1.incarnation.ends = row.incarnation.ends ∧
      self1.bound = row.bound ∧ self1.reports = row.reports ∧ self1.reset = row.reset ∧
      self1.now = row.now ∧ self1.incarnation.retrans = row.incarnation.retrans ∧
      self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self1.incarnation.state = row.incarnation.state := by
    have h_resent_static : ∀ (c_in c_out : conn.Conn B E) (start text prev_max : U64),
        output.Conn.resent iR iM eR eM c_in start text prev_max = ok c_out →
        c_out.generation = c_in.generation ∧ c_out.incarnation.ends = c_in.incarnation.ends ∧
        c_out.bound = c_in.bound ∧ c_out.reports = c_in.reports ∧ c_out.reset = c_in.reset ∧
        c_out.now = c_in.now ∧ c_out.incarnation.retrans = c_in.incarnation.retrans ∧
        c_out.incarnation.cold_mask = c_in.incarnation.cold_mask ∧
        c_out.incarnation.state = c_in.incarnation.state := by
      intro c_in c_out start text prev_max hres_ok
      unfold output.Conn.resent at hres_ok
      split at hres_ok
      · obtain rfl := ok_inj hres_ok; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, hres_ok⟩ := bind_ok_inv hres_ok
        have hsub : ∀ a b : U64, seq.sub0 a b = ok (core.num.U64.saturating_sub a b) := fun _ _ => rfl
        cases hrep : c_in.incarnation.congestion.repair <;> cases hres : c_in.incarnation.resend <;>
          simp only [hrep, hres, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, uncurry_apply_pair, hsub] at hres_ok
        all_goals
          first
          | (obtain rfl := ok_inj hres_ok; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          | (split at hres_ok <;> (obtain rfl := ok_inj hres_ok; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    split at hs1
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs1); exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨c0, hc0, hs1_t⟩ := bind_ok_inv hs1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs1_t)
      split at hc0
      · exact h_resent_static _ c0 _ _ _ hc0
      · obtain ⟨bwa, _, hc0_b⟩ := bind_ok_inv hc0
        split at hc0_b
        · obtain rfl := ok_inj hc0_b; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact h_resent_static _ c0 _ _ _ hc0_b
  let StaticEq : conn.Conn B E → Prop := SendStaticEq row
  have h1_s : StaticEq self1 :=
    ⟨h1_static.1, h1_static.2.1, h1_static.2.2.1, h1_static.2.2.2.1, h1_static.2.2.2.2.1,
      h1_static.2.2.2.2.2.1, congrArg conn.RetransLimits.negative_advice_owed h1_static.2.2.2.2.2.2.1,
      by rw [h1_static.2.2.2.2.2.2.2.1],
      by rw [h1_static.2.2.2.2.2.2.2.2], by rw [h1_static.2.2.2.2.2.2.2.2],
      by rw [h1_static.2.2.2.2.2.2.2.2]⟩
  simp only [lift, bind_ok] at hsent
  obtain ⟨idle, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨self2, hs2, hsent⟩ := bind_ok_inv hsent
  have h2_s : StaticEq self2 := by
    split at hs2
    · rw [TcpLayerTopTimersEmitSent.idle_sent_spec] at hs2
      obtain rfl := ok_inj hs2; exact h1_s
    · obtain rfl := ok_inj hs2; exact h1_s
  obtain ⟨⟨self3, end1⟩, hs3, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  refine (fun h3_s : StaticEq self3 => ?_) (by
    split at hs3
    · obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs3); exact h2_s
    · obtain ⟨self3f, hs3f, hs3⟩ := bind_ok_inv hs3
      have h3f_s : StaticEq self3f := by
        split at hs3f
        · obtain ⟨_, _, hs3f⟩ := bind_ok_inv hs3f
          rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at hs3f
          obtain rfl := ok_inj hs3f
          refine ⟨h2_s.1, h2_s.2.1, h2_s.2.2.1, h2_s.2.2.2.1, h2_s.2.2.2.2.1,
            h2_s.2.2.2.2.2.1, h2_s.2.2.2.2.2.2.1, h2_s.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
          · change HasFourTuple (match self2.incarnation.state with
              | .SynReceived | .Established => conn.State.FinWait1
              | .CloseWait => conn.State.LastAck | s => s) ↔ HasFourTuple row.incarnation.state
            rw [← h2_s.2.2.2.2.2.2.2.2.1]
            cases self2.incarnation.state <;> simp [HasFourTuple]
          · change (match self2.incarnation.state with
              | .SynReceived | .Established => conn.State.FinWait1
              | .CloseWait => conn.State.LastAck | s => s) = conn.State.Closed ↔
                row.incarnation.state = conn.State.Closed
            rw [← h2_s.2.2.2.2.2.2.2.2.2.1]
            cases self2.incarnation.state <;> simp
          · change (match self2.incarnation.state with
              | .SynReceived | .Established => conn.State.FinWait1
              | .CloseWait => conn.State.LastAck | s => s) = conn.State.Listen ↔
                row.incarnation.state = conn.State.Listen
            rw [← h2_s.2.2.2.2.2.2.2.2.2.2]
            cases self2.incarnation.state <;> simp
        · obtain rfl := ok_inj hs3f; exact h2_s
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs3); exact h3f_s)
  obtain ⟨⟨s_st, b1_st⟩, hs_st, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  obtain ⟨self4, hs4, hsent⟩ := bind_ok_inv hsent
  refine (fun h4_s : StaticEq self4 => ?_) (by
    rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hs4
    repeat' split at hs4
    all_goals (obtain rfl := ok_inj hs4; exact h3_s))
  obtain ⟨i1_5, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨i2_5, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨⟨self5, tc5⟩, hs5, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  refine (fun h5_s : StaticEq self5 => ?_) (by
    split at hs5
    · obtain ⟨⟨i4_5, tc1_5⟩, _, hs5⟩ := bind_ok_inv hs5
      simp only [uncurry_apply_pair, lift, bind_ok] at hs5
      obtain ⟨c5, hc5, hs5⟩ := bind_ok_inv hs5
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5)
      split at hc5
      · unfold arrive.Conn.offer_window at hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain rfl := ok_inj hc5; exact h4_s
      · unfold arrive.Conn.offered at hc5
        simp only [lift, bind_ok] at hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain rfl := ok_inj hc5; exact h4_s
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5); exact h4_s)
  -- the recovery read (N14's fast-retransmit guard) returns the same recovery
  obtain ⟨⟨r1s, b2s⟩, hrbs, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  have hr1s : r1s = self5.incarnation.congestion.recovery := by
    cases hr : self5.incarnation.congestion.recovery <;> rw [hr] at hrbs <;>
      exact (Prod.mk.inj (ok_inj hrbs)).1.symm
  subst hr1s
  obtain ⟨tup, htup, hsent⟩ := bind_ok_inv hsent
  obtain ⟨self5b, tc_b, h5b_s, htup_eq⟩ :=
    sent_static_tup iR iM eR eM row self5 plan end1 now tc5 b2s h5_s htup
  obtain ⟨self6, hs6, hsent⟩ := bind_ok_inv hsent
  have h6_s : StaticEq self6 := by
    rw [htup_eq] at hs6
    dsimp only at hs6
    split at hs6
    · split at hs6
      · split at hs6
        · exact sent_cold_static iR iM eR eM row _ self6 _ _ _ _ h5b_s hs6
        · obtain rfl := ok_inj hs6; exact h5b_s
      · obtain rfl := ok_inj hs6; exact h5b_s
    · obtain rfl := ok_inj hs6; exact h5b_s
  obtain ⟨_, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨⟨i27_s, tc2_s⟩, _, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  obtain ⟨self7, hs7, hsent⟩ := bind_ok_inv hsent
  have h7_s : StaticEq self7 := by
    split at hs7
    · unfold alive.Conn.arm_idle at hs7
      obtain ⟨⟨s_arm, _⟩, hs_arm, hs7⟩ := bind_ok_inv hs7; simp only [uncurry_apply_pair] at hs7
      have hs_arm_eq : s_arm = self6.incarnation.state := by
        cases hst : self6.incarnation.state <;> simp [hst] at hs_arm <;> exact hs_arm.1.symm
      obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
      obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
      obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
      obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
      obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
      obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
      obtain rfl := ok_inj hs7
      refine ⟨h6_s.1, h6_s.2.1, h6_s.2.2.1, h6_s.2.2.2.1, h6_s.2.2.2.2.1, h6_s.2.2.2.2.2.1,
        h6_s.2.2.2.2.2.2.1, h6_s.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
      · change HasFourTuple s_arm ↔ _; rw [hs_arm_eq]; exact h6_s.2.2.2.2.2.2.2.2.1
      · change s_arm = .Closed ↔ _; rw [hs_arm_eq]; exact h6_s.2.2.2.2.2.2.2.2.2.1
      · change s_arm = .Listen ↔ _; rw [hs_arm_eq]; exact h6_s.2.2.2.2.2.2.2.2.2.2
    · obtain rfl := ok_inj hs7; exact h6_s
  obtain ⟨self8, hs8, hsent⟩ := bind_ok_inv hsent
  have h8_s : StaticEq self8 := by
    split at hs8
    · obtain ⟨_, _, hs8⟩ := bind_ok_inv hs8; obtain rfl := ok_inj hs8; exact h7_s
    · obtain rfl := ok_inj hs8; exact h7_s
  obtain ⟨⟨self9, _⟩, hs9, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  have h9_s : StaticEq self9 := by
    split at hs9
    · obtain ⟨⟨_, _⟩, _, hs9⟩ := bind_ok_inv hs9; simp only [uncurry_apply_pair] at hs9
      obtain ⟨_, _, hs9⟩ := bind_ok_inv hs9
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs9); exact h8_s
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs9); exact h8_s
  obtain ⟨⟨f_s, _⟩, _, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  obtain ⟨⟨r9_s, _⟩, _, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  obtain ⟨⟨ka1_s, _⟩, _, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  obtain ⟨⟨r10_s, _⟩, hr10, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  have hr10_eq : r10_s = self9.reset := by
    cases hsr : self9.reset <;> (simp [hsr] at hr10; exact hr10.1.symm)
  split at hsent <;>
    (obtain rfl := ok_inj hsent; exact ⟨h9_s.1, h9_s.2.1, h9_s.2.2.1, h9_s.2.2.2.1,
      hr10_eq.trans h9_s.2.2.2.2.1, h9_s.2.2.2.2.2.1, h9_s.2.2.2.2.2.2.1, h9_s.2.2.2.2.2.2.2.1,
      h9_s.2.2.2.2.2.2.2.2⟩)

/-- Remaining per-segment RFC, endpoint-trace, and send-touched frame obligations for
a prepared row dropped at `Layer.unsent` (including `#583` Item 2 `congRec_new_tim` /
`cwndRed_new_tim` inside `SentEndpointObl` and the general `plan_row` -> `SendOk` /
`ChangedRows` / `ChangedNotBefore` / `ChangedDue` bridge). -/
structure UnsentSentCond {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize)
    (s' s'' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (init : List (Inc Msg))
    (l es : List (CallsEv Msg)) (now : U64) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (inc : Inc Msg) (out' : Slice U8) (seg : TcpProtoSpec.Segment) (tos : U8) (hop : Option U8)
    (f : Nr) : Type where
  tx : TcpProtoSpec.Tx
  more : TcpProtoSpec.SendMore
  t_eq : tx.t = (TcpLayerTopTimersChosen.effNow s' now).val
  bytes_eq : tx.bytes = ⟪out'.val⟫
  seg_eq : tx.seg = seg
  ect_eq : tx.ect = ((tos.val % 4 == 2) || (tos.val % 4 == 1))
  df_eq : tx.dontFragment = true
  ds_eq : more.diffserv = tos.val / 4
  ttl_eq : ∀ v, hop = some v → v.val = more.ttl
  ports_eq : tx.seg.header.srcPort = UInt16.ofNat row.ends.local_port.val ∧
    tx.seg.header.dstPort = UInt16.ofNat row.ends.remote_port.val
  no_rst : tx.seg.header.flags.rst = false
  send_ok : ∀ net, TcpProtoSpec.HostForm.network inc.pair = some net →
    TcpProtoSpec.SendOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto tx
  valid_extra : ∀ net, TcpProtoSpec.HostForm.network inc.pair = some net →
    (∀ cap, (tcpLocalConfigOf config.receive_bytes key).maxSndWndCap = some cap →
      (TcpProtoSpec.sndState inc.agreed (inc.proto ++ [.sent tx])).maxWnd ≤ cap ∧
        cap ≤ 65535 * 2 ^ TcpProtoSpec.maxShift) ∧
    ((TcpProtoSpec.txs (inc.proto ++ [.sent tx])).any
        (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TcpProtoSpec.TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0
        (TcpProtoSpec.bytesSent (inc.proto ++ [.sent tx])) TcpProtoSpec.mslMs) ∧
    (!(TcpProtoSpec.ourSyns (inc.proto ++ [.sent tx])).isEmpty = true →
      TcpProtoSpec.IsnClockOk (tcpLocalConfigOf config.receive_bytes key).isnClock 0 ∧
        TcpProtoSpec.IsnKeyedOk (tcpLocalConfigOf config.receive_bytes)) ∧
    (TcpProtoSpec.bareAck inc.agreed inc.proto tx.seg = true →
      TcpProtoSpec.windowUpdate inc.agreed inc.proto tx.seg = false →
      0 < (TcpProtoSpec.ackAllowance inc.agreed inc.proto).1) ∧
    TcpProtoSpec.AgreedOk net.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
      (inc.proto ++ [.sent tx]) inc.agreed ∧
    ¬ (TcpProtoSpec.lastAck inc.agreed inc.proto = true ∧
        TcpProtoSpec.ourFinAcked inc.agreed inc.proto = true) ∧
    ¬ (TcpProtoSpec.timeWait inc.agreed inc.proto = true ∧
        TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs ≤ tx.t)
  sent_obl : ∀ net, TcpProtoSpec.HostForm.network inc.pair = some net →
    TcpLayerTopTimersSendEndpoint.SentEndpointObl net (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (TcpProtoSpec.entries inc.log) tx more
  timestamp_ok : tx.seg.isSynAck = true →
    (TcpProtoSpec.ourSyns inc.proto).any (·.isInitialSyn) = false →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc.proto = some syn →
      (!tx.seg.tsValues.isEmpty) =
        (match (TcpProtoSpec.txs inc.proto).find? (fun tx0 => tx0.seg.isSynAck) with
        | some first => !first.seg.tsValues.isEmpty
        | none => TcpProtoSpec.passiveSynOffer inc.agreed (TcpProtoSpec.entries inc.log)
            inc.start.isReopened && !syn.tsValues.isEmpty)
  reopen_ok : TcpProtoSpec.HostForm.IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
    (init ++ [TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]])
  changed_rows :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]
    let cs' := fun n => if n = slotRecordId at_ row then init ++ [inc2] else cs n
    ChangedRows mem laws config key s'' cs' (l ++ es ++ [ev]) at_ row' inc2
  changed_nb :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]
    let cs' := fun n => if n = slotRecordId at_ row then init ++ [inc2] else cs n
    ChangedNotBefore mem laws s'' cs' (l ++ es ++ [ev]) at_ row' inc2
  changed_due :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]
    let cs' := fun n => if n = slotRecordId at_ row then init ++ [inc2] else cs n
    ChangedDue mem laws s'' cs' (l ++ es ++ [ev]) at_ row' inc2
  ack_deadlines_live :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]
    AckDeadlinesOkCalls (l ++ es ++ [ev]) (slotRecordId at_ row) inc2.agreed inc2.proto ∧
    ∀ idx r, inc2.proto[idx]? = some (.received r) →
      TcpProtoSpec.needsAck inc2.agreed (inc2.proto.take idx) r = true →
      r.t + TcpProtoSpec.ackDelayMs ≤ s''.clock.val →
      (∃ k tx0, idx < k ∧ k < inc2.proto.length ∧ inc2.proto[k]? = some (.sent tx0) ∧
        tx0.t < r.t + TcpProtoSpec.ackDelayMs ∧
        TcpProtoSpec.acksRx inc2.agreed (inc2.proto.take idx) r tx0 = true) ∨
      TcpProtoSpec.HostCalls.AckDeferredBelow (l ++ es ++ [ev]) (slotRecordId at_ row) r

private theorem unsent_on_time {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    (now : U64) (at_ : Usize) {row row' : conn.Conn Bf Rn}
    {cs cs' : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    {ev : CallsEv Msg} {tq : Nat}
    (hclk_le : s'.clock.val ≤ (TcpLayerTopTimersChosen.effNow s' now).val)
    (hclk_eq_form : (tcpHostForm config.receive_bytes key).clock (l ++ es) now =
      (TcpLayerTopTimersChosen.effNow s' now).val)
    (hclk'' : s''.clock = TcpLayerTopTimersChosen.effNow s' now)
    (hci' : ClockInv mem laws config.receive_bytes key s' (l ++ es))
    (hreads' : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog (l ++ es)) cs)
    (hRows' : RowsInv mem laws config key s' cs (l ++ es))
    (hci2 : ClockInv mem laws config.receive_bytes key s'' (l ++ es ++ [ev]))
    (hq2 : HostQueueInv mem laws s'' (l ++ es ++ [ev]))
    (hreads2 : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog (l ++ es ++ [ev])) cs')
    (hRows2 : RowsInv mem laws config key s'' cs' (l ++ es ++ [ev]))
    (hslot_step : TcpLayerTopFrameHost.SlotStep mem laws s' s'' cs cs' (l ++ es) [ev] tq at_ row row' init inc inc2)
    (hslot' : SlotSome mem s'' at_ row')
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row inc)
    (hmatch2_ex : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es ++ [ev]) (slotRecordId at_ row) row' inc2)
    (hrow'_gen : row'.generation = row.generation)
    (hrow'_ft : HasFourTuple row'.incarnation.state ↔ HasFourTuple row.incarnation.state)
    (hlive : HasFourTuple row.state)
    (hack_dl : TcpProtoSpec.HostCalls.AckDeadlinesOkCalls (l ++ es ++ [ev]) (slotRecordId at_ row) inc2.agreed inc2.proto ∧
      ∀ idx r, inc2.proto[idx]? = some (.received r) →
        TcpProtoSpec.needsAck inc2.agreed (inc2.proto.take idx) r = true →
        r.t + TcpProtoSpec.ackDelayMs ≤ s''.clock.val →
        (∃ k tx0, idx < k ∧ k < inc2.proto.length ∧ inc2.proto[k]? = some (.sent tx0) ∧
          tx0.t < r.t + TcpProtoSpec.ackDelayMs ∧
          TcpProtoSpec.acksRx inc2.agreed (inc2.proto.take idx) r tx0 = true) ∨
        TcpProtoSpec.HostCalls.AckDeferredBelow (l ++ es ++ [ev]) (slotRecordId at_ row) r)
    (hicmp2 : TcpProtoSpec.HostCalls.UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (l ++ es ++ [ev])) :
    OnTime (tcpHostForm config.receive_bytes key) (l ++ es) [ev]
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) := by
  intro hrec
  have hlat2 : (tcpHostForm config.receive_bytes key).latest (l ++ es ++ [ev]) =
      (tcpHostForm config.receive_bytes key).clock (l ++ es) now := by
    rw [← hci2.clock_eq, hclk'', hclk_eq_form]
  have hsub : ∀ z ∈ l ++ es, z ∈ l ++ es ++ [ev] := fun _ hz => List.mem_append_left _ hz
  refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step hrec hci' hreads' hRows' hci2 hq2 hreads2 hRows2
    hsub (by rw [← hci'.clock_eq, hclk_eq_form]; exact hclk_le) (by rw [hlat2]) ?_ ?_ hicmp2
  · intro i r0 inc0 hact_i
    rcases TcpLayerTopFrameHost.active_after hslot_step hRows' i r0 inc0 hact_i with
      ⟨hi_eq, hr0_eq, rfl⟩ | ⟨hne_i, hact0⟩
    · right
      have hsid : slotRecordId i r0 = slotRecordId at_ row := by
        rw [hi_eq, hr0_eq]; unfold slotRecordId; rw [hrow'_gen]
      rw [hsid]
      refine ⟨hack_dl.1, fun idx r hidx hneeds hdue => ?_⟩
      rw [hclk_eq_form, ← hclk''] at hdue
      exact hack_dl.2 idx r hidx hneeds hdue
    · left
      have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
        hslot_step.cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hne_i)
      exact ⟨hcs_eq, hact0.2.2.2.in_names⟩
  · intro nm0 hnm0 inc0 hinc0 hn_act
    have hnm_l : nm0 ∈ names (toHostLog (l ++ es)) :=
      (TcpLayerTopFrameHost.names_after hslot_step nm0).mp hnm0
    rcases TcpLayerTopFrameHost.mem_cs' hslot_step hinc0 with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ | ⟨hne_nm, hold⟩
    · left
      have hno_l : ¬ ActiveRowOwns mem laws s' (l ++ es) (slotRecordId at_ row) inc0 := by
        rintro ⟨_, _, _, _, _, hm0⟩
        have hlk := (hreads'.1 _ hmatch0.in_names).2.1
        rw [hcs_nm] at hlk
        have hend := TcpLayerTopDataRelOnTime.linked_init_ended hlk inc0 hp
        rw [hm0.not_ended] at hend; cases hend
      exact ⟨hnm_l, TcpLayerTopFrameHost.mem_init hslot_step hp, hno_l⟩
    · exfalso
      apply hn_act
      have hft' : HasFourTuple row'.state := hrow'_ft.mpr hlive
      have hne' : row'.state ≠ .Closed := fun hc => by simp [HasFourTuple, hc] at hft'
      have hrec_id : slotRecordId at_ row' = slotRecordId at_ row := by
        unfold slotRecordId; rw [hrow'_gen]
      exact ⟨at_, row', hslot', hne', hrec_id, hmatch2_ex⟩
    · left
      have hno_l : ¬ ActiveRowOwns mem laws s' (l ++ es) nm0 inc0 := by
        rintro ⟨i, r0, hs, hne0, hnm_i, hm0⟩
        rcases TcpLayerTopFrameHost.slot_before hslot_step i r0 hs with ⟨rfl, rfl⟩ | ⟨hi, hs'⟩
        · exact hne_nm hnm_i.symm
        · subst hnm_i
          exact hn_act ⟨i, r0, hs', hne0, rfl,
            TcpLayerTopFrameHost.match_other hslot_step i r0 inc0 hi hm0⟩
      exact ⟨hnm_l, hold, hno_l⟩

private theorem unsent_sent_endpoint {Message Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (inc : Inc Message) (tx : Tx) (more : SendMore)
    (endpoint : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (noPending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (entryTime : ∀ entry ∈ entries inc.log, entry.time ≤ tx.t)
    (noReset : tx.seg.header.flags.rst = false)
    (notEnded : ended inc.proto = false) (noAbort : (entries inc.log).any Entry.abortCall = false)
    (valid : ValidTraceUntimed cfgOf secret net 0 inc.agreed
      (proj (entries inc.log ++ [.sent tx more])))
    (sent : TcpLayerTopTimersSendEndpoint.SentEndpointObl net (cfgOf secret)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more)
    (timestamp : tx.seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!tx.seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun first => first.seg.isSynAck) with
          | some first => !first.seg.tsValues.isEmpty
          | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
              !syn.tsValues.isEmpty))
    (opened : tx.seg.isInitialSyn = true → openedActively (entries inc.log) = true) :
    EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.sent tx more]) inc.start.isReopened ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.sent tx more]) inc.start.isReopened := by
  exact TcpLayerTopTimersSendEndpoint.endpointTraceUntimed_and_noPending_snoc_sent
    cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
    tx more endpoint noPending entryTime (fun h => by rw [noReset] at h; cases h)
    notEnded noAbort valid sent
    (fun hsyn hpassive => timestamp hsyn (by
      change (ourSyns (proj (entries inc.log))).any (·.isInitialSyn) = false
      simpa using hpassive)) opened

private theorem ecn_hold_clock_after_sent {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row after : conn.Conn B E} {built : output.Built} {beforeClock now : U64}
    (hsent : output.Conn.sent iR iM eR eM row built now = ok after)
    (hcore : TcpLayerTopTimersRowEmit.SentCorePreserved row after)
    (fourBefore : HasFourTuple row.state)
    (lower : 1000 ≤ row.rtt.rto.val) (cap : row.rtt.rto.val ≤ 60000)
    (prior : EcnHoldClock row beforeClock) (clockMono : beforeClock.val ≤ now.val) :
    EcnHoldClock after now := by
  intro _ live held far
  have liveBefore : row.state ≠ .TimeWait := by
    intro waiting
    change row.incarnation.state = .TimeWait at waiting
    rcases hcore.state_step with same | ⟨transition, _⟩ | ⟨transition, _⟩ | ⟨transition, _⟩
    · exact live (same.trans waiting)
    · rw [waiting] at transition; cases transition
    · rw [waiting] at transition; cases transition
    · rw [waiting] at transition; cases transition
  obtain ⟨_, _, timer, _, _⟩ := TcpLayerTopTimersBurstSent.sent_retransmit_timer
    _ _ _ _ now row after built lower hsent
  rcases timer with retained | allocated
  · exact (prior fourBefore liveBefore
      (hcore.ecn_hold_eq.symm.trans held) (retained.symm.trans far)).trans clockMono
  · change after.timers.retransmit.val = min (now.val + min row.rtt.rto.val seq.FAR.val)
      U64.max at allocated
    rw [far] at allocated
    apply rto_clock_near_max cap
    omega

private theorem unsent_row_hold_clocks {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize} {l : List (CallsEv Msg)}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {now : U64} {row after row' : conn.Conn Bf Rn}
    (hslot : SlotSome mem s' at_ row) (hslot' : SlotSome mem s'' at_ row')
    (four : HasFourTuple row.state) (lower : 1000 ≤ row.rtt.rto.val)
    (hRows' : RowsInv mem laws config key s' cs l)
    (hci' : ClockInv mem laws config.receive_bytes key s' l)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (TcpLayerTopTimersChosen.effNow s' now) = ok after)
    (hcore : TcpLayerTopTimersRowEmit.SentCorePreserved row after)
    (hrow'_eq : row' = unsentAfterSent after)
    (hs_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows)
    (hs_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j)
    (hclk_le : s'.clock.val ≤ (TcpLayerTopTimersChosen.effNow s' now).val) :
    ∀ j rj, SlotSome mem s'' j rj → EcnHoldClock rj (TcpLayerTopTimersChosen.effNow s' now) := by
  intro j rj hsj
  by_cases hje : j = at_
  · subst j
    obtain ⟨_, _, _, hsj_row⟩ := hsj
    obtain ⟨_, _, _, hslot'_row⟩ := hslot'
    rw [hslot'_row] at hsj_row
    obtain rfl := Option.some.inj (ok_inj hsj_row)
    rw [hrow'_eq]
    change EcnHoldClock after (TcpLayerTopTimersChosen.effNow s' now)
    have hwf := (hRows'.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cap, _⟩ := hwf
    exact ecn_hold_clock_after_sent hsent hcore four lower cap
      (hci'.row_ecn_hold_clock at_ row hslot) hclk_le
  · have hsj' : SlotSome mem s' j rj := by
      obtain ⟨c, hc, hb, hr⟩ := hsj
      exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hje).symm.trans hr⟩
    exact (hci'.row_ecn_hold_clock j rj hsj').clock_mono hclk_le

private theorem unsent_row_rel_of_cond {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) {row after row' : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    {init : List (Inc Msg)} {inc : Inc Msg} {out' : Slice U8} {seg : TcpProtoSpec.Segment}
    {tos : U8} {hop : Option U8} {f : Nr}
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hreads' : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog (l ++ es)) cs)
    (hRows' : RowsInv mem laws config key s' cs (l ++ es))
    (hNB' : NotBeforeInv mem laws s' cs (l ++ es))
    (hDue' : DueInv mem laws s' cs (l ++ es))
    (hslot : SlotSome mem s' at_ row)
    (hready : TcpLayerTopTimersBurstHost.PreparedRowReady
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hrq : send_of_with row.ends.network hd.len tos hop = ok hd.requested)
    (hout'_len : out'.length = hd.len.val)
    (hsent : output.Conn.sent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (TcpLayerTopTimersChosen.effNow s' now) = ok after)
    (hcore : TcpLayerTopTimersRowEmit.SentCorePreserved row after)
    (hrow'_eq : row' = unsentAfterSent after)
    (hslot' : SlotSome mem s'' at_ row')
    (hclk'' : s''.clock = TcpLayerTopTimersChosen.effNow s' now)
    (hs_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j)
    (hs_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows)
    (hs_ow : s''.owed = s'.owed) (hs_os : s''.owed_start = s'.owed_start)
    (hs_ol : s''.owed_len = s'.owed_len) (hs_dm : s''.deferred_mask = s'.deferred_mask)
    (hs_da : s''.deferred_at = s'.deferred_at) (hs_ro : s''.reports_owed = s'.reports_owed)
    (hs_ao : s''.advice_owed = s'.advice_owed)
    (hs_turn : ∀ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows = ok n → 0 < n.val → s''.turn.val < n.val)
    (hs_key : s''.key = s'.key)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row inc)
    (hcond : UnsentSentCond mem laws config key s' s'' cs init l es now at_ row row' inc out' seg tos hop f) :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair hcond.tx hcond.more (tcpIpRefusalOf f)
    TcpTopRel mem laws config key s'' (l ++ es ++ [ev]) (h ++ [.down (.request hd.requested), .unsent f]) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes key) (l ++ es) [ev]
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) := by
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := CallsEv.unsentSeg nm inc.pair hcond.tx hcond.more (tcpIpRefusalOf f)
  let x_tag : TcpProtoSpec.HostForm.Tagged Msg := ⟨some inc.pair, none, .entry (.sent hcond.tx hcond.more)⟩
  let inc2 : Inc Msg := Inc.appendOwn inc [.entry (.sent hcond.tx hcond.more)]
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have hstatic := sent_static_frame _ _ _ _ row after s'.built (TcpLayerTopTimersChosen.effNow s' now) hsent
  have hrow'_gen : row'.generation = row.generation := by rw [hrow'_eq]; exact hstatic.1
  have hrow'_ends : row'.incarnation.ends = row.incarnation.ends := by rw [hrow'_eq]; exact hstatic.2.1
  have hrow'_bound : row'.bound = row.bound := by rw [hrow'_eq]; exact hstatic.2.2.1
  have hrow'_reports : row'.reports = row.reports := by rw [hrow'_eq]; exact hstatic.2.2.2.1
  have hrow'_reset : row'.reset = row.reset := by rw [hrow'_eq]; exact hstatic.2.2.2.2.1
  have hrow'_now : row'.now = row.now := by rw [hrow'_eq]; exact hstatic.2.2.2.2.2.1
  have hrow'_neg : row'.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.1
  have hrow'_cm : (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.1
  have hrow'_ft : HasFourTuple row'.incarnation.state ↔ HasFourTuple row.incarnation.state := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.2.1
  have hrow'_cl : row'.incarnation.state = .Closed ↔ row.incarnation.state = .Closed := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.2.2.1
  have hrow'_li : row'.incarnation.state = .Listen ↔ row.incarnation.state = .Listen := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.2.2.2
  have hci' := hRel'.clock_inv
  have hq' := hRel'.host_queue
  have hclk_le : s'.clock.val ≤ (TcpLayerTopTimersChosen.effNow s' now).val := by
    rw [TcpLayerTopTimersChosen.effNow_val]; exact le_max_right _ _
  have hclk_eq_form : (tcpHostForm config.receive_bytes key).clock (l ++ es) now =
      (TcpLayerTopTimersChosen.effNow s' now).val := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci']
  have heff_val : (TcpLayerTopTimersChosen.effNow s' now).val = max now.val s'.clock.val :=
    TcpLayerTopTimersChosen.effNow_val s' now
  have hnd : NonDecreasing (l ++ es ++ [ev]) :=
    nonDecreasing_append_singleton hci'.non_decreasing
      (fun e he ta hta => le_trans (calls_time_le_clock hci' e he ta hta) hclk_le)
      (by simp only [ev, CallsEv.time, hcond.t_eq])
  have hinc_entries : TcpProtoSpec.entries inc2.log = TcpProtoSpec.entries inc.log ++ [.sent hcond.tx hcond.more] := by
    change TcpProtoSpec.entries (inc.carried ++ (inc.own ++ [Ev.entry (.sent hcond.tx hcond.more)])) = _
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_append]
    rfl
  have hinc_proto : inc2.proto = inc.proto ++ [.sent hcond.tx] := by
    change TcpProtoSpec.proj (TcpProtoSpec.entries inc2.log) = _
    rw [hinc_entries, TcpProtoSpec.proj, List.filterMap_append]
    rfl
  have hnet_ex : ∃ net, TcpProtoSpec.HostForm.network inc.pair = some net := by
    obtain ⟨hrecs, -⟩ := hreads'
    obtain ⟨_, _, _, _, _, _, _, _, hok⟩ := hrecs nm hmatch0.in_names
    obtain ⟨net, hnet, _⟩ := hok inc (by rw [hcs_nm]; simp)
    exact ⟨net, hnet⟩
  obtain ⟨net, hnet⟩ := hnet_ex
  have hinc_ok_old : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    obtain ⟨hrecs, -⟩ := hreads'
    exact (hrecs nm hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
  obtain ⟨net0, hnet0, hown0, hendp0⟩ := hinc_ok_old
  rw [hnet] at hnet0; obtain rfl := Option.some.inj hnet0
  have hno0 := hmatch0.no_pending_obl
  have hvalid0 : TcpProtoSpec.ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed inc.proto :=
    hendp0.2.2.2.2.1
  have hports0 : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none),
      y = (hcond.tx.seg.header.srcPort, hcond.tx.seg.header.dstPort) := by
    intro y hy
    have hpair_eq := hmatch0.pair_eq hready.live
    have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hreads' hmatch0.in_names
      inc (by rw [hcs_nm]; simp)
    obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hy
    obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
    have hports_tx : (inc.pair.localSocket.port, inc.pair.remoteSocket.port) =
        (hcond.tx.seg.header.srcPort, hcond.tx.seg.header.dstPort) := by
      have hpe : (inc.pair.localSocket.port, inc.pair.remoteSocket.port) =
          (UInt16.ofNat row.ends.local_port.val, UInt16.ofNat row.ends.remote_port.val) := by
        rw [← hpair_eq]; rfl
      rw [hpe, hcond.ports_eq.1, hcond.ports_eq.2]
    cases en with
    | sent s0 n0 =>
      simp [TcpProtoSpec.Entry.event?] at hev; subst hev
      simp only [Option.some.injEq] at hfe
      have h1 := hp_mem.1 s0 n0 hen
      rw [← hfe, h1.1, h1.2.1, hports_tx]
    | received r0 m0 =>
      simp [TcpProtoSpec.Entry.event?] at hev; subst hev
      simp only [Option.some.injEq] at hfe
      have h1 := hp_mem.2 r0 m0 hen
      rw [← hfe, h1.1, h1.2.1, hports_tx]
    | wire w =>
      simp [TcpProtoSpec.Entry.event?] at hev; subst hev
      have hsh := hendp0.1 (.wire w) hen
      cases w <;> simp at hsh hfe
    | user _ uc =>
      cases uc <;> simp [TcpProtoSpec.Entry.event?] at hev
      subst hev; simp at hfe
    | _ => simp [TcpProtoSpec.Entry.event?] at hev
  have ht_proto : ∀ ev0 ∈ inc.proto, ev0.time ≤ hcond.tx.t := by
    intro ev0 hev0
    have h1 := TcpProtoSpec.HostCalls.Uniq.proto_event_time_le hreads'
      (fun e he ta hta => le_trans (hci'.host_time_le e he ta hta) hclk_le)
      hmatch0.in_names (by rw [hcs_nm]; simp) hev0
    rw [hcond.t_eq]; exact h1
  have ht_entries : ∀ y ∈ TcpProtoSpec.entries inc.log, y.time ≤ hcond.tx.t := by
    intro y hy
    have h1 := TcpLayerTopRecoverable.entries_time_le_of_hostReads hreads'
      (fun e he ta hta => le_trans (hci'.host_time_le e he ta hta) hclk_le)
      hmatch0.in_names inc (by rw [hcs_nm]; simp) y hy
    rw [hcond.t_eq]; exact h1
  have hv_extra := hcond.valid_extra net hnet
  have hvalid2 : TcpProtoSpec.ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
      inc2.agreed inc2.proto := by
    rw [hinc_proto]
    exact TcpLayerTopTimersSendRfc.validTraceUntimed_snoc_sent (tcpLocalConfigOf config.receive_bytes)
      key net 0 inc.agreed inc.proto hcond.tx hvalid0 hports0 hv_extra.1 ht_proto
      hv_extra.2.1 hv_extra.2.2.1 hv_extra.2.2.2.1 hv_extra.2.2.2.2.1
      hmatch0.not_ended hmatch0.not_pending_abort hv_extra.2.2.2.2.2.1 hv_extra.2.2.2.2.2.2
      (hcond.send_ok net hnet)
  have hvalid_entries : TcpProtoSpec.ValidTraceUntimed
      (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (proj (entries inc.log ++ [.sent hcond.tx hcond.more])) := by
    rw [← hinc_entries]
    exact hvalid2
  have hendp2 : TcpProtoSpec.EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
      tcpEndpointConfig inc2.agreed (TcpProtoSpec.entries inc2.log) inc2.start.isReopened ∧
      TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc2.agreed
        (TcpProtoSpec.entries inc2.log) inc2.start.isReopened := by
    rw [hinc_entries]
    exact unsent_sent_endpoint (tcpLocalConfigOf config.receive_bytes) key net inc hcond.tx hcond.more
      hendp0 hno0 ht_entries hcond.no_rst hmatch0.not_ended hmatch0.no_abort_call
      hvalid_entries (hcond.sent_obl net hnet) hcond.timestamp_ok
      (by
        have read := hreads'.1 nm hmatch0.in_names
        rw [hcs_nm] at read
        exact TcpLayerTopTimersRowEmit.openedActively_of_initial_send hmatch0 hready.live read
          (show (init ++ [inc])[init.length]? = some inc by simp) hvalid_entries)
  have hok2 : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun e he => ?_, hendp2.1⟩
    simp only [inc2, Inc.appendOwn, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hown0 e he
    · trivial
  have htag2 : TcpProtoSpec.HostForm.TagOk inc.pair x_tag := by
    refine ⟨fun q hq => by simp [x_tag] at hq; exact hq.symm, fun _ => rfl, ⟨?_, ?_⟩⟩
    · intro lp rp la he0
      simp only [x_tag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at he0
      obtain ⟨rfl, rfl, rfl⟩ := he0
      have hpair_eq := hmatch0.pair_eq hready.live
      have hnet_loc : net.localAddress = inc.pair.localSocket.address := by
        unfold TcpProtoSpec.HostForm.network at hnet
        cases h1 : inc.pair.localSocket.address <;> cases h2 : inc.pair.remoteSocket.address <;>
          simp [h1, h2] at hnet
        all_goals (cases hnet; rfl)
      refine ⟨?_, ?_, ?_⟩
      · rw [hcond.ports_eq.1, ← hpair_eq]; rfl
      · rw [hcond.ports_eq.2, ← hpair_eq]; rfl
      · rw [(hcond.sent_obl net hnet).open_local_addr, hnet_loc]
    · simp [x_tag, Ev.openCall, OpensOk]
  have hev_log : toHostLog [ev] = [.conn nm x_tag] := rfl
  have hrow'_ft : HasFourTuple row'.incarnation.state ↔ HasFourTuple row.incarnation.state := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.2.1
  have hmatch2_ex : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es ++ [ev]) nm row' inc2 := by
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft2⟩ := hcond.changed_rows.slot_wf
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc_w, hgl_w, hm_w, _⟩ :=
      hft2 (hrow'_ft.mpr hready.live)
    have hrec_id : slotRecordId at_ row' = nm := by unfold slotRecordId; rw [hrow'_gen]; rfl
    rw [hrec_id] at hgl_w hm_w
    have hinc_eq : inc_w = inc2 := by
      have : (cs' nm).getLast? = some inc2 := by simp [cs']
      rw [this] at hgl_w; exact (Option.some.inj hgl_w).symm
    exact hinc_eq ▸ hm_w
  have hreads2 : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog (l ++ es ++ [ev])) cs' := by
    rw [toHostLog_append, hev_log]
    refine TcpLayerTopHandshakeHostLog.hostReads_snoc_existing_conn hreads' nm x_tag init inc
      hmatch0.in_names hcs_nm ?_ hcond.reopen_ok htag2 hok2 trivial
      (fun _ _ h => by cases h)
      (fun a ha ta tb hta htb => by
        simp only [x_tag, Ev.time, Entry.time, Option.some.injEq] at htb
        rw [← htb, hcond.t_eq]
        exact le_trans (hci'.host_time_le a ha ta hta) hclk_le)
      ?_ (fun _ _ _ _ _ h => by cases h)
    · intro hend
      rw [show ({ inc with own := inc.own ++ [x_tag.ev] } : Inc Msg) = inc2 from rfl] at hend
      exact absurd hend (by rw [hmatch2_ex.not_ended]; decide)
    · intro nm' p hne_nm hp
      have hfl := (hreads'.1 nm hmatch0.in_names).2.2.2.2.2.1
      rw [hcs_nm] at hfl
      have hlen_sub : (subLog nm (toHostLog (l ++ es))).length =
          TcpLayerTopRecoverable.total init + inc.own.length := by
        have h1 := congrArg List.length hfl
        rw [List.length_map] at h1
        rw [h1]; simp [TcpLayerTopRecoverable.total]
      have hcur2 := TcpLayerTopRecoverable.current_last inc2 init
      have hlen2 : TcpLayerTopRecoverable.total init + inc2.own.length =
          (subLog nm (toHostLog (l ++ es))).length + 1 := by
        simp only [inc2, Inc.appendOwn, List.length_append, List.length_singleton]
        omega
      rw [hlen2] at hcur2
      have hp_eq : p = inc.pair := by
        change p ∈ (TcpProtoSpec.HostForm.stateOf (init ++ [inc2]) ((subLog nm (toHostLog (l ++ es))).length + 1)
          (TcpProtoSpec.HostForm.awaitsAt nm (toHostLog (l ++ es) ++ [.conn nm x_tag]))).tcbs at hp
        unfold TcpProtoSpec.HostForm.stateOf at hp
        rw [hcur2] at hp
        dsimp only at hp
        split at hp
        · cases hp
        · split at hp
          · split at hp
            · split at hp <;> cases hp
            · split at hp
              · simp only [List.mem_singleton] at hp; exact hp
              · cases hp
          · simp only [List.mem_singleton] at hp; exact hp
      subst hp_eq
      have hcur1 := TcpLayerTopRecoverable.current_last inc init
      rw [← hlen_sub] at hcur1
      have hmem_old : inc.pair ∈ (TcpProtoSpec.HostForm.recordAt cs (toHostLog (l ++ es)) nm).tcbs := by
        unfold TcpProtoSpec.HostForm.recordAt TcpProtoSpec.HostForm.stateOf
        rw [hcs_nm, hcur1]
        dsimp only
        have hend0 := hmatch0.not_ended
        change TcpProtoSpec.ended (TcpProtoSpec.proj (TcpProtoSpec.entries (inc.carried ++ inc.own))) = false at hend0
        rw [hend0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hph : TcpProtoSpec.phase inc.agreed (TcpProtoSpec.proj (TcpProtoSpec.entries (inc.carried ++ inc.own))) = .start
        · rw [hph]
          simp only [beq_self_eq_true, ↓reduceIte]
          have hft0 := hready.live
          have hss : row.state = .SynSent := by
            have hpeq := hmatch0.phase_eq
            change TcpProtoSpec.phase inc.agreed (TcpProtoSpec.proj (TcpProtoSpec.entries (inc.carried ++ inc.own))) = rowPhase row at hpeq
            rw [hph] at hpeq
            cases hrs : row.state <;> simp [rowPhase, hrs, HasFourTuple] at hpeq hft0
            · rfl
          have hlive0 := hmatch0.live_sync hft0
          have hnlis : TcpProtoSpec.HostForm.listens (inc.carried ++ inc.own) = false := hlive0.2 hss
          have hact0 : TcpProtoSpec.HostForm.activeOpen (inc.carried ++ inc.own) = true := by
            change TcpProtoSpec.HostForm.activeOpen inc.log = true
            have hcl := hlive0.1
            have hc_ph : TcpProtoSpec.phase inc.agreed (TcpProtoSpec.proj (TcpProtoSpec.entries inc.log)) = .start := hph
            simp only [TcpProtoSpec.connectionLive, hc_ph, bne_self_eq_false, Bool.and_false, Bool.or_false] at hcl
            have hany : (TcpProtoSpec.entries inc.log).any TcpProtoSpec.Entry.openCall = true :=
              (Bool.and_eq_true _ _ |>.mp hcl).1
            have hnl : TcpProtoSpec.HostForm.listens inc.log = false := hnlis
            unfold TcpProtoSpec.HostForm.activeOpen
            unfold TcpProtoSpec.HostForm.listens at hnl
            generalize TcpProtoSpec.entries inc.log = tr at hany hnl ⊢
            unfold TcpProtoSpec.lastCall at hnl ⊢
            induction tr using List.reverseRecOn with
            | nil => simp at hany
            | append_singleton tr e ih =>
              rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.filterMap_cons] at hnl ⊢
              cases e with
              | user t c =>
                cases c with
                | openActive la rb rt => rfl
                | openPassive la => simp at hnl
                | _ =>
                  simp only [List.any_append, List.any_cons, List.any_nil,
                    TcpProtoSpec.Entry.openCall, Bool.or_false] at hany
                  exact ih hany hnl
              | _ =>
                simp only [List.any_append, List.any_cons, List.any_nil,
                  TcpProtoSpec.Entry.openCall, Bool.or_false] at hany
                exact ih hany hnl
          rw [hnlis, hact0]
          simp
        · have hbeq : (TcpProtoSpec.phase inc.agreed (TcpProtoSpec.proj (TcpProtoSpec.entries (inc.carried ++ inc.own))) == .start) = false :=
            beq_false_of_ne hph
          rw [hbeq]
          simp
      have huniq_old := hreads'.2.2.2.1 (toHostLog (l ++ es)).length nm nm' inc.pair (Ne.symm hne_nm)
      rw [List.take_length] at huniq_old
      exact huniq_old hmem_old
  have hci2 : ClockInv mem laws config.receive_bytes key s'' (l ++ es ++ [ev]) := by
    have hclock_eq2 : s''.clock.val = (tcpHostForm config.receive_bytes key).latest (l ++ es ++ [ev]) := by
      have hlat : (tcpHostForm config.receive_bytes key).latest (l ++ es ++ [ev]) =
          (TcpLayerTopTimersChosen.effNow s' now).val := by
        rw [TcpLayerTopTimersReset.latest_append,
          TcpLayerTopTimersReset.latest_singleton _ _ hcond.tx.t (by simp [tcpHostForm, TcpProtoSpec.HostCalls.form, ev, CallsEv.time]),
          hcond.t_eq, ← hci'.clock_eq]
        exact Nat.max_eq_right hclk_le
      rw [hclk'', hlat]
    refine ⟨hs_key.trans hci'.key_eq, hnd, hclock_eq2, ?_, ?_, ?_, ?_, ?_, hs_turn, ?_, ?_, ?_⟩
    · intro e he ta hta
      rw [toHostLog_append, hev_log, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact le_trans (hci'.host_time_le e he ta hta) (by rw [hclk'']; exact hclk_le)
      · simp only [x_tag, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
        rw [← hta, hcond.t_eq, hclk'']
    · rw [hs_ow]; exact hci'.owed_cap_pos
    · rw [hs_ow]; exact hci'.owed_cap_ok
    · rw [hs_ow, hs_ol]; exact hci'.owed_len_le
    · rw [hs_ow, hs_os]; exact hci'.owed_start_lt
    · intro hm; rw [hs_dm] at hm; rw [hs_da, hclk'']; exact le_trans (hci'.deferred_clock hm) hclk_le
    · intro j rj hsj
      by_cases hje : j = at_
      · subst j
        obtain ⟨_, _, _, hsj_row⟩ := hsj
        obtain ⟨_, _, _, hslot'_row⟩ := hslot'
        rw [hslot'_row] at hsj_row
        obtain rfl := Option.some.inj (ok_inj hsj_row)
        rw [hrow'_now, hclk'']
        exact le_trans (hci'.row_now_le at_ row hslot) hclk_le
      · have hsj' : SlotSome mem s' j rj := by
          obtain ⟨c, hc, hb, hr⟩ := hsj
          exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hje).symm.trans hr⟩
        rw [hclk'']
        exact le_trans (hci'.row_now_le j rj hsj') hclk_le
    · rw [hclk'']
      exact unsent_row_hold_clocks hslot hslot' hready.live hready.rto_ge hRows' hci'
        hsent hcore hrow'_eq hs_cnt hs_other hclk_le
  have hslot_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hslot'_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows at_ = ok (some row') := by
    obtain ⟨_, _, _, hr⟩ := hslot'; exact hr
  have hslot_step : SlotStep mem laws s' s'' cs cs' (l ++ es) [ev] hcond.tx.t at_ row row' init inc inc2 := by
    refine ⟨hslot, hslot'_row, hs_cnt, hs_other, hrow'_gen, hcs_nm, by simp [cs', nm],
      fun n hn => by simp [cs', show n ≠ nm from hn], rfl, rfl, rfl, rfl,
      hmatch0, ?_, by rw [hclk'']; exact hclk_le, fun h => by rw [hs_ro]; exact h⟩
    · intro h0 hmem0
      rw [hev_log, List.mem_singleton] at hmem0
      subst hmem0
      exact ⟨x_tag, rfl, rfl, rfl⟩
  have hchanged_pairs : ChangedPairs mem s'' at_ row' := by
    refine ⟨fun j r2 hne hsj hft_r hft2 => ?_, fun j r2 hne hsj hl1 hl2 => ?_, fun i r1 hne hsi hl1 hl2 => ?_⟩
    · change row'.incarnation.ends ≠ r2.ends
      rw [hrow'_ends]
      have hsj' : SlotSome mem s' j r2 := by
        obtain ⟨c, hc, hb, hr⟩ := hsj
        exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hne.symm).symm.trans hr⟩
      exact hRows'.unique_tcb at_ j row r2 hne hslot hsj' hready.live hft2
    · rw [hrow'_bound]; change row'.incarnation.ends.local_port = r2.ends.local_port → _
      rw [hrow'_ends]
      have hsj' : SlotSome mem s' j r2 := by
        obtain ⟨c, hc, hb, hr⟩ := hsj
        exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hne.symm).symm.trans hr⟩
      exact hRows'.unique_listen at_ j row r2 hne hslot hsj' (hrow'_li.mp hl1) hl2
    · rw [hrow'_bound]; change r1.ends.local_port = row'.incarnation.ends.local_port → _
      rw [hrow'_ends]
      have hsi' : SlotSome mem s' i r1 := by
        obtain ⟨c, hc, hb, hr⟩ := hsi
        exact ⟨c, hs_cnt ▸ hc, hb, (hs_other i hne).symm.trans hr⟩
      exact hRows'.unique_listen i at_ r1 row hne hsi' hslot hl1 (hrow'_li.mp hl2)
  have hRows2 : RowsInv mem laws config key s'' cs' (l ++ es ++ [ev]) :=
    rowsInv_after hslot_step hreads' hRows' hreads2 hci2 hcond.changed_rows hchanged_pairs
  have hNB2 : NotBeforeInv mem laws s'' cs' (l ++ es ++ [ev]) :=
    notBefore_after hslot_step hRows' hNB' hcond.changed_nb
  have hDue2 : DueInv mem laws s'' cs' (l ++ es ++ [ev]) :=
    due_after hslot_step hRows' hDue' hcond.changed_due
  have hq2 : HostQueueInv mem laws s'' (l ++ es ++ [ev]) := by
    obtain ⟨ost, host_eq, host_len, host_rep, host_nodup, host_ab1, host_ab2⟩ := hq'.owed_match
    have host_eq2 : TcpProtoSpec.HostCalls.owedState (l ++ es ++ [ev]) = some ost := by
      unfold TcpProtoSpec.HostCalls.owedState at host_eq ⊢
      rw [TcpProtoSpec.HostCalls.owedFrom_append, host_eq]
      simp [TcpProtoSpec.HostCalls.owedFrom, TcpProtoSpec.HostCalls.owedStep, ev]
    obtain ⟨prs, hprs_eq, hprs_nodup, hprs_pend, hprs_mem⟩ := hq'.pending_reports_match
    have hprs_eq2 : TcpProtoSpec.HostCalls.pendingReports (l ++ es ++ [ev]) = some prs := by
      unfold TcpProtoSpec.HostCalls.pendingReports at hprs_eq ⊢
      rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs_eq]
      rfl
    have hslot_back : ∀ j rj, j ≠ at_ → (SlotSome mem s'' j rj ↔ SlotSome mem s' j rj) := by
      intro j rj hne
      constructor
      · intro ⟨c, hc, hb, hr⟩; exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hne).symm.trans hr⟩
      · intro ⟨c, hc, hb, hr⟩; exact ⟨c, hs_cnt.symm ▸ hc, hb, (hs_other j hne).trans hr⟩
    refine ⟨⟨ost, host_eq2, by rw [hs_ol]; exact host_len, ?_, host_nodup, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨prs, hprs_eq2, hprs_nodup, ?_, ?_⟩⟩
    · intro k hk
      rw [hs_ow, hs_os]
      exact host_rep k (by rw [← hs_ol]; exact hk)
    · intro nm0 entry hmem0
      obtain ⟨j, rj, ends0, seqNo0, tos0, hop0, ts_p0, ts_v0, ts_e0, hsj, hrec, hrst, hom⟩ := host_ab1 nm0 entry hmem0
      by_cases hje : j = at_
      · subst j
        obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        refine ⟨at_, row', ends0, seqNo0, tos0, hop0, ts_p0, ts_v0, ts_e0, hslot', ?_, ?_, hom⟩
        · rw [← hrec]; unfold slotRecordId; rw [hrow'_gen]
        · rw [hrow'_reset]; exact hrst
      · exact ⟨j, rj, ends0, seqNo0, tos0, hop0, ts_p0, ts_v0, ts_e0, (hslot_back j rj hje).mpr hsj, hrec, hrst, hom⟩
    · intro j rj ends0 seqNo0 tos0 hop0 ts_p0 ts_v0 ts_e0 hsj hrst
      by_cases hje : j = at_
      · subst j
        obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        rw [hrow'_reset] at hrst
        have hr := host_ab2 at_ row ends0 seqNo0 tos0 hop0 ts_p0 ts_v0 ts_e0 hslot hrst
        simpa only [slotRecordId, hrow'_gen] using hr
      · exact host_ab2 j rj ends0 seqNo0 tos0 hop0 ts_p0 ts_v0 ts_e0 ((hslot_back j rj hje).mp hsj) hrst
    · intro ⟨j, rj, hsj, hst_ne, hcm_ne⟩
      rw [hs_dm]
      apply hq'.deferred_rows_sync
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        exact ⟨at_, row, hslot, fun hc => hst_ne (hrow'_cl.mpr hc), by rw [← hrow'_cm]; exact hcm_ne⟩
      · exact ⟨j, rj, (hslot_back j rj hje).mp hsj, hst_ne, hcm_ne⟩
    · intro j rj hsj hst_ne hcm_ne
      apply List.mem_append_left
      rw [hs_da]
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        simpa only [slotRecordId, hrow'_gen] using
          hq'.deferred_row_logged at_ row hslot (fun hc => hst_ne (hrow'_cl.mpr hc))
            (by rw [← hrow'_cm]; exact hcm_ne)
      · exact hq'.deferred_row_logged j rj ((hslot_back j rj hje).mp hsj) hst_ne hcm_ne
    · rw [hs_dm, hs_ol]; exact hq'.deferred_owed_imp
    · rw [hs_dm]; exact hq'.deferred_mask_bits
    · intro hm; rw [hs_dm] at hm; rw [hs_da]; exact hq'.deferred_at_far hm
    · intro hro j rj hsj
      rw [hs_ro] at hro
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        rw [hrow'_reports]; exact hq'.reports_owed_sound hro at_ row hslot
      · exact hq'.reports_owed_sound hro j rj ((hslot_back j rj hje).mp hsj)
    · intro hao j rj hsj
      rw [hs_ao] at hao
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        rw [hrow'_neg]; exact hq'.advice_owed_sound hao at_ row hslot
      · exact hq'.advice_owed_sound hao j rj ((hslot_back j rj hje).mp hsj)
    · intro j rj hsj
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        have hpend : rowPendingReports row' = rowPendingReports row := by
          unfold rowPendingReports; rw [hrow'_reports]
        rw [hrow'_reports, hpend]
        exact hprs_pend at_ row hslot
      · exact hprs_pend j rj ((hslot_back j rj hje).mp hsj)
    · intro nm0 r0
      rw [hprs_mem nm0 r0]
      constructor
      · intro ⟨j, rj, hsj, hrec, hmem⟩
        by_cases hje : j = at_
        · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
          have hpend : rowPendingReports row' = rowPendingReports row := by
            unfold rowPendingReports; rw [hrow'_reports]
          refine ⟨at_, row', hslot', ?_, ?_⟩
          · rw [← hrec]; unfold slotRecordId; rw [hrow'_gen]
          · rw [hpend]; exact hmem
        · exact ⟨j, rj, (hslot_back j rj hje).mpr hsj, hrec, hmem⟩
      · intro ⟨j, rj, hsj, hrec, hmem⟩
        by_cases hje : j = at_
        · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
          have hpend : rowPendingReports row' = rowPendingReports row := by
            unfold rowPendingReports; rw [hrow'_reports]
          refine ⟨at_, row, hslot, ?_, ?_⟩
          · rw [← hrec]; unfold slotRecordId; rw [hrow'_gen]
          · rw [← hpend]; exact hmem
        · exact ⟨j, rj, (hslot_back j rj hje).mp hsj, hrec, hmem⟩
  have hKept2 : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ es ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent f]) := by
    have hhost2 : (tcpHostForm config.receive_bytes key).Allowed (l ++ es ++ [ev]) := by
      refine ⟨⟨cs', hreads2⟩, ⟨hq2.owed_match.choose, hq2.owed_match.choose_spec.1⟩,
        ⟨hq2.pending_reports_match.choose, hq2.pending_reports_match.choose_spec.1⟩, hnd, ?_, ?_⟩
      · exact TcpProtoSpec.HostCalls.unmatchedIcmpOk_append hRel'.kept.allowed.2.2.2.2.1
          (fun x hx ti e => by
            rw [List.mem_singleton] at hx; subst x; exact fun h => nomatch h)
      · exact TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
    refine TcpLayerTopDataKept.kept_step hRel'.kept hhost2 ?_ ?_ ?_ ?_
    · simp [tcpHostForm, TcpProtoSpec.HostCalls.form, TcpProtoSpec.HostCalls.CallsEv.below,
        Machines.Calls.tookBelow, tcpReading, ev]
    · simp [tcpHostForm, TcpProtoSpec.HostCalls.form, TcpProtoSpec.HostCalls.CallsEv.above,
        Machines.Calls.tookAbove, ev]
    · simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, tcpHostForm, TcpProtoSpec.HostCalls.form,
        TcpProtoSpec.HostCalls.CallsEv.up, ev]
    · simp only [Machines.Calls.downs, List.filterMap_cons, List.filterMap_nil,
        Machines.Calls.Ev.asDown, List.cons_append, List.nil_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, tcpHostForm, TcpProtoSpec.HostCalls.form,
        TcpProtoSpec.HostCalls.CallsEv.down, ev]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      have hbh := build_header_and_len _ _ _ _ row s'.built.plan s'.built
        hready.cold_tx_sound hready.tx_ok hready.built_ok
      have hcast_le : (UScalar.cast UScalarTy.Usize s'.built.plan.text).val ≤ s'.built.plan.text.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
      have hlen_le4 : hd.len.val ≤ 4294967295 := by
        have := hready.len_eq; have := hbh.1; have := hbh.2.2.1; omega
      obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
        TcpLayerTopTimersReset.send_of_owed_fields
          ⟨row.ends, 0#u32, 0#u32, 0#u8, tos, hop, false, 0#u32, 0#u32⟩
          hd.len hlen_le4 hd.requested hrq
      have hpair_eq := hmatch0.pair_eq hready.live
      simp only [tcpReading]
      refine ⟨?_, ?_, hrq_proto, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrq_src, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
      · rw [hrq_dst, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
      · rw [hrq_df, hcond.df_eq]
      · rw [hrq_tos, hcond.ds_eq]
      · intro v hv; rw [hrq_hop] at hv; exact hcond.ttl_eq v hv
      · rw [hrq_tos, hcond.ect_eq]
      · rw [hrq_pay, ← hout'_len, hcond.bytes_eq]; simp
  have hnw2 : NoWireClose (toHostLog (l ++ es ++ [ev])) := by
    refine NoWireClose.appendCalls hRel'.no_wire_close ?_
    rw [hev_log]
    exact NoWireClose.conn (fun _ h => by cases h)
  have hOpen2 : OpenFirstLog (toHostLog (l ++ es ++ [ev])) := by
    refine OpenFirstLog.appendCalls hRel'.open_first ?_
    rw [hev_log]
    exact NoActiveOpen.conn (fun _ _ _ _ impossible => by cases impossible)
  have hRel2 : TcpTopRel mem laws config key s'' (l ++ es ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent f]) :=
    ⟨hKept2, hci2, hq2, ⟨cs', hreads2, hRows2, hNB2, hDue2⟩, hnw2, hOpen2⟩
  have hAt2 : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) [ev] := by
    intro e he t' ht'
    rw [List.mem_singleton] at he; subst he
    change some hcond.tx.t = some t' at ht'
    rw [← Option.some.inj ht', hcond.t_eq, hclk_eq_form]
  have hOn2 : OnTime (tcpHostForm config.receive_bytes key) (l ++ es) [ev]
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) :=
    unsent_on_time now at_ hclk_le hclk_eq_form hclk'' hci' hreads' hRows' hci2 hq2 hreads2 hRows2
      hslot_step hslot' hcs_nm hmatch0 hmatch2_ex hrow'_gen hrow'_ft hready.live
      hcond.ack_deadlines_live hKept2.allowed.2.2.2.2.1
  exact ⟨hRel2, hAt2, hOn2⟩

end Section4B_UnsentRel

/-! ## Section 5: Exported `timerRowUnsent_of_cond` theorem -/

section Section5_TimerRowUnsent

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}

/-- Conditional assembly discharge for `timerRowUnsent` (in
`TcpLayerTopAssemblyDischarges.lean`): given `HostLinkMtuZero s'` and the
per-segment `UnsentSentCond` obligations on the concrete chosen row,
`Layer.unsent` succeeds on `.Row at_` and preserves `TcpTopRel`, `At`, and `OnTime`. -/
theorem timerRowUnsent_of_cond
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hsel : s'.prepared = Prepared.Row at_)
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hz : HostLinkMtuZero s')
    (f : Nr)
    (hcond : ∀ {row after row' : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
        {init : List (Inc Msg)} {inc : Inc Msg} {out' : Slice U8} {seg : TcpProtoSpec.Segment}
        {tos : U8} {hop : Option U8} {endSeq : U64} {s'' : Tcp M Bf Rn Rw Ow},
      SlotSome mem s' at_ row →
      TcpLayerTopTimersBurstHost.PreparedRowReady
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len →
      tx_ip_fields
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built.plan = ok (tos, hop) →
      send_of_with row.ends.network hd.len tos hop = ok hd.requested →
      out'.length = hd.len.val →
      TcpProtoSpec.Encodes net⟦row.ends.network⟧ seg ⟪out'.val⟫ →
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val →
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.recv.next.val) →
      seg.data.length = s'.built.plan.text.val →
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 →
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 →
      output.Conn.sent
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (TcpLayerTopTimersChosen.effNow s' now) = ok after →
      SlotSome mem s'' at_ row' →
      TcpLayerTopTimersBurstSent.SentCursor row s'.built.plan after endSeq →
      row' = unsentAfterSent after →
      s''.clock = TcpLayerTopTimersChosen.effNow s' now →
      cs (slotRecordId at_ row) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row inc →
      UnsentSentCond mem laws config key s' s'' cs init l es now at_ row row' inc out' seg tos hop f) :
    ∃ s'' es', (tcpTakes mem).LayerInst.unsent s' now f = ok s'' ∧
      TcpTopRel mem laws config key s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) es' ∧
      OnTime (tcpHostForm config.receive_bytes key) (l ++ es) es'
        ((tcpHostForm config.receive_bytes key).clock (l ++ es) now)
        ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) := by
  obtain ⟨cs, hreads', hRows', hNB', hDue'⟩ := hRel'.witness
  obtain ⟨row, after, row', tos, hop, out', seg, endSeq, s'',
    hslot, hready, htx_ip, hrq, _, hout'_len, henc, hseq, hack, hlen, hsyn, hfin,
    hunsent, hsent, hcore, hslot', hcursor, hrow'_eq, hclk'', hs_other, hs_cnt,
    hs_ow, hs_os, hs_ol, hs_dm, hs_da, hs_ro, hs_ao, _, hturn, hs_key⟩ :=
    unsent_row_written now hd at_ hRel hprep hsel hRel' hz f
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft0⟩ := hRows'.slot_wf at_ row hslot
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, hgl, hmatch0, _⟩ :=
    hft0 hready.live
  have hne_cs : cs (slotRecordId at_ row) ≠ [] := fun h0 => by rw [h0] at hgl; cases hgl
  obtain ⟨init, last, hsplit⟩ := (List.eq_nil_or_concat (cs (slotRecordId at_ row))).resolve_left hne_cs
  rw [List.concat_eq_append] at hsplit
  have hlast : last = inc := by
    rw [hsplit] at hgl; simp at hgl; exact hgl
  have hcs_nm : cs (slotRecordId at_ row) = init ++ [inc] := by rw [hsplit, hlast]
  let cond := hcond hslot hready htx_ip hrq hout'_len henc hseq hack hlen hsyn hfin
    hsent hslot' hcursor hrow'_eq hclk'' hcs_nm hmatch0
  obtain ⟨hRel2, hAt2, hOn2⟩ := unsent_row_rel_of_cond now hd at_ hRel' hreads' hRows' hNB' hDue'
    hslot hready hrq hout'_len hsent hcore hrow'_eq hslot' hclk'' hs_other hs_cnt
    hs_ow hs_os hs_ol hs_dm hs_da hs_ro hs_ao hturn hs_key hcs_nm hmatch0 cond
  exact ⟨s'', [CallsEv.unsentSeg (slotRecordId at_ row) inc.pair cond.tx cond.more (tcpIpRefusalOf f)],
    hunsent, hRel2, hAt2, hOn2⟩

end Section5_TimerRowUnsent

#print axioms hostLinkMtuZero_new
#print axioms hostLinkMtuZero_prepare
#print axioms hostLinkMtuZero_too_large_chosen
#print axioms hostLinkMtuZero_unsent
#print axioms refused_chosen_row_eq_unsent_chosen
#print axioms prepare_row_origin
#print axioms prepare_row_buf_bound
#print axioms write_total_of_built
#print axioms sent_total_of_built
#print axioms timerRowUnsent_of_cond

end TcpLayerTopTimersRowUnsent
