import TcpLayer.Lemmas.Timers.Burst.Host
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts
import TcpLayer.Lemmas.Timers.Tick.Row
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Send.Endpoint
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Data.Ring
import TcpLayer.Lemmas.Frame
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Reading
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Upsert
import TcpLayer.Lemmas.Handshake.Icmp.Specs.HostReads
import TcpLayer.Lemmas.Handshake.Host.Log
import TcpLayer.Lemmas.Data.Cong
import TcpLayer.Lemmas.Data.Kept
import TcpLayer.Lemmas.Timers.Progress
import TcpLayer.Lemmas.Recoverable.ConnLogs
/-! # TcpLayerTopTimersRowUnsent: HostLinkMtuZero kept by every step of the timer pass -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refused_after_sent_eq rowAtClock_same rowAtClock_result_same)
open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)
open TcpLayerTopTimersReset (calls_time_le_clock effNow_eq_clock nonDecreasing_append_singleton)
open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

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
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at h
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

#print axioms hostLinkMtuZero_new

#print axioms hostLinkMtuZero_prepare

#print axioms hostLinkMtuZero_too_large_chosen

#print axioms hostLinkMtuZero_unsent

#print axioms refused_chosen_row_eq_unsent_chosen

end TcpLayerTopTimersRowUnsent
