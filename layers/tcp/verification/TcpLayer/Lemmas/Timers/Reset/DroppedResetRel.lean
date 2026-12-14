import FictionetLayerTcp
import RfcFormTcpReading
import StorageLaws
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore

/-! # A reset deferred at the clock's ceiling is dropped

`Tcp::deferred_chosen` on a prepared reset at the clock's ceiling
(`now >= FAR - 1`) takes the head owed reply off the queue, as
`Tcp::unsent_chosen` does (`deferred_chosen_reset_ceiling`): no later time
comes to send it. The call logs `CallsEv.droppedReply` at the clock,
`2^64 - 2`, and nothing crosses for it beyond the "later" itself.

`dropped_reset_rel` keeps `TcpTopRel` across that call and gives the facts
the `TcpTopInvPlus` lifts read: the row table, the generation and the
stepped clock, the host log, and recoverability back to the log before.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersReset

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Dropped

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `Layer.deferred` on a prepared reset at the clock's ceiling: the head
owed reply is dropped and logged as `droppedReply` at the clock. -/
theorem dropped_reset_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hp : s.prepared = Prepared.Reset)
    (hpos : 0 < s.owed_len.val)
    (hceil : seq.FAR.val - 1 ≤ (effNow s now).val) :
    ∃ s'', (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s'' (l ++ [.droppedReply (effNow s now).val]) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        [.droppedReply (effNow s now).val] ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l
        [.droppedReply (effNow s now).val]
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
      s''.rows = s.rows ∧ s''.generation = s.generation ∧ s''.clock = effNow s now ∧
      toHostLog (l ++ [.droppedReply (effNow s now).val]) = toHostLog l ∧
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable
          (l ++ [.droppedReply (effNow s now).val])
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest
            (l ++ [.droppedReply (effNow s now).val])) →
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)) := by
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  let s1 := stepped s now
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_prep : s1.prepared = Prepared.Reset := by unfold s1 stepped; split <;> exact hp
  have hs1_rows : s1.rows = s.rows := by unfold s1 stepped; split <;> rfl
  have hs1_pop : popDeferredAt s1 = popDeferredAt s := by unfold popDeferredAt; rw [hs1_dm, hs1_da]
  have hstart1 : s1.owed_start.val < ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_os]; exact hci.owed_start_lt
  have hlen1 : s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_ol]; exact hci.owed_len_le
  have hpos1 : 0 < s1.owed_len.val := by rw [hs1_ol]; exact hpos
  obtain ⟨_, a, d, htake, _, hav, hdv, halt⟩ :=
    take_owed_exact (mem := mem) (laws := laws) s1 hstart1 hlen1 hpos1
  rw [hs1_os, hs1_ow] at hav
  rw [hs1_ol] at hdv
  rw [hs1_ow] at halt
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s1 with
      owed_start := a, owed_len := d,
      deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
      deferred_at := popDeferredAt s,
      prepared := Prepared.Nothing }
  have hdef : (tcpTakes mem).LayerInst.deferred s now = ok s'' := by
    change Tcp.deferred_chosen mem s now = ok s''
    rw [TcpLayerTopTimersChosen.deferred_chosen_reset_ceiling mem s now hp hceil]
    simp only [TcpEffect.Tcp.unsent_chosen_eq]
    rw [step_clock_eq, bind_ok]
    have hsp' : (stepped s now).prepared = Prepared.Reset := hs1_prep
    simp only [uncurry_apply_pair, hsp']
    rw [htake, bind_ok]
    simp only [uncurry_apply_pair, hs1_dm, hs1_pop, s'']
  have heff : (effNow s now).val = 18446744073709551614 := by
    have hlt := TcpLayerStepClock.effNow_lt_far s now hci.clock_lt_far
    have hF : seq.FAR.val = 18446744073709551615 := seq.FAR_val
    omega
  obtain ⟨ost, host_eq, host_len, -, -⟩ := hq.owed_match
  have hrep_ne : ost.replies ≠ [] := by intro h0; rw [h0] at host_len; simp at host_len; omega
  rcases List.exists_cons_of_ne_nil hrep_ne with ⟨entry, rest, hrep_eq⟩
  let ev : CallsEv Msg := .droppedReply (effNow s now).val
  have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
    simp [HostCalls.owedStep, ev, heff, hrep_eq]
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  have hnd : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_append_singleton hci.non_decreasing
      (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) rfl
  obtain ⟨prs, hprs, -⟩ := hq.pending_reports_match
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by simp [toHostLog_append, toHostLog, ev]
  have hKept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
      (l ++ [ev]) h :=
    kept_append_same_host_silent hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
      ⟨{ ost with replies := rest }, by
        unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
      ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
      hnd
  have hback : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ [ev])
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev])) →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) := by
    have hle : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤
        (effNow s now).val := by rw [← hci.clock_eq]; exact hclk_le
    cases entry with
    | reply arr seg bs =>
      exact recoverable_back_of_equiv_own (ev' := .sendReply (effNow s now).val arr seg bs)
        ⟨rfl, rfl⟩ rfl rfl hle rfl
        (fun st hst => by
          rw [host_eq] at hst; obtain rfl := Option.some.inj hst
          simp [HostCalls.owedStep, ev, heff, hrep_eq])
        (fun _ => rfl) (fun _ _ => ⟨(by intro h0; dsimp only [ev] at h0; cases h0), (by intro h0; cases h0)⟩)
    | conn src dst tx more =>
      exact recoverable_back_of_equiv_own (ev' := .sendConnReply (effNow s now).val src dst tx more)
        ⟨rfl, rfl⟩ rfl rfl hle rfl
        (fun st hst => by
          rw [host_eq] at hst; obtain rfl := Option.some.inj hst
          simp [HostCalls.owedStep, ev, heff, hrep_eq])
        (fun _ => rfl) (fun _ _ => ⟨(by intro h0; dsimp only [ev] at h0; cases h0), (by intro h0; cases h0)⟩)
  obtain ⟨hRel'', hAt, hOn⟩ := pop_owed_rel_core (mem := mem) (laws := laws) (config := config) (key := key)
    now a d ev ost entry rest hRel hpos hav hdv halt host_eq hrep_eq hstep
    rfl (by simp [toHostLog, ev]) (fun _ => rfl) hKept' hback
  exact ⟨s'', hdef, hRel'', hAt, hOn, hs1_rows, TcpLayerStepClock.stepped_generation s now,
    stepped_clock s now, hsame, hback⟩

#print axioms dropped_reset_rel

end Dropped

end TcpLayerTopTimersReset
