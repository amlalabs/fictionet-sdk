import Library
import Pool
import FictionetLayerTcp
import RfcRefines
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.SackRecovery
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Tcp.WriteResetFrame
import TcpLayer.Effect.Tcp.File
import TcpLayer.Effect.Tcp.TakeScanned
import TcpLayer.Effect.Tcp.TakeFast
import TcpLayer.Effect.Tcp.TakeFastAckState
import TcpLayer.Effect.Tcp.Take

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerQueue

open TcpLayerArrive (bind_ok_inv ok_inj add_ok sub_ok)
open TcpLayerAcceptable (ok_of_spec)

set_option hygiene false in
macro "finq" : tactic => `(tactic| (have e := (Prod.mk.inj (ok_inj h)).1; subst e; exact hq))
section host
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)

theorem write_reset_queue (s s' : Tcp M Bf Rn Rw Ow) (out out' : Slice U8)
    (hq : HostOk lw s) (h : Tcp.write_reset mem s out = ok (s', out')) : HostOk lw s' := by
  obtain ⟨o, s1, h1, hs⟩ := TcpEffect.write_reset_frame h
  have g := take_owed_queue lw s s1 o hq h1
  rcases hs with rfl | rfl <;> exact g

theorem write_chosen_queue (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (out out' : Slice U8)
    (hq : HostOk lw s) (h : Tcp.write_chosen mem s now out = ok (s', out')) : HostOk lw s' := by
  unfold Tcp.write_chosen at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  split at h
  · finq
  · obtain ⟨⟨s1, o1⟩, h1, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have e := (Prod.mk.inj (ok_inj h)).1
    subst e
    exact write_reset_queue lw s0 s1 out o1 hq h1
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> finq

theorem unsent_chosen_queue (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hq : HostOk lw s) (h : Tcp.unsent_chosen mem s now = ok s') : HostOk lw s' := by
  unfold Tcp.unsent_chosen at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  split at h
  · fins
  · obtain ⟨⟨o, s1⟩, h1, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    rw [← ok_inj h]
    exact take_owed_queue lw s0 s1 o hq h1
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> fins

theorem deferred_chosen_queue (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hq : HostOk lw s) (h : Tcp.deferred_chosen mem s now = ok s') : HostOk lw s' := by
  unfold Tcp.deferred_chosen at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  split at h
  · fins
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · simp only [lift, bind_ok] at h; fins
    · obtain ⟨⟨o, s1⟩, h1, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      rw [← ok_inj h]
      exact take_owed_queue lw s0 s1 o hq h1
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> fins

theorem tick_row_for_take_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64) b s'
    (hq : HostOk lw s) (h : Tcp.tick_row_for_take mem s at' now = ok (b, s')) : HostOk lw s' := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at' now b s').mp h with
  | vacant => exact hq
  | live => exact hq

/-- The row's arrival in a `take_general` run keeps the owed queue well formed. -/
theorem at_row_queue {h h' : Tcp M Bf Rn Rw Ow} {at' : Usize}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {a : Arrived} (hq : HostOk lw h)
    (run : TcpLayerTakeGeneral.AtRow mem h at' n bytes decoded sg ce eff a h') : HostOk lw h' := by
  cases run with
  | refused => exact hq
  | refusedSyn => exact hq
  | @taken _ _ _ h1 _ _ _ _ _ hand arrive =>
    have kept : HostOk lw h1 := by cases hand <;> exact hq
    cases arrive with
    | vacant => exact kept
    | @live _ _ row' back _ _ _ _ _ _ _ _ _ owe =>
      have hp : HostOk lw (if row'.reports.pending
          then { h1 with rows := back (some row'), reports_owed := true }
          else { h1 with rows := back (some row') }) := by
        split <;> exact kept
      cases owe with
      | none => exact hp
      | reset _ _ owe => exact owe_with_ts_queue lw _ _ _ _ _ _ _ _ _ owe hp

/-- `cookie_overflow` keeps the queue: its one write is `queue_owed`. -/
theorem cookie_overflow_queue (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (now : U64) (mtu : U32)
    (r : Option Arrived × Tcp M Bf Rn Rw Ow)
    (h : cookie.Tcp.cookie_overflow mem s n d sg now mtu = ok r) (hq : HostOk lw s) : HostOk lw r.2 := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s n d sg now mtu r).mp h with
  | queued _ _ _ _ _ _ _ queue => exact queue_owed_queue lw _ _ _ queue hq
  | full _ _ _ _ _ _ _ queue => exact queue_owed_queue lw _ _ _ queue hq
  | _ => exact hq

/-- `open_cookie_listener` keeps the queue: it writes one row. -/
theorem open_cookie_listener_queue {s s' : Tcp M Bf Rn Rw Ow} {at' : Usize}
    {n : fictionet_proto_tcp.segment.Network} {d : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32} (hq : HostOk lw s)
    (h : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at' n d sg syns now mtu = ok s') : HostOk lw s' := by
  cases (TcpEffect.open_cookie_listener_effect mem s at' n d sg syns now mtu s').mp h <;> exact hq

theorem take_general_queue (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) a s'
    (hq : HostOk lw s) (h : Tcp.take_general mem s n bytes syns ce now = ok (a, s')) : HostOk lw s' := by
  cases TcpLayerTakeGeneral.to_run mem h with
  | dropped clock _ => exact step_clock_queue lw s _ _ _ hq clock
  | ignored clock _ _ _ => exact step_clock_queue lw s _ _ _ hq clock
  | kept clock _ _ _ found =>
    have hq := step_clock_queue lw s _ _ _ hq clock
    cases found with
    | untaken _ overflow => exact cookie_overflow_queue lw _ _ _ _ _ _ _ overflow hq
    | closed _ overflow _ _ _ _ owe =>
      exact owe_with_ts_queue lw _ _ _ _ _ _ _ _ _ owe (cookie_overflow_queue lw _ _ _ _ _ _ _ overflow hq)
    | cookie _ overflow => exact cookie_overflow_queue lw _ _ _ _ _ _ _ overflow hq
    | row _ tick confirm atRow =>
      exact at_row_queue lw
        (open_cookie_listener_queue lw (tick_row_for_take_queue lw _ _ _ _ _ hq tick) confirm) atRow
    | gone _ tick _ overflow =>
      exact cookie_overflow_queue lw _ _ _ _ _ _ _ overflow (tick_row_for_take_queue lw _ _ _ _ _ hq tick)
    | goneClosed _ tick _ overflow _ _ _ _ _ owe =>
      exact owe_with_ts_queue lw _ _ _ _ _ _ _ _ _ owe
        (cookie_overflow_queue lw _ _ _ _ _ _ _ overflow (tick_row_for_take_queue lw _ _ _ _ _ hq tick))
    | goneCookie _ tick _ overflow =>
      exact cookie_overflow_queue lw _ _ _ _ _ _ _ overflow (tick_row_for_take_queue lw _ _ _ _ _ hq tick)
    | moved _ tick _ confirm atRow =>
      exact at_row_queue lw
        (open_cookie_listener_queue lw (tick_row_for_take_queue lw _ _ _ _ _ hq tick) confirm) atRow

/-- The general path given the caller's row lookup keeps the queue, whatever
the lookup named. -/
theorem take_general_looked_queue (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) (looked : Lookup) a s'
    (hq : HostOk lw s)
    (h : Tcp.take_general_looked mem s n bytes syns ce now 0#u32 looked = ok (a, s')) :
    HostOk lw s' := by
  cases TcpLayerTakeGeneral.looked_to_run mem h with
  | dropped _ => exact hq
  | ignored _ _ _ => exact hq
  | kept _ _ _ found =>
    cases found with
    | untaken _ overflow => exact cookie_overflow_queue lw _ _ _ _ _ _ _ overflow hq
    | closed _ overflow _ _ _ _ owe =>
      exact owe_with_ts_queue lw _ _ _ _ _ _ _ _ _ owe (cookie_overflow_queue lw _ _ _ _ _ _ _ overflow hq)
    | cookie _ overflow => exact cookie_overflow_queue lw _ _ _ _ _ _ _ overflow hq
    | row _ tick confirm atRow =>
      exact at_row_queue lw
        (open_cookie_listener_queue lw (tick_row_for_take_queue lw _ _ _ _ _ hq tick) confirm) atRow
    | gone _ tick _ overflow =>
      exact cookie_overflow_queue lw _ _ _ _ _ _ _ overflow (tick_row_for_take_queue lw _ _ _ _ _ hq tick)
    | goneClosed _ tick _ overflow _ _ _ _ _ owe =>
      exact owe_with_ts_queue lw _ _ _ _ _ _ _ _ _ owe
        (cookie_overflow_queue lw _ _ _ _ _ _ _ overflow (tick_row_for_take_queue lw _ _ _ _ _ hq tick))
    | goneCookie _ tick _ overflow =>
      exact cookie_overflow_queue lw _ _ _ _ _ _ _ overflow (tick_row_for_take_queue lw _ _ _ _ _ hq tick)
    | moved _ tick _ confirm atRow =>
      exact at_row_queue lw
        (open_cookie_listener_queue lw (tick_row_for_take_queue lw _ _ _ _ _ hq tick) confirm) atRow

/-- A conditional that answered `r` took one of its branches. -/
private theorem ite_cases_q {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by simpa [hc] using h⟩
  · exact Or.inr ⟨hc, by simpa [hc] using h⟩

open Lean Elab Tactic Meta in
/-- Split every pair in the context into its two parts. -/
elab "split_pairs_q" : tactic => do
  let rec loop (fuel : Nat) : TacticM Unit := do
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
      let g ← getMainGoal
      let found ← g.withContext do
        for ldecl in (← getLCtx) do
          if ldecl.isImplementationDetail then continue
          let ty ← instantiateMVars ldecl.type
          if ty.isAppOfArity ``Prod 2 then return some ldecl.fvarId
        return none
      match found with
      | none => pure ()
      | some fv =>
        let subgoals ← g.cases fv
        replaceMainGoal (subgoals.toList.map (·.mvarId))
        loop fuel
  loop 16

set_option hygiene false in
/-- Walk `h : <do block> = ok (o, s')` to its exits, each a host whose queue is
the one `hq` reads. -/
local macro "walkq" : tactic => `(tactic| (
  repeat' (first
    | with_reducible (have hp := Library.ok_pair_inj h; obtain ⟨-, rfl⟩ := hp); exact hq
    | with_reducible (have hb := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := hb); split_pairs_q
    | with_reducible (have hi := ite_cases_q h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
    | (have hi := ite_cases_q h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
    | (have hb := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := hb); split_pairs_q
    | (split at h))))

/-- The header-predicted pure ACK on a row in SYN-RECEIVED, FIN-WAIT-1,
CLOSE-WAIT, CLOSING or LAST-ACK keeps the queue: it writes the row table and
`reports_owed` alone. -/
theorem take_fast_ack_state_queue {s0 : Tcp M Bf Rn Rw Ow} {at' : Usize} {bytes : Slice U8}
    {now : U64} {o : Option Arrived} {s' : Tcp M Bf Rn Rw Ow} (hq : HostOk lw s0)
    (h : Tcp.take_fast_ack_state mem s0 at' bytes now = ok (o, s')) : HostOk lw s' := by
  rw [TcpEffect.Tcp.take_fast_ack_state_eq] at h
  rcases ite_cases_q h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact hq
  iterate 12 (obtain ⟨_, _, h⟩ := Library.bind_ok_inv h)
  obtain ⟨⟨o1, bk⟩, hm, -⟩ := Library.bind_ok_inv h
  rw [hm, bind_ok] at h
  cases o1 with
  | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact hq
  | some row => walkq

/-- The header-predicted branch of `take` on one row keeps the queue: it writes
the row table alone. -/
theorem take_fast_queue {s0 : Tcp M Bf Rn Rw Ow} {at' : Usize} {bytes : Slice U8}
    {seq_wire ack_wire w3 w4 : U32} {data_offset header_len : Usize} {flags : U8} {window : U16}
    {now : U64} {o : Option Arrived} {s' : Tcp M Bf Rn Rw Ow} (hq : HostOk lw s0)
    (h : Tcp.take_fast mem s0 at' bytes seq_wire ack_wire w3 w4 data_offset header_len flags window
      now = ok (o, s')) : HostOk lw s' := by
  rw [TcpEffect.Tcp.take_fast_eq] at h
  obtain ⟨⟨o1, bk⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  cases o1 with
  | none => finp
  | some row =>
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    apply ite_ok h
    · intro h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      apply ite_ok h
      · intro h
        iterate 12 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
        apply ite_ok h
        · intro h
          iterate 5 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
          apply ite_ok h
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok h
            · intro h; finp
            · intro h
              iterate 10 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
              apply ite_ok h
              · intro h; finp
              · intro h
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry] at h
                obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry] at h
                apply ite_ok h <;> (intro h; finp)
          · intro h; finp
        · intro h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          apply ite_ok h
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok h
            · intro h; finp
            · intro h
              iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              apply ite_ok h <;> (intro h; finp)
          · intro h; finp
      · intro h; finp
    · intro h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      apply ite_ok h
      · intro h
        refine take_fast_ack_state_queue lw ?_ h
        exact hq
      · intro h; finp

/-- The scan branch of `take` keeps the queue: `file` writes the flow table alone. -/
theorem take_scanned_queue {s0 : Tcp M Bf Rn Rw Ow} {n : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {now : U64} {a : Arrived}
    {s' : Tcp M Bf Rn Rw Ow} (hq : HostOk lw s0)
    (h : Tcp.take_scanned mem s0 n bytes syns now = ok (a, s')) : HostOk lw s' := by
  rw [TcpEffect.Tcp.take_scanned_eq] at h
  iterate 17 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o with
  | none => exact take_general_looked_queue lw _ _ _ _ _ _ _ _ _ hq h
  | some at' =>
    obtain ⟨⟨o1, s2⟩, fast, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have hq := take_fast_queue lw hq fast
    cases o1 with
    | none => exact take_general_looked_queue lw _ _ _ _ _ _ _ _ _ hq h
    | some taken =>
      obtain ⟨b, _, h⟩ := bind_ok_inv h
      apply ite_ok h
      · intro h
        obtain ⟨bucket, _, h⟩ := bind_ok_inv h
        obtain ⟨s3, filed, h⟩ := bind_ok_inv h
        rw [← (Prod.mk.inj (ok_inj h)).2, TcpEffect.file_flows_of_run mem s2 at' bucket filed]
        exact hq
      · intro h; finp

theorem take_queue (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (now : U64) a s'
    (hq : HostOk lw s) (h : Tcp.take mem s n bytes syns now = ok (a, s')) : HostOk lw s' := by
  rw [TcpEffect.Tcp.take_eq] at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  apply ite_ok h
  · intro h
    iterate 24 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    apply ite_ok h
    · intro h
      obtain ⟨o, _, h⟩ := bind_ok_inv h
      cases o with
      | none => exact take_scanned_queue lw hq h
      | some at' =>
        obtain ⟨⟨o1, s2⟩, fast, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        have hq := take_fast_queue lw hq fast
        cases o1 with
        | none => exact take_general_looked_queue lw _ _ _ _ _ _ _ _ _ hq h
        | some taken => finp
    · intro h; exact take_general_looked_queue lw _ _ _ _ _ _ _ _ _ hq h
  · intro h; exact take_general_looked_queue lw _ _ _ _ _ _ _ _ _ hq h

theorem take_with_ce_queue (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) a s'
    (hq : HostOk lw s) (h : Tcp.take_with_ce mem s n bytes syns ce now = ok (a, s')) : HostOk lw s' := by
  rw [TcpLayerTakeWithCe.take_with_ce_eq] at h
  apply ite_ok h
  · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ hq h
  · intro h; exact take_queue lw _ _ _ _ _ _ _ hq h

theorem report_queue (s s' : Tcp M Bf Rn Rw Ow)
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hq : HostOk lw s) (h : Tcp.report mem s e = ok s') : HostOk lw s' := by
  unfold Tcp.report at h
  apply ite_ok h
  · intro h; fins
  · intro h
    obtain ⟨bs, _, h⟩ := bind_ok_inv h
    apply ite_ok h
    · intro h; fins
    · intro h
      obtain ⟨quoted, _, h⟩ := bind_ok_inv h
      apply ite_ok h
      · intro h; fins
      · intro h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨o, _, h⟩ := bind_ok_inv h
        cases o with
        | none => fins
        | some p =>
          obtain ⟨src, dst⟩ := p
          obtain ⟨o1, _, h⟩ := bind_ok_inv h
          cases o1 with
          | none => fins
          | some network =>
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok h
            · intro h; fins
            · intro h
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              -- the octets and shifts of the quoted ports and sequence number
              iterate 26 obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨o2, _, h⟩ := bind_ok_inv h
              cases o2 with
              | none => fins
              | some at' =>
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                obtain ⟨⟨o3, bk⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry] at h
                cases o3 with
                | none => fins
                | some row =>
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  split at h <;> rw [← ok_inj h] <;> exact hq

/-- The trait's `arrive` keeps the queue. -/
theorem arrive_queue (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (b : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) a s'
    (hq : HostOk lw s)
    (h : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem s now b = ok (a, s')) : HostOk lw s' := by
  rw [TcpEffect.Tcp.takes_arrive_eq] at h
  cases b with
  | ProbeDue _ _ =>
    obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have e := (Prod.mk.inj (ok_inj h)).2
    subst e
    exact step_clock_queue lw _ _ _ _ hq hsc
  | Upward u =>
    cases u with
    | Error _ _ =>
      obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      have hq := step_clock_queue lw _ s0 _ _ hq hsc
      obtain ⟨s1, h1, h⟩ := bind_ok_inv h
      have e := (Prod.mk.inj (ok_inj h)).2
      subst e
      exact report_queue lw _ _ _ hq h1
    | Transport _ _ =>
      dsimp only at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨network, _, h⟩ := bind_ok_inv h
      cases network with
      | none =>
        obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        have e := (Prod.mk.inj (ok_inj h)).2
        subst e
        exact step_clock_queue lw _ _ _ _ hq hsc
      | some _ =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        apply ite_ok h
        · intro h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          apply ite_ok h
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            have e := (Prod.mk.inj (ok_inj h)).2
            subst e
            exact take_with_ce_queue lw _ _ _ _ _ _ _ _ hq h1
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            have e := (Prod.mk.inj (ok_inj h)).2
            subst e
            exact take_queue lw _ _ _ _ _ _ _ hq h1
        · intro h
          obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          have e := (Prod.mk.inj (ok_inj h)).2
          subst e
          exact step_clock_queue lw _ _ _ _ hq hsc

theorem flush_row_reset_queue (s s' : Tcp M Bf Rn Rw Ow) (at' : Usize)
    (hq : HostOk lw s) (h : Tcp.flush_row_reset mem s at' = ok s') : HostOk lw s' := by
  unfold Tcp.flush_row_reset at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  split at h
  · fins
  · split at h
    · fins
    · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact owe_with_ts_queue lw _ s' _ _ _ _ _ _ _ h hq

theorem new_queue (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s : Tcp M Bf Rn Rw Ow)
    (h : Tcp.new mem config arenas key = ok (some s)) : HostOk lw s := by
  unfold Tcp.new at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · exact absurd (ok_inj h) (by simp)
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · exact absurd (ok_inj h) (by simp)
    · rw [lw.as_ref, bind_ok] at h
      simp only at h
      split at h
      · exact absurd (ok_inj h) (by simp)
      · rename_i hcond
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          have e := Option.some.inj (ok_inj h)
          subst e
          have hpos : (lw.view arenas.owed).length ≠ 0 := by
            intro z
            apply hcond
            have hz : Slice.len (lw.view arenas.owed) = 0#usize := by
              apply UScalar.eq_of_val_eq
              rw [Slice.len_val, z]
              simp
            simp [hz]
          have h0 : (0#usize).val = 0 := by simp
          show (0#usize).val < (lw.view arenas.owed).length ∧
            (0#usize).val ≤ (lw.view arenas.owed).length
          exact ⟨by omega, by omega⟩
        · exact absurd (ok_inj h) (by simp)

end host
end TcpLayerQueue
