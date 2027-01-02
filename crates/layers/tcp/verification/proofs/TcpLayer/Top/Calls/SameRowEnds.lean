import TcpLayer.Effect.Output.ArmDeferredFirst
import TcpLayer.Effect.Output.RefusedAfterSent
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Effect.Tcp.PlanRowWaiter
import TcpLayer.Effect.Tcp.PutOffFirsts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Top.Calls.QuietUnputBase
import TcpLayer.Top.Wake.PutOffOnly

/-! # Preserved row endpoints across egress (`SameRowEnds`)

`SameRowEnds mem nm s₀ s₁`: every open connected row of `nm` in `s₁` was an open connected row of
`nm` in `s₀` with the same endpoints and masked type of service octet. Every egress, unblocking,
pull, settlement, timer, lookup-failure and probe-due call preserves `SameRowEnds`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock
open TcpLayerTopQuietUnput
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s next : Tcp M Bf Rn Rw Ow} {nm : TcpName}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces}

/-! ## Preserved row endpoints across egress (`SameRowEnds`) -/

/-- Every open connected row of `nm` in `s₁` was an open connected row of `nm` in `s₀` with the same
endpoints and masked type of service octet. -/
def SameRowEnds (mem : memory.Memory M Bf Rn Rw Ow) (nm : TcpName)
    (s₀ s₁ : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ row₁, SlotSome mem s₁ nm.row row₁ → row₁.generation = nm.generation →
    HasFourTuple row₁.incarnation.state →
    ∃ row₀, SlotSome mem s₀ nm.row row₀ ∧ row₀.generation = nm.generation ∧
      HasFourTuple row₀.incarnation.state ∧
      row₁.incarnation.ends = row₀.incarnation.ends ∧
      rowTos row₁ = rowTos row₀

theorem SameRowEnds.refl (s : Tcp M Bf Rn Rw Ow) : SameRowEnds mem nm s s :=
  fun row slot gen paired => ⟨row, slot, gen, paired, rfl, rfl⟩

theorem SameRowEnds.trans {s₀ s₁ s₂ : Tcp M Bf Rn Rw Ow}
    (h01 : SameRowEnds mem nm s₀ s₁) (h12 : SameRowEnds mem nm s₁ s₂) :
    SameRowEnds mem nm s₀ s₂ :=
  fun row₂ slot₂ gen₂ paired₂ =>
    let ⟨row₁, slot₁, gen₁, paired₁, ends12, tos12⟩ := h12 row₂ slot₂ gen₂ paired₂
    let ⟨row₀, slot₀, gen₀, paired₀, ends01, tos01⟩ := h01 row₁ slot₁ gen₁ paired₁
    ⟨row₀, slot₀, gen₀, paired₀, ends12.trans ends01, tos12.trans tos01⟩

/-- Per-row preservation of generation, connected endpoints, and masked type of service octet across a
single row write. -/
private def StepEnds {B E : Type} (old row : conn.Conn B E) : Prop :=
  row.generation = old.generation ∧
    (HasFourTuple row.incarnation.state →
      HasFourTuple old.incarnation.state ∧
      row.incarnation.ends = old.incarnation.ends ∧
      rowTos row = rowTos old)

private theorem StepEnds.refl {B E : Type} (row : conn.Conn B E) : StepEnds row row :=
  ⟨rfl, fun h => ⟨h, rfl, rfl⟩⟩

private theorem StepEnds.trans {B E : Type} {a b c : conn.Conn B E}
    (h1 : StepEnds a b) (h2 : StepEnds b c) : StepEnds a c :=
  ⟨h2.1.trans h1.1, fun hc =>
    let ⟨hb, ebc, tbc⟩ := h2.2 hc
    let ⟨ha, eab, tab⟩ := h1.2 hb
    ⟨ha, ebc.trans eab, tbc.trans tab⟩⟩

private theorem StepEnds.of_same {B E : Type} {old row : conn.Conn B E}
    (gen : row.generation = old.generation := by rfl)
    (state : row.incarnation.state = old.incarnation.state := by rfl)
    (ends : row.incarnation.ends = old.incarnation.ends := by rfl)
    (tos : rowTos row = rowTos old := by rfl) : StepEnds old row :=
  ⟨gen, fun h => ⟨state ▸ h, ends, tos⟩⟩

private theorem StepEnds.of_trans_left {B E : Type} {a b c : conn.Conn B E}
    (h : StepEnds b c)
    (gen : b.generation = a.generation := by rfl)
    (state : b.incarnation.state = a.incarnation.state := by rfl)
    (ends : b.incarnation.ends = a.incarnation.ends := by rfl)
    (tos : rowTos b = rowTos a := by rfl) : StepEnds a c :=
  (StepEnds.of_same gen state ends tos).trans h

private theorem StepEnds.of_trans_right {B E : Type} {a b c : conn.Conn B E}
    (h : StepEnds a b)
    (gen : c.generation = b.generation := by rfl)
    (state : c.incarnation.state = b.incarnation.state := by rfl)
    (ends : c.incarnation.ends = b.incarnation.ends := by rfl)
    (tos : rowTos c = rowTos b := by rfl) : StepEnds a c :=
  h.trans (StepEnds.of_same gen state ends tos)

private theorem StepEnds.of_closed {B E : Type} {old row : conn.Conn B E}
    (gen : row.generation = old.generation) (closed : row.incarnation.state = .Closed) :
    StepEnds old row :=
  ⟨gen, fun h => by rw [closed] at h; exact False.elim h⟩

private theorem StepEnds.of_listen {B E : Type} {old row : conn.Conn B E}
    (gen : row.generation = old.generation) (listen : row.incarnation.state = .Listen) :
    StepEnds old row :=
  ⟨gen, fun h => by rw [listen] at h; exact False.elim h⟩

private theorem sameRowEnds_of_rowsRel {s₀ s₁ : Tcp M Bf Rn Rw Ow}
    (rel : RowsRel mem (fun _ => StepEnds) s₀ s₁) : SameRowEnds mem nm s₀ s₁ := by
  intro row₁ slot₁ gen₁ paired₁
  obtain ⟨row₀, slot₀, hGen, hEnds⟩ := rel.back nm.row row₁ slot₁
  obtain ⟨paired₀, eEq, tEq⟩ := hEnds paired₁
  exact ⟨row₀, slot₀, hGen.symm.trans gen₁, paired₀, eEq, tEq⟩

private theorem sameRowEnds_of_rows {s₀ s₁ : Tcp M Bf Rn Rw Ow}
    (sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₁.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₀.rows)
    (sameRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₁.rows nm.row =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.rows nm.row) :
    SameRowEnds mem nm s₀ s₁ :=
  fun row₁ ⟨n, counted, inside, read⟩ gen₁ paired₁ =>
    ⟨row₁, ⟨n, sameCount.symm.trans counted, inside, sameRow.symm.trans read⟩, gen₁, paired₁, rfl, rfl⟩

private theorem sameRowEnds_of_write_slot (laws : TcpStorageLaws mem) {s₀ s₁ : Tcp M Bf Rn Rw Ow}
    {j : Usize} {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s₀.rows j = ok (some row, back))
    (hRows : s₁.rows = back (some row')) (step : StepEnds row row') :
    SameRowEnds mem nm s₀ s₁ :=
  sameRowEnds_of_rowsRel (RowsRel.of_write laws hMut hRows (fun _ => StepEnds.refl) step)

private theorem walkRow_step_ends {B E : Type} (marked : Bool) (row : conn.Conn B E) :
    StepEnds row (TcpLayerTopTimersDeferred.walkRow marked row) := by
  obtain ⟨_, _, shaped⟩ := TcpLayerTopTimersDeferred.walkRow_eq marked row
  rw [shaped]
  exact .of_same

private theorem close_row_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row mid out : conn.Conn B E}
    (run : arrive.Conn.close_row iR iM eR eM mid = ok out) (gen : mid.generation = row.generation) :
    StepEnds row out := by
  rw [TcpEffect.close_row_eq] at run
  obtain rfl := Library.ok_inj run
  exact .of_closed gen rfl

private theorem queue_active_reset_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} (run : user.Conn.queue_active_reset iR iM eR eM row = ok out) :
    StepEnds row out := by
  rw [TcpEffect.queue_active_reset_eq] at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact .of_same
  · obtain rfl := Library.ok_inj run
    exact .of_same

private theorem arm_idle_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} (run : alive.Conn.arm_idle iR iM eR eM row = ok out) :
    StepEnds row out := by
  rw [TcpEffect.arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  exact .of_same

private theorem keep_alive_due_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {now : U64} {out : Bool × conn.Conn B E}
    (run : alive.Conn.keep_alive_due iR iM eR eM row now = ok out) : StepEnds row out.2 := by
  cases (TcpEffect.keep_alive_due_effect iR iM eR eM row now out).mp run with
  | abort _ _ queue delete =>
    obtain ⟨_, _, _, _, _, _, close⟩ := (TcpEffect.delete_timed_out_effect iR iM eR eM _ _ _).mp delete
    exact (queue_active_reset_step_ends queue).trans (close_row_step_ends close rfl)
  | owed => exact .of_same
  | owedAck => unfold TcpEffect.owedAckRow; exact .of_same
  | restart => exact .of_same

private theorem idle_due_rearm_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {now : U64} {out : Bool × conn.Conn B E}
    (run : TcpEffect.IdleDueRearm iR iM eR eM row now out) : StepEnds row out.2 := by
  cases run with
  | keepAlive _ keep arm => exact (keep_alive_due_step_ends keep).trans (arm_idle_step_ends arm)
  | keepAliveClosed _ keep => exact keep_alive_due_step_ends keep
  | noKeepAlive _ arm => exact arm_idle_step_ends arm

private theorem idle_due_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {now : U64} {out : Bool × conn.Conn B E}
    (run : alive.Conn.idle_due iR iM eR eM row now = ok out) : StepEnds row out.2 := by
  cases (TcpEffect.idle_due_effect iR iM eR eM row now out).mp run with
  | quiet => exact .refl row
  | rearm _ _ _ _ arm | answered _ _ _ _ arm => exact idle_due_rearm_step_ends arm
  | close _ _ _ _ _ _ _ _ close => exact close_row_step_ends close rfl

private theorem refresh_cold_mask_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) :
    StepEnds row out := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  exact .of_same

private theorem clear_limited_transmit_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} (run : conn.Conn.clear_limited_transmit iR iM eR eM row = ok out) :
    StepEnds row out := by
  rw [conn.Conn.clear_limited_transmit_eq] at run
  obtain rfl := Library.ok_inj run
  exact .of_same

private theorem passive_back_to_listen_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok out) :
    StepEnds row out := by
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM row out).mp run with
  | mk listen =>
    rw [TcpEffect.listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    unfold TcpLayerPassiveBackToListen.abandon
    split <;> exact .of_listen rfl rfl

private theorem owe_keep_alive_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {now : U64}
    (run : alive.Conn.owe_keep_alive iR iM eR eM row now = ok out) : StepEnds row out := by
  cases (TcpEffect.owe_keep_alive_effect iR iM eR eM row now out).mp run with
  | owed => exact .of_same
  | owedAck => unfold TcpEffect.owedAckRow; exact .of_same
  | restart => exact .of_same

private theorem backoff_waiting_first_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {now : U64} {syn : Bool}
    (run : output.Conn.backoff_waiting_first iR iM eR eM row now syn = ok out) : StepEnds row out := by
  cases (TcpEffect.backoff_waiting_first_effect iR iM eR eM row now syn out).mp run with
  | idle_off => exact .of_same
  | idle_quiet _ _ _ arm _ => exact (arm_idle_step_ends arm).of_trans_left
  | idle_keep_alive _ _ _ firstArm _ owe secondArm =>
    exact (((arm_idle_step_ends firstArm).of_trans_left).trans
      (owe_keep_alive_step_ends owe)).trans (arm_idle_step_ends secondArm)

private theorem retransmit_timeout_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok out) : StepEnds row out := by
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now out).mp run with
  | listen clear _ _ _ _ listen =>
    exact (clear_limited_transmit_step_ends clear).of_trans_left.trans
      (passive_back_to_listen_step_ends listen).of_trans_left
  | close clear _ _ _ _ _ _ _ close =>
    exact (clear_limited_transmit_step_ends clear).of_trans_left.trans (close_row_step_ends close rfl)
  | waitingFirst clear _ _ _ backoff =>
    exact (clear_limited_transmit_step_ends clear).of_trans_left.trans
      (backoff_waiting_first_step_ends backoff).of_trans_left
  | retransmit clear _ _ _ _ _ _ refresh _ _ _ rearm =>
    have hRef := (clear_limited_transmit_step_ends clear).of_trans_left.trans
      (refresh_cold_mask_step_ends refresh).of_trans_left
    cases rearm with
    | keep _ => exact hRef.of_trans_right
    | arm _ arm => exact hRef.trans (arm_idle_step_ends arm).of_trans_left

private theorem tick_retrans_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {now : U64}
    (run : TcpEffect.TickRetransRun iR iM eR eM row now out) : StepEnds row out := by
  cases run with
  | not_due => exact .refl row
  | timeout _ _ timeout => exact retransmit_timeout_step_ends timeout
  | ecn_hold_none _ _ _ _ refresh | ecn_hold_deferred_wait _ _ _ _ _ refresh =>
    exact (refresh_cold_mask_step_ends refresh).of_trans_left
  | ecn_hold_deferred_due _ _ _ _ _ _ refresh timeout =>
    exact (refresh_cold_mask_step_ends refresh).of_trans_left.trans
      (retransmit_timeout_step_ends timeout)

private theorem probe_timeout_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {now : U64} {ended : Bool} (probes : TcpEffect.probing row = true)
    (run : output.Conn.probe_timeout iR iM eR eM row now = ok (ended, out)) : StepEnds row out := by
  rcases TcpEffect.probe_timeout_cases probes run with ⟨-, -, count⟩ | ⟨-, -, rfl⟩
  · cases count with
    | listen _ _ _ _ listen => exact (passive_back_to_listen_step_ends listen).of_trans_left
    | close _ _ _ _ _ _ _ close => exact close_row_step_ends close rfl
  · exact .of_same

private theorem tick_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.tick iR iM eR eM row now = ok out) : StepEnds row out := by
  cases TcpEffect.tick_to_run iR iM eR eM run with
  | quiet => exact .of_same
  | time_wait_close _ _ close => exact close_row_step_ends close rfl
  | fin_wait_2_deleted _ _ _ delete =>
    rw [TcpEffect.flush_and_close_eq] at delete
    exact close_row_step_ends delete rfl
  | idle_closed _ _ _ idle => exact (idle_due_step_ends idle).of_trans_left
  | timers _ _ _ idle retrans tail =>
    have prior := ((idle_due_step_ends idle).of_trans_left).trans (tick_retrans_step_ends retrans)
    cases tail with
    | not_due | persist_due => exact prior.of_trans_right
    | probing _ _ probes tail =>
      cases tail with
      | early => exact prior.of_trans_right
      | ended _ timeout | owed _ timeout =>
        exact (prior.trans (probe_timeout_step_ends probes timeout).of_trans_left).of_trans_right

private theorem seat_syn_iss_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {key : Std.Array U8 32#usize} {micros : Std.U64} {now : U64}
    (run : seat_syn_iss iR iM eR eM row key micros now = ok out) : StepEnds row out := by
  rw [TcpEffect.seat_syn_iss_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨iss, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  cases (TcpEffect.seat_iss_effect iR iM eR eM row iss seated).mp seat <;> exact .of_same

private theorem hold_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.hold iR iM eR eM row now = ok out) : StepEnds row out := by
  cases (TcpEffect.hold_effect iR iM eR eM row now out).mp run with
  | mk arm _ _ =>
    cases (TcpEffect.arm_persist_effect iR iM eR eM row now _).mp arm <;> exact .of_same

private theorem plan_row_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {key : Std.Array U8 32#usize} {micros : Std.U64}
    {built next : output.Built} {now : U64} {result : U8}
    (run : plan_row iR iM eR eM row key micros built now = ok (result, out, next)) : StepEnds row out := by
  have segTail : ∀ {cur : conn.Conn B E} {plan : output.Plan},
      (if plan.seq < cur.incarnation.send.max then do
        let i3 ← lift (arrive.SYN ||| arrive.FIN)
        let i4 ← lift (plan.flags &&& i3)
        let b1 ← output.Conn.probing iR iM eR eM cur
        if (plan.text > 0#u64) || (i4 != 0#u8) || b1 then do
          let b2 ← arrive.Conn.retransmission_allowed iR iM eR eM cur plan.flags now
          if b2 then do
            let o ← output.Conn.build iR iM eR eM cur plan
            match o with
            | none => ok (0#u8, cur, built)
            | some b3 => ok (1#u8, cur, b3)
          else do
            let b3 ← seq.reached cur.incarnation.timers.persist now
            let t ← if b3 then conn.Timers.settle { cur.incarnation.timers with persist := seq.FAR }
              else ok cur.incarnation.timers
            let o ← output.Conn.plan_ack iR iM eR eM { cur with incarnation := { cur.incarnation with timers := t } }
            match o with
            | none => ok (0#u8, { cur with incarnation := { cur.incarnation with timers := t }, owes := false }, built)
            | some ack => do
              let o1 ← output.Conn.build iR iM eR eM { cur with incarnation := { cur.incarnation with timers := t } } ack
              match o1 with
              | none => ok (0#u8, { cur with incarnation := { cur.incarnation with timers := t } }, built)
              | some b4 => ok (1#u8, { cur with incarnation := { cur.incarnation with timers := t } }, b4)
        else do
          let o ← output.Conn.build iR iM eR eM cur plan
          match o with
          | none => ok (0#u8, cur, built)
          | some b2 => ok (1#u8, cur, b2)
      else do
        let o ← output.Conn.build iR iM eR eM cur plan
        match o with
        | none => ok (0#u8, cur, built)
        | some b2 => ok (1#u8, cur, b2)) = ok (result, out, next) → StepEnds cur out := by
    intro cur plan hSeg
    split at hSeg
    · obtain ⟨_, _, hSeg⟩ := Library.bind_ok_inv hSeg
      obtain ⟨_, _, hSeg⟩ := Library.bind_ok_inv hSeg
      obtain ⟨_, _, hSeg⟩ := Library.bind_ok_inv hSeg
      split at hSeg
      · obtain ⟨_, _, hSeg⟩ := Library.bind_ok_inv hSeg
        split at hSeg
        · obtain ⟨o, _, hSeg⟩ := Library.bind_ok_inv hSeg
          cases o <;> (have ⟨_, hOut, _⟩ := ok_triple_inj hSeg; subst hOut; exact .refl cur)
        · obtain ⟨_, _, hSeg⟩ := Library.bind_ok_inv hSeg
          obtain ⟨_, _, hSeg⟩ := Library.bind_ok_inv hSeg
          obtain ⟨o, _, hSeg⟩ := Library.bind_ok_inv hSeg
          cases o with
          | none =>
            have ⟨_, hOut, _⟩ := ok_triple_inj hSeg
            subst hOut; exact .of_same
          | some _ =>
            obtain ⟨o1, _, hSeg⟩ := Library.bind_ok_inv hSeg
            cases o1 <;> (have ⟨_, hOut, _⟩ := ok_triple_inj hSeg; subst hOut; exact .of_same)
      · obtain ⟨o, _, hSeg⟩ := Library.bind_ok_inv hSeg
        cases o <;> (have ⟨_, hOut, _⟩ := ok_triple_inj hSeg; subst hOut; exact .refl cur)
    · obtain ⟨o, _, hSeg⟩ := Library.bind_ok_inv hSeg
      cases o <;> (have ⟨_, hOut, _⟩ := ok_triple_inj hSeg; subst hOut; exact .refl cur)
  rw [TcpEffect.plan_row_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨want, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
  have hSeated : StepEnds row seated := by
    cases want
    · simp only [Bool.false_eq_true, ↓reduceIte] at seat
      obtain rfl := Library.ok_inj seat
      exact .of_same
    · simp only [↓reduceIte] at seat
      exact (seat_syn_iss_step_ends seat).of_trans_left
  obtain ⟨resumed, resume, run⟩ := Library.bind_ok_inv run
  have hResumed : StepEnds row resumed := by
    obtain ⟨_, _, rfl⟩ := TcpEffect.resume_wait_shape resume
    exact hSeated.of_trans_right
  obtain ⟨choice, _, run⟩ := Library.bind_ok_inv run
  cases choice with
  | Nothing =>
    have ⟨_, hOut, _⟩ := ok_triple_inj run
    subst hOut
    exact hResumed.of_trans_right
  | Held =>
    obtain ⟨_, held, done⟩ := Library.bind_ok_inv run
    have ⟨_, hOut, _⟩ := ok_triple_inj done
    subst hOut
    exact hResumed.trans (hold_step_ends held).of_trans_left
  | Segment plan =>
    dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, row3⟩, idle, run⟩ := Library.bind_ok_inv run
        rw [uncurry_apply_pair] at run
        have hIdle : StepEnds row row3 := by
          obtain ⟨_, _, _, rfl⟩ := TcpEffect.restart_after_idle_shape iR iM eR eM idle
          exact hResumed.of_trans_right
        split at run
        · have ⟨_, hOut, _⟩ := ok_triple_inj run
          exact hOut ▸ hIdle
        · exact hIdle.trans (segTail run)
      · exact hResumed.trans (segTail run)
    · exact hResumed.trans (segTail run)

private theorem sent_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM row built now = ok out) : StepEnds row out := by
  have again : ∀ {a b : conn.Conn B E} {start text prevMax : U64},
      output.Conn.resent iR iM eR eM a start text prevMax = ok b → StepEnds a b := by
    intro a b start text prevMax hRun
    cases (TcpEffect.resent_effect iR iM eR eM a start text prevMax b).mp hRun <;> exact .of_same
  have chilled : ∀ {a b : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now' : U64},
      output.Conn.sent_cold iR iM eR eM a plan prevMax endSeq now' = ok b → StepEnds a b := by
    intro a b plan prevMax endSeq now' hRun
    have hEq := (TcpLayerTopTimersBurstSent.sent_cold_fields iR iM eR eM _ _ _ _ _ _ hRun).1
    rw [hEq]
    exact .of_same
  match (TcpEffect.sent_effect iR iM eR eM row built now out).mp run with
  | .mk (self1 := s1) (self2 := s2) (self3 := s3) (self4 := s4) (self5 := s5) (self6 := s6) (self7 := s7)
      (resend_run := resend) (idle_run := idle) (end_run := ends) (karn_run := karn) (skip_run := skip) (ack_run := ack)
      (retrans_run := retrans) (syn_fin_cold_run := cold) (tail_run := tail) .. =>
    have h1 : StepEnds row s1 := by
      cases resend with
      | no_resend _ | waits _ _ _ => exact .of_same
      | resent_text _ _ hRun | resent_empty _ _ _ hRun => exact (again hRun).of_trans_left
    have h2 : StepEnds s1 s2 := by
      cases idle with
      | off _ => exact .refl s1
      | on _ hRun => rw [TcpEffect.idle_sent_eq] at hRun; obtain rfl := Library.ok_inj hRun; exact .of_same
    have h3 : StepEnds s2 s3 := by
      cases ends with
      | plain _ _ | syn_only _ _ _ _ _ => exact .refl s2
      | with_fin _ _ _ _ _ hRun _ _ =>
        obtain ⟨same, step, -⟩ := TcpLayerTopTimersBurstSent.after_fin_sent_fields iR iM eR eM _ _ hRun
        refine ⟨by rw [same], fun hFour => ⟨?_, by rw [same], by rw [same]; rfl⟩⟩
        rcases step with hEq | ⟨hOld, _⟩ | ⟨hOld, _⟩ | ⟨hOld, _⟩
        · exact hEq ▸ hFour
        all_goals rw [hOld]; trivial
    have h4 : StepEnds s3 s4 := by
      cases karn with
      | skip _ => exact .refl s3
      | karn _ hRun =>
        have hEq := TcpLayerTopTimersBurstSent.sent_karn_fields iR iM eR eM _ _ _ _ _ _ hRun
        rw [hEq]
        exact .of_same
    obtain ⟨_, rfl, -⟩ := TcpLayerTopTimersBurstSent.sent_skip_next skip
    have h5 : StepEnds s4 s5 := by
      cases ack with
      | no_ack _ => exact .of_same
      | ack_syn _ _ hRun =>
        cases (TcpEffect.offered_syn_effect iR iM eR eM _ _ _).mp hRun
        exact .of_same
      | ack _ _ hRun =>
        cases (TcpEffect.offered_effect iR iM eR eM _ _ _).mp hRun
        exact .of_same
    have h6 : StepEnds s5 s6 := by
      cases retrans with
      | skip _ | empty _ _ _ | text_hot _ _ _ _ => exact .of_same
      | text_cold _ _ _ _ hRun => exact ((chilled hRun).of_trans_left).of_trans_right
    have h7 : StepEnds s6 s7 := by
      cases cold with
      | skip _ => exact .refl s6
      | cold _ _ _ hRun => exact chilled hRun
    have h8 : StepEnds s7 out := by
      match tail with
      | .mk (unsent := unsent) (self8 := s8) (self9 := s9) (moreText := more) _ armed settled _ =>
        have timed {changed} : StepEnds s7 (TcpEffect.sentPersist s7 built.plan unsent now changed).1 := by
          unfold TcpEffect.sentPersist; split_ifs <;> exact .of_same
        have a8 : StepEnds s7 s8 := by
          cases armed with
          | off _ => exact timed
          | on _ hRun => exact timed.trans (arm_idle_step_ends hRun).of_trans_left
        have a9 : StepEnds s8 s9 := by cases settled <;> exact .of_same
        have a10 : StepEnds s9 (TcpEffect.sentFinalRow s9 more) := by
          unfold TcpEffect.sentFinalRow; split <;> exact .of_same
        exact (a8.trans a9).trans a10
    exact ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8

private theorem refused_after_sent_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {plan : output.Plan}
    (run : output.Conn.refused_after_sent iR iM eR eM row plan = ok out) : StepEnds row out := by
  cases TcpEffect.refused_after_sent_to_run iR iM eR eM run <;> exact .of_same

private theorem arm_deferred_first_step_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {plan : output.Plan} {now : U64}
    (run : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok out) : StepEnds row out := by
  rw [TcpEffect.arm_deferred_first_eq] at run
  obtain rfl := Library.ok_inj run
  split <;> exact .of_same

private theorem prepareSteps_stepEnds {t : U64} : PrepareSteps mem t StepEnds where
  toRowSteps := ⟨fun _ => StepEnds.refl, fun h1 h2 => h1.trans h2⟩
  walked := walkRow_step_ends
  ticked _ _ := tick_step_ends
  planned _ := plan_row_step_ends
  reset _ _ _ := .of_same

private theorem of_clear_deferred_ends (laws : TcpStorageLaws mem)
    (run : Tcp.clear_deferred mem s = ok next) : SameRowEnds mem nm s next := by
  have cleared := run
  rw [TcpEffect.Tcp.clear_deferred_eq] at run
  simp only [lift, bind_ok] at run
  split at run
  · obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact sameRowEnds_of_rowsRel
      (RowsRel.of_clear_deferred laws (fun marked row => walkRow_step_ends marked row) counted cleared)
  · obtain rfl := Library.ok_inj run
    exact .refl s

theorem SameRowEnds.of_prepare (laws : TcpStorageLaws mem) {now : U64} {header}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (header, next)) :
    SameRowEnds mem nm s next :=
  sameRowEnds_of_rowsRel
    (prepareSteps_stepEnds.prepare (laws := laws) (RowsRel.of_rows (fun _ => StepEnds.refl) rfl) run).1

theorem SameRowEnds.of_unblocked (laws : TcpStorageLaws mem)
    (run : (tcpTakes mem).LayerInst.unblocked s = ok next) : SameRowEnds mem nm s next := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok next at run
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run
  split at run
  · exact of_clear_deferred_ends laws run
  · obtain rfl := Library.ok_inj run; exact .refl s

theorem SameRowEnds.of_failed_v6 (laws : TcpStorageLaws mem) {now : U64} {token : U128}
    (run : (tcpTakes mem).LayerInst.failed_v6 s now token = ok next) : SameRowEnds mem nm s next := by
  have run' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s now token =
      ok next := run
  obtain ⟨sameCount, reads⟩ := TcpLayerTop.failed_v6_rows laws.rows run'
  intro row₁ ⟨n, counted, inside, read⟩ gen₁ paired₁
  rw [reads nm.row] at read
  obtain ⟨old, priorRead, rfl⟩ : ∃ old,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some old) ∧
      row₁ = (if token ≠ 0#u128 ∧ old.incarnation.wait_v6 = token then
        TcpEffect.failedResolutionRow old else old) := by
    obtain ⟨o, _, hRead, _⟩ := laws.rows.1 s.rows nm.row
    rw [hRead, bind_ok] at read
    cases o with
    | none => cases Library.ok_inj read
    | some old => exact ⟨old, hRead, (Option.some.inj (Library.ok_inj read)).symm⟩
  have prior : SlotSome mem s nm.row old := ⟨n, sameCount.symm.trans counted, inside, priorRead⟩
  by_cases hHit : token ≠ 0#u128 ∧ old.incarnation.wait_v6 = token
  · rw [ite_eq_left hHit] at gen₁ paired₁ ⊢
    unfold TcpEffect.failedResolutionRow at gen₁ paired₁ ⊢
    exact ⟨old, prior, gen₁, paired₁, rfl, rfl⟩
  · rw [ite_eq_right hHit] at gen₁ paired₁ ⊢
    exact ⟨old, prior, gen₁, paired₁, rfl, rfl⟩

theorem SameRowEnds.of_pull (laws : TcpStorageLaws mem) {now : U64} {up}
    (run : (tcpTakes mem).pull s now = ok (up, next)) : SameRowEnds mem nm s next :=
  sameRowEnds_of_rowsRel ((RowsRel.of_pull laws run).mono fun _ _ _ ⟨_, hEq⟩ => by
    subst hEq; exact .of_same)

private theorem SameRowEnds.of_settle_alone (laws : TcpStorageLaws mem) {at_ : Usize} {did : Bool}
    (run : Tcp.settle mem s at_ = ok (did, next)) : SameRowEnds mem nm s next := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o, _, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .refl s
  | some _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .refl s
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      have clearTail : ∀ {s1 : Tcp M Bf Rn Rw Ow},
          (do
            let (p, b2) ←
              match s1.prepared with
              | Prepared.Nothing => ok (Prepared.Nothing, false)
              | Prepared.Reset => ok (Prepared.Reset, false)
              | Prepared.Row p1 => do
                  let b3 ← if p1 = at_ then ok true else ok false
                  ok (s1.prepared, b3)
            let p1 ← if b2 then ok Prepared.Nothing else ok p
            let (o1, row_mut_back) ←
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_
            match o1 with
            | none =>
              let t1 := row_mut_back none
              ok (true, { s1 with rows := t1, prepared := p1 })
            | some row1 =>
              let row2 ← conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst row1
              let t1 := row_mut_back (some row2)
              ok (true, { s1 with rows := t1, prepared := p1 })) = ok (did, next) →
          SameRowEnds mem nm s1 next := by
        intro s1 hTail
        obtain ⟨⟨_, _⟩, _, hTail⟩ := Library.bind_ok_inv hTail
        simp only [uncurry_apply_pair] at hTail
        obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
        obtain ⟨⟨o1, back⟩, hMut, hTail⟩ := Library.bind_ok_inv hTail
        simp only [uncurry_apply_pair] at hTail
        cases o1 with
        | none =>
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTail
          have hSame := laws.rows.2.2.2 _ _ _ hMut
          exact sameRowEnds_of_rows (congrArg _ hSame)
            (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row) hSame)
        | some row1 =>
          obtain ⟨row2, hReset, hTail⟩ := Library.bind_ok_inv hTail
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTail
          obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s1.rows at_ row1 back hMut row2
          by_cases here : nm.row = at_
          · intro found ⟨_, _, _, hFound⟩ _ paired_
            rw [reads nm.row, ite_eq_left here] at hFound
            obtain rfl := Option.some.inj (Library.ok_inj hFound)
            rw [reset_closed_in_place_state (mem := mem) hReset] at paired_
            exact False.elim paired_
          · exact sameRowEnds_of_rows sameCount ((reads nm.row).trans (ite_eq_right here))
      split at run
      · exact clearTail run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        dsimp only at run
        split at run
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          exact .refl s
        · obtain ⟨s1, hFlush, run⟩ := Library.bind_ok_inv run
          have h1 : SameRowEnds mem nm s s1 := by
            cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s1).mp hFlush with
            | vacant slot =>
              have hSame := laws.rows.2.2.2 _ _ _ slot
              exact sameRowEnds_of_rows (congrArg _ hSame)
                (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row) hSame)
            | quiet slot _ =>
              exact sameRowEnds_of_write_slot laws slot rfl (.refl _)
            | owed slot _ owe =>
              obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
              exact sameRowEnds_of_write_slot laws slot rfl .of_same
          exact h1.trans (clearTail run)

/-- Other memory in a row leaves its ends. -/
theorem SameRowEnds.of_refitted {at_ : Usize} (step : Refitted mem at_ s next) : SameRowEnds mem nm s next :=
  sameRowEnds_of_rowsRel (step.rows.mono fun _ _ _ same => by rcases same with rfl | ⟨-, _, _, _, rfl⟩ <;> exact .of_same)

theorem SameRowEnds.of_settle (laws : TcpStorageLaws mem) {at_ : Usize} {did : Bool}
    (run : settleWith mem memoryOf s at_ sizes = ok (did, next)) : SameRowEnds mem nm s next := by
  rcases settleWith_cases laws run with ⟨-, rfl, -⟩ | ⟨_, settle, rfl | ⟨-, step⟩⟩ | ⟨-, -, -, step⟩
  · exact .refl _
  · exact .of_settle_alone laws settle
  · exact (SameRowEnds.of_settle_alone laws settle).trans (.of_refitted step)
  · exact .of_refitted step

theorem SameRowEnds.of_learned {lesson}
    (run : (TcpLayerTopJoin.tcpLearns mem).learned s = ok (lesson, next)) : SameRowEnds mem nm s next := by
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((TcpLayerTopJoin.learned_eq mem s).symm.trans run)
  exact .refl s

theorem SameRowEnds.of_probe_due {now : U64} {proto notice answer}
    (run : (tcpTakes mem).arrive s now (.ProbeDue proto notice) = ok (answer, next)) :
    SameRowEnds mem nm s next := by
  change Tcp.arrive_ready mem s now (.ProbeDue proto notice) = ok (answer, next) at run
  rw [TcpEffect.Tcp.arrive_ready_eq, TcpEffect.Tcp.arrive_slow_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  have eq := rows_of_step_clock clock
  exact sameRowEnds_of_rows (congrArg _ eq)
    (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row) eq)

theorem SameRowEnds.of_held_text_waits (laws : TcpStorageLaws mem) {now : U64}
    (run : Tcp.held_text_waits mem s now = ok next) : SameRowEnds mem nm s next := by
  cases untimed : s.text_untimed with
  | false =>
    obtain rfl := Library.ok_inj (((TcpEffect.held_text_waits_effect mem).mpr (.timed untimed)).symm.trans run)
    exact .refl s
  | true =>
    exact sameRowEnds_of_rowsRel ((held_text_waits_walked laws untimed run).mono fun _ _ _ held => by
      obtain ⟨_, _, _, _, _, _, _, _, -, -, rfl⟩ := held.frame
      exact .of_same)

theorem SameRowEnds.of_waiting_for_v6 (laws : TcpStorageLaws mem) {token : U128}
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok next) : SameRowEnds mem nm s next :=
  sameRowEnds_of_rowsRel
    (RowsRel.of_marked (R := StepEnds) laws (fun _ => .refl _) (fun _ => .of_same) run)

theorem SameRowEnds.of_grow_sent (laws : TcpStorageLaws mem) {chosen : Prepared}
    (run : Tcp.grow_sent mem s chosen = ok next) : SameRowEnds mem nm s next :=
  sameRowEnds_of_rowsRel ((RowsRel.of_grow_sent laws run).mono fun _ _ _ ⟨_, _, _, same⟩ => same ▸ .of_same)

theorem SameRowEnds.of_written (laws : TcpStorageLaws mem) {now : U64} {out out' : Slice U8}
    (run : Tcp.write_chosen mem s now out = ok (next, out')) : SameRowEnds mem nm s next := by
  rw [TcpEffect.Tcp.write_chosen_eq] at run
  obtain ⟨⟨_, clocked⟩, clockRun, run⟩ := Library.bind_ok_inv run
  have eqClock := rows_of_step_clock clockRun
  have hClock : SameRowEnds mem nm s clocked :=
    sameRowEnds_of_rows (congrArg _ eqClock)
      (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row) eqClock)
  simp only [uncurry_apply_pair] at run
  refine hClock.trans ?_
  split at run
  · obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
    exact .refl clocked
  · obtain ⟨⟨_, _⟩, reset, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
    obtain ⟨_, s1, taken, shape⟩ := TcpEffect.write_reset_frame reset
    obtain ⟨_, _, _, -, rfl⟩ := TcpEffect.Tcp.take_owed_shape taken
    rcases shape with rfl | rfl <;> exact .refl clocked
  · rename_i j
    obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨table, _⟩, hWrite, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have hRows : next.rows = table := by split at run <;> (obtain ⟨rfl, _⟩ := Library.ok_pair_inj run; rfl)
    cases slot with
    | none =>
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj hWrite
      have hSame := laws.rows.2.2.2 _ _ _ hMut
      exact sameRowEnds_of_rows (by rw [hRows, hSame]) (by rw [hRows, hSame])
    | some row =>
      obtain ⟨⟨_, _⟩, _, hWrite⟩ := Library.bind_ok_inv hWrite
      simp only [uncurry_apply_pair] at hWrite
      split at hWrite
      · obtain ⟨_, _, hWrite⟩ := Library.bind_ok_inv hWrite
        obtain ⟨conn1, hSent, hWrite⟩ := Library.bind_ok_inv hWrite
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hWrite
        exact sameRowEnds_of_write_slot laws hMut hRows (sent_step_ends hSent).of_trans_left
      · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hWrite
        exact sameRowEnds_of_write_slot laws hMut hRows (.refl row)

theorem SameRowEnds.of_emit (laws : TcpStorageLaws mem) {now : U64} {out out' : Slice U8}
    (run : (tcpTakes mem).LayerInst.emit s now out = ok (next, out')) : SameRowEnds mem nm s next := by
  obtain ⟨_, write, grow⟩ := TcpEffect.Tcp.layer_emit_ok.mp run
  exact (SameRowEnds.of_written laws write).trans (.of_grow_sent laws grow)

theorem SameRowEnds.of_deferred (laws : TcpStorageLaws mem) {now : U64}
    (run : (tcpTakes mem).LayerInst.deferred s now = ok next) : SameRowEnds mem nm s next :=
  sameRowEnds_of_rowsRel ((RowsRel.of_deferred laws run).mono fun _ old row hRel => by
    rcases hRel with rfl | ⟨-, armed, hArm, rfl⟩
    · exact .refl row
    · refine (arm_deferred_first_step_ends hArm).trans ?_
      unfold TcpLayerTopTimersChosen.deferRow
      exact .of_same)

theorem SameRowEnds.of_run_timers (laws : TcpStorageLaws mem) {now : U64}
    (run : Tcp.run_timers mem s now = ok next) : SameRowEnds mem nm s next := by
  obtain ⟨_, _, _, _, _, _, free, putOff, told, clock, -, walk⟩ := TcpEffect.run_timers_ran mem run
  have drained := TcpEffect.put_off_firsts_ran mem (P := SameRowEnds mem nm s) putOff (.of_unblocked laws free)
    (fun _ held => held)
    (fun held offered put => (held.trans (.of_prepare laws offered)).trans (.of_deferred laws put))
    fun held offered => held.trans (.of_prepare laws offered)
  have rows := rows_of_step_clock clock
  have ready := (drained.trans (.of_unblocked laws told)).trans (sameRowEnds_of_rows (congrArg _ rows)
    (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row) rows))
  refine walk (SameRowEnds mem nm s) ready fun at_ cur after _ step hCur => hCur.trans ?_
  unfold TcpEffect.timersAt at step
  obtain ⟨⟨slot, back⟩, hMut, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases slot with
  | none =>
    obtain rfl := Library.ok_inj step
    have hSame := laws.rows.2.2.2 _ _ _ hMut
    exact sameRowEnds_of_rows (congrArg _ hSame)
      (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row) hSame)
  | some row =>
    obtain ⟨⟨⟨_, _⟩, left⟩, hRow, step⟩ := Library.bind_ok_inv step
    obtain rfl := Library.ok_inj step
    refine sameRowEnds_of_write_slot laws hMut rfl ?_
    unfold TcpEffect.rowTimers at hRow
    obtain ⟨⟨⟨_, _⟩, ticked⟩, hTickIf, hRow⟩ := Library.bind_ok_inv hRow
    simp only [uncurry_apply_pair] at hRow
    obtain ⟨⟨_, left'⟩, hEnd, hRow⟩ := Library.bind_ok_inv hRow
    simp only [uncurry_apply_pair] at hRow
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj hRow
    have hTickStep : StepEnds row ticked := by
      split at hTickIf
      · rw [TcpEffect.tick_if_not_deferred_eq] at hTickIf
        split at hTickIf
        · obtain ⟨row1, hTick, hTickIf⟩ := Library.bind_ok_inv hTickIf
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTickIf
          exact tick_step_ends hTick
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTickIf
          exact .refl row
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTickIf
        exact .refl row
    have hEndStep : StepEnds ticked left' := by
      rw [TcpEffect.end_half_open_eq] at hEnd
      split at hEnd
      · obtain ⟨ended, hDel, hEnd⟩ := Library.bind_ok_inv hEnd
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj hEnd
        obtain ⟨_, _, _, -, -, -, hClose⟩ :=
          (TcpEffect.delete_timed_out_effect _ _ _ _ ticked .UserTimeout ended).mp hDel
        exact close_row_step_ends hClose rfl
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hEnd
        exact .refl ticked
    exact hTickStep.trans hEndStep

theorem SameRowEnds.of_unsent_chosen (laws : TcpStorageLaws mem) {now : U64}
    (run : Tcp.unsent_chosen mem s now = ok next) : SameRowEnds mem nm s next := by
  rw [TcpEffect.Tcp.unsent_chosen_eq] at run
  obtain ⟨⟨_, clocked⟩, clockRun, run⟩ := Library.bind_ok_inv run
  have eqClock := rows_of_step_clock clockRun
  have hClock : SameRowEnds mem nm s clocked :=
    sameRowEnds_of_rows (congrArg _ eqClock)
      (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row) eqClock)
  simp only [uncurry_apply_pair] at run
  refine hClock.trans ?_
  split at run
  · obtain rfl := Library.ok_inj run
    exact .refl clocked
  · obtain ⟨⟨_, s2⟩, taken, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := Library.ok_inj run
    obtain ⟨_, _, _, -, rfl⟩ := TcpEffect.Tcp.take_owed_shape taken
    exact .refl clocked
  · rename_i j
    obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨table, hWrite, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have hRows : next.rows = table := by split at run <;> (obtain rfl := Library.ok_inj run; rfl)
    cases slot with
    | none =>
      obtain rfl := Library.ok_inj hWrite
      have hSame := laws.rows.2.2.2 _ _ _ hMut
      exact sameRowEnds_of_rows (by rw [hRows, hSame]) (by rw [hRows, hSame])
    | some row =>
      obtain ⟨_, _, hWrite⟩ := Library.bind_ok_inv hWrite
      obtain ⟨conn1, hSent, hWrite⟩ := Library.bind_ok_inv hWrite
      obtain ⟨conn2, hRefused, hWrite⟩ := Library.bind_ok_inv hWrite
      obtain rfl := Library.ok_inj hWrite
      exact sameRowEnds_of_write_slot laws hMut hRows
        ((sent_step_ends hSent).of_trans_left.trans (refused_after_sent_step_ends hRefused))

theorem SameRowEnds.of_unsent (laws : TcpStorageLaws mem) {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (run : (tcpTakes mem).LayerInst.unsent s now why = ok next) : SameRowEnds mem nm s next := by
  obtain ⟨_, run, grow⟩ := TcpEffect.Tcp.layer_unsent_ok.mp run
  refine SameRowEnds.trans ?_ (.of_grow_sent laws grow)
  unfold TcpEffect.Tcp.refusedChosen at run
  cases why with
  | Arguments | NoRoute =>
    dsimp only at run
    split at run
    · exact SameRowEnds.of_deferred laws run
    all_goals exact SameRowEnds.of_unsent_chosen laws run
  | LocalNetwork =>
    dsimp only at run
    exact SameRowEnds.of_unsent_chosen laws run
  | TooLarge _ =>
    dsimp only at run
    rw [TcpEffect.Tcp.too_large_chosen_eq] at run
    split at run
    · exact SameRowEnds.of_unsent_chosen laws run
    · exact SameRowEnds.of_unsent_chosen laws run
    · obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases slot with
      | none =>
        have hSame := laws.rows.2.2.2 _ _ _ hMut
        have h1 : SameRowEnds mem nm s { s with rows := back none } :=
          sameRowEnds_of_rows (congrArg _ hSame)
            (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row) hSame)
        exact h1.trans (SameRowEnds.of_unsent_chosen laws run)
      | some row =>
        obtain ⟨conn1, hLim, run⟩ := Library.bind_ok_inv run
        obtain ⟨sm, cg, pm, ow, rfl, -⟩ := TcpLayerTopTimersBurst.segment_limit_written hLim
        have hStep : StepEnds row (TcpLayerTopTimersBurst.segmentWritten row sm cg pm ow) := .of_same
        split at run
        · obtain ⟨⟨_, s1⟩, clockRun, run⟩ := Library.bind_ok_inv run
          obtain rfl := Library.ok_inj run
          have eqClock := rows_of_step_clock clockRun
          exact (sameRowEnds_of_write_slot laws hMut rfl hStep).trans
            (sameRowEnds_of_rows (congrArg _ eqClock)
              (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row) eqClock))
        · exact (sameRowEnds_of_write_slot laws hMut rfl hStep).trans (SameRowEnds.of_unsent_chosen laws run)
  | AddressUnreachable6 =>
    dsimp only at run
    obtain ⟨⟨table, prep, rep⟩, hMark, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have h1 : SameRowEnds mem nm s { s with rows := table, prepared := prep, reports_owed := rep } := by
      split at hMark
      · obtain ⟨rfl, rfl, rfl⟩ := ok_triple_inj hMark; exact .refl s
      · obtain ⟨rfl, rfl, rfl⟩ := ok_triple_inj hMark; exact .refl s
      · obtain ⟨⟨slot, back⟩, hMut, hMark⟩ := Library.bind_ok_inv hMark
        simp only [uncurry_apply_pair] at hMark
        obtain ⟨⟨rows', rep'⟩, hRow, hMark⟩ := Library.bind_ok_inv hMark
        simp only [uncurry_apply_pair] at hMark
        obtain ⟨rfl, rfl, rfl⟩ := ok_triple_inj hMark
        cases slot with
        | none =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hRow
          have hSame := laws.rows.2.2.2 _ _ _ hMut
          exact sameRowEnds_of_rows (congrArg _ hSame)
            (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row) hSame)
        | some conn =>
          obtain ⟨conn1, hFail, hRow⟩ := Library.bind_ok_inv hRow
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hRow
          rw [TcpEffect.conn_resolution_failed_v6_eq] at hFail
          obtain rfl := Library.ok_inj hFail
          exact sameRowEnds_of_write_slot laws hMut rfl (by
            unfold TcpEffect.failedResolutionRow; exact .of_same)
    exact h1.trans (SameRowEnds.of_unsent_chosen laws run)

end TcpTop
