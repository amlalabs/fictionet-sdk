import StackProofs.Top.Glue.PollEntrySocketSyncSpec
import StackProofs.Top.Glue.PollCachedGuardsCore
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Effect.Tcp.Listen
import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.Arrive.Agree
import TcpLayer.Effect.Arrive.OfferSynWindow
import TcpLayer.Effect.Congestion.Opened
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Top.Join.InPlace.Names
import TcpLayer.Step.RowsInvPlus.ConnRstRowsInvPlusAfter

/-! Dynamic TCP `device_mtu` configuration write (`Tcp.set_device_mtu`) for
`oldMtu ≠ newMtu`:
1. Exact field frame and row/report/queue preservation across `Tcp.set_device_mtu`.
2. Formal separation of row-negotiated MSS (stored on each opened row and
   ignored by `device_mtu` on all non-`Listen` states) vs next-OPEN `device_mtu`
   (read on active OPEN and passive SYN accept), plus the minimal frozen-MTU
   counterexample (`1500#u32` vs `576#u32`).
3. Dynamic-MTU extensions `DynamicClockInv` and `DynamicMtuOpenRelWithSettle`
   (preserving prior RFC events under the MTU effective when produced, leaving
   fixed-MTU `OpenResolutionRelWithSettle` available, plus direct empty-log
   transfer `openResolutionRelWithSettle_empty_set_device_mtu`).

Boundary note: `DynamicMtuOpenRelWithSettle` proves preservation across the
`Tcp.set_device_mtu` write frame cleanly (keeping prior RFC events governed by
`lastLogMtu` while updating live `curMtu := newMtu`). A subsequent normal RFC
event after `curMtu ≠ lastLogMtu` still requires a per-incarnation / per-event
MTU-indexed `HostReads` and `RowMatchesInc`; post-write active and passive
OPEN MSS reads are therefore exposed separately from the write-frame theorem. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_stack
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Valid device MTU and exact `Tcp.set_device_mtu` field frame -/

/-- Valid TCP device IP MTU range matching `ClockInv.device_mtu_range`:
`0` (standalone defaults) or `68..=65535` (IPv4 minimum to 16-bit maximum). -/
def ValidDeviceMtu (mtu : U32) : Prop :=
  mtu = 0#u32 ∨ (68 ≤ mtu.val ∧ mtu.val ≤ 65535)

section FrameAndPreservation

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `Tcp.set_device_mtu` always succeeds and updates only `device_mtu`. -/
theorem tcp_set_device_mtu_eq {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32} :
    Tcp.set_device_mtu mem s newMtu = ok s' ↔ s' = { s with device_mtu := newMtu } := by
  unfold Tcp.set_device_mtu
  exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩

/-- Updating `device_mtu` to its existing value leaves the `Tcp` state equal. -/
theorem tcp_with_device_mtu_self {s : Tcp M Bf Rn Rw Ow} {mtu : U32}
    (h : s.device_mtu = mtu) : { s with device_mtu := mtu } = s := by
  cases s; cases h; rfl

/-- Exact field frame of `Tcp.set_device_mtu`: `device_mtu` becomes `newMtu`, all 19 other fields stay unchanged. -/
theorem tcp_set_device_mtu_frame {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32}
    (run : Tcp.set_device_mtu mem s newMtu = ok s') :
    s'.device_mtu = newMtu ∧ s'.rows = s.rows ∧ s'.generation = s.generation ∧ s'.turn = s.turn ∧
    s'.prepared = s.prepared ∧ s'.built = s.built ∧ s'.reports_owed = s.reports_owed ∧
    s'.advice_owed = s.advice_owed ∧ s'.too_big = s.too_big ∧ s'.deferred_mask = s.deferred_mask ∧
    s'.deferred_at = s.deferred_at ∧ s'.clock = s.clock ∧ s'.flows = s.flows ∧ s'.owed = s.owed ∧
    s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧ s'.key = s.key ∧
    s'.cookies = s.cookies ∧ s'.cookie_sent_at = s.cookie_sent_at ∧ s'.cookie_ack_mtu = s.cookie_ack_mtu := by
  rw [tcp_set_device_mtu_eq] at run; subst run
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Tcp.set_device_mtu` preserves every seated slot and its row verbatim. -/
theorem tcp_set_device_mtu_slotSome_iff {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32}
    (run : Tcp.set_device_mtu mem s newMtu = ok s') (i : Usize) (row : conn.Conn Bf Rn) :
    SlotSome mem s' i row ↔ SlotSome mem s i row := by
  rw [tcp_set_device_mtu_eq] at run; subst run; exact Iff.rfl

/-- Every existing seated row keeps its negotiated MSS, reports, reset, and state across `Tcp.set_device_mtu`. -/
theorem tcp_set_device_mtu_keeps_existing_row_mss
    {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32} {i : Usize} {row : conn.Conn Bf Rn}
    (run : Tcp.set_device_mtu mem s newMtu = ok s') (slot : SlotSome mem s i row) :
    s'.device_mtu = newMtu ∧ ∃ row', SlotSome mem s' i row' ∧ row' = row ∧
      row'.incarnation.agreed.receive_mss = row.incarnation.agreed.receive_mss ∧
      row'.incarnation.agreed.send_mss = row.incarnation.agreed.send_mss ∧
      row'.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      row'.incarnation.send_cold.path_mss = row.incarnation.send_cold.path_mss ∧
      row'.reports = row.reports ∧ row'.reset = row.reset ∧
      row'.incarnation.state = row.incarnation.state :=
  ⟨(tcp_set_device_mtu_frame run).1, row, (tcp_set_device_mtu_slotSome_iff run i row).mpr slot,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Tcp.set_device_mtu` preserves `HostQueueInv` verbatim. -/
theorem tcp_set_device_mtu_keeps_hostQueueInv {laws : TcpStorageLaws mem} {s s' : Tcp M Bf Rn Rw Ow}
    {newMtu : U32} {l : List (CallsEv Msg)}
    (run : Tcp.set_device_mtu mem s newMtu = ok s') (hq : HostQueueInv mem laws s l) :
    HostQueueInv mem laws s' l := by
  rw [tcp_set_device_mtu_eq] at run; subst run
  exact ⟨hq.owed_match, hq.deferred_rows_sync, hq.deferred_row_logged, hq.deferred_tw_live,
    hq.deferred_owed_imp, hq.deferred_mask_bits, hq.deferred_at_far, hq.reports_owed_sound,
    hq.advice_owed_sound, hq.pending_reports_match⟩

/-- `Tcp.set_device_mtu` preserves `WaitersAccounted` verbatim. -/
theorem tcp_set_device_mtu_keeps_waitersAccounted {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32}
    {waits : Nat → Option Nat} (run : Tcp.set_device_mtu mem s newMtu = ok s')
    (acc : WaitersAccounted (mem := mem) s waits) : WaitersAccounted (mem := mem) s' waits := by
  rw [tcp_set_device_mtu_eq] at run; subst run; exact acc

/-- `Tcp.set_device_mtu` preserves `RowClauses` on every seated row verbatim. -/
theorem tcp_set_device_mtu_keeps_rowClauses {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize} {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32}
    (run : Tcp.set_device_mtu mem s newMtu = ok s')
    (hc : ∀ i row, SlotSome mem s i row → RowClauses laws config key row) :
    ∀ i row, SlotSome mem s' i row → RowClauses laws config key row :=
  fun i row hs => hc i row ((tcp_set_device_mtu_slotSome_iff run i row).mp hs)

/-- `Tcp.set_device_mtu` preserves `RowsPlanningFlightWf` verbatim. -/
theorem tcp_set_device_mtu_keeps_rowsPlanningFlightWf {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32} (run : Tcp.set_device_mtu mem s newMtu = ok s')
    (hwf : RowsPlanningFlightWf laws s) : RowsPlanningFlightWf laws s' :=
  fun i row hs => hwf i row ((tcp_set_device_mtu_slotSome_iff run i row).mp hs)

/-- `Tcp.set_device_mtu` preserves `TcpQuietReason` verbatim. -/
theorem tcp_set_device_mtu_keeps_tcpQuietReason {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32} {now : U64}
    (run : Tcp.set_device_mtu mem s newMtu = ok s') (quiet : TcpQuietReason mem s now) :
    TcpQuietReason mem s' now := by
  rw [tcp_set_device_mtu_eq] at run; subst run; exact quiet

/-- `Tcp.set_device_mtu` preserves `TcpDueCacheOk` verbatim. -/
theorem tcp_set_device_mtu_keeps_tcpDueCacheOk {TE : Type} {tcp : sockets.TcpMemory M TE Bf Rn Rw Ow}
    {ts : sockets.tcp.TcpSockets M TE Bf Rn Rw Ow} {s' : Tcp M Bf Rn Rw Ow} {newMtu : U32} {now : U64}
    (run : Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst ts.host newMtu = ok s')
    (cache : TcpDueCacheOk tcp ts now) : TcpDueCacheOk tcp { ts with host := s' } now := by
  rw [tcp_set_device_mtu_eq] at run; subst run; exact cache

end FrameAndPreservation

/-! ## Section 2: Minimal frozen-MTU counterexample and native MSS separation -/

section SeparationAndOpens

/-- Minimal counterexample (`1500#u32` vs `576#u32`): both are valid MTUs, yet on IPv4
`deviceMss = 1460 ≠ 536` and `1460 + 20 > mmsR(576) = 556`, obstructing fixed-MTU
`RowMatchesInc` and single-MTU `HostReads` across `oldMtu ≠ newMtu`. -/
theorem fixed_mtu_receive_mss_mismatch (src dst : U32) (rb : Usize) (key : Std.Array U8 32#usize) :
    ValidDeviceMtu 1500#u32 ∧ ValidDeviceMtu 576#u32 ∧
    TcpEffect.deviceMss (.V4 src dst) 1500#u32 = 1460#u64 ∧
    TcpEffect.deviceMss (.V4 src dst) 576#u32 = 536#u64 ∧
    TcpEffect.deviceMss (.V4 src dst) 1500#u32 ≠ TcpEffect.deviceMss (.V4 src dst) 576#u32 ∧
    (TcpEffect.deviceMss (.V4 src dst) 1500#u32).val + 20 >
      (tcpLocalConfigOf rb 576#u32 key).mmsR := by
  have h1500 : TcpEffect.deviceMss (.V4 src dst) 1500#u32 = 1460#u64 := by
    apply UScalar.eq_of_val_eq; rw [TcpEffect.deviceMss_val]; simp [TcpEffect.deviceMssNat]
  have h576 : TcpEffect.deviceMss (.V4 src dst) 576#u32 = 536#u64 := by
    apply UScalar.eq_of_val_eq; rw [TcpEffect.deviceMss_val]; simp [TcpEffect.deviceMssNat]
  refine ⟨Or.inr (by decide), Or.inr (by decide), h1500, h576, ?_, ?_⟩
  · rw [h1500, h576]; decide
  · rw [h1500]; simp [tcpLocalConfigOf, tcpDeviceMms]

private theorem result_bind_congr {α β : Type} {x : Result α} {f g : α → Result β}
    (h : ∀ a, x = ok a → f a = g a) : Aeneas.Std.bind x f = Aeneas.Std.bind x g := by
  cases x with
  | ret a => simp [h a rfl]
  | vis i _ => cases i; simp; congr 1; funext e; cases e
  | div => simp

private theorem result_bind_assoc {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ) :
    Aeneas.Std.bind (Aeneas.Std.bind x f) g = Aeneas.Std.bind x (fun a => Aeneas.Std.bind (f a) g) := by
  cases x with
  | ret a => simp
  | vis i _ => cases i; simp
  | div => simp

/-- On every non-`Listen` row, `arrive_row_with_mtu` is independent of `mtu`: post-OPEN
row arrival reads only the row's negotiated MSS, never `self.device_mtu`. -/
theorem tcp_arrive_open_ignores_device_mtu {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Array U8 32#usize) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (network : fictionet_proto_tcp.segment.Network)
    (srcPort dstPort : U16) (ce twOffers : Bool) (now : U64) (mtu₁ mtu₂ : U32)
    (notListen : ∀ row1,
      ((do let i ← if now > row.now then ok now else ok row.now
           let b ← seq.reached row.incarnation.timers.wake now
           if b then output.Conn.tick iR iM eR eM { row with now := i } now
           else ok { row with now := i }) : Result (conn.Conn B E)) = ok row1 →
      row1.incarnation.state ≠ conn.State.Listen) :
    arrive_row_with_mtu iR iM eR eM row key decoded seg bytes network srcPort dstPort ce twOffers now mtu₁ =
      arrive_row_with_mtu iR iM eR eM row key decoded seg bytes network srcPort dstPort ce twOffers now mtu₂ := by
  rw [TcpEffect.arrive_row_with_mtu_eq, TcpEffect.arrive_row_with_mtu_eq]
  set i : U64 := if now > row.now then now else row.now
  have hi : (if now > row.now then (ok now : Result U64) else ok row.now) = ok i := by
    by_cases h : now > row.now <;> simp [i, h]
  rw [hi, bind_ok, bind_ok]
  apply result_bind_congr; intro b hb
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hnl := notListen { row with now := i } (by rw [hi, bind_ok, hb, bind_ok]; rfl)
    cases hst : row.incarnation.state <;> simp [hst] at hnl ⊢
  | true =>
    simp only [↓reduceIte]
    apply result_bind_congr; intro row1 ht
    have hnl := notListen row1 (by rw [hi, bind_ok, hb, bind_ok]; simpa using ht)
    cases hst : row1.incarnation.state <;> simp [hst] at hnl ⊢

private theorem queue_owed_with_device_mtu {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (newMtu : U32) (o : Owed) :
    Tcp.queue_owed mem { s with device_mtu := newMtu } o =
      ((do let (b, s2) ← Tcp.queue_owed mem s o; ok (b, { s2 with device_mtu := newMtu })) :
        Result (Bool × Tcp M Bf Rn Rw Ow)) := by
  unfold Tcp.queue_owed
  rw [result_bind_assoc]; apply result_bind_congr; intro p _
  rcases p with ⟨places, back⟩; simp only [uncurry_apply_pair]
  by_cases h : s.owed_len ≥ places.len
  · simp only [h, ↓reduceIte, bind_ok, uncurry_apply_pair]
  · simp only [h, ↓reduceIte, result_bind_assoc]
    apply result_bind_congr; intro at0 _
    apply result_bind_congr; intro at1 _
    apply result_bind_congr; intro pl1 _
    apply result_bind_congr; intro i _; simp

private theorem flush_row_reset_with_device_mtu {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (newMtu : U32) (rowIdx : Usize) :
    Tcp.flush_row_reset mem { s with device_mtu := newMtu } rowIdx =
      ((do let s2 ← Tcp.flush_row_reset mem s rowIdx; ok { s2 with device_mtu := newMtu }) :
        Result (Tcp M Bf Rn Rw Ow)) := by
  unfold Tcp.flush_row_reset
  rw [result_bind_assoc]; apply result_bind_congr; intro p _
  rcases p with ⟨o0, back0⟩; simp only [uncurry_apply_pair]
  cases o0 with
  | none => simp
  | some c0 =>
    cases hres : c0.reset with
    | None => simp only [hres, bind_ok]
    | Owed ends sq tos hl tp tv te =>
      simp only [hres, result_bind_assoc]
      apply result_bind_congr; intro sb _
      rcases sb with ⟨st, b⟩; simp only [uncurry_apply_pair, result_bind_assoc]
      apply result_bind_congr; intro b1 _
      unfold Tcp.owe_with_ts
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      rw [queue_owed_with_device_mtu mem { s with rows := _ } newMtu]
      simp only [result_bind_assoc]
      apply result_bind_congr; intro q _; rcases q with ⟨_, s2⟩; simp

/-- `Tcp.host_call` with `OpenPassive` ignores `device_mtu` until a peer SYN arrives. -/
theorem tcp_open_passive_ignores_device_mtu {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32} {now : U64} {rowIdx : Usize} {localPort : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound} (run : Tcp.set_device_mtu mem s newMtu = ok s') :
    Tcp.host_call mem s' now (.OpenPassive rowIdx localPort bound) =
      ((do let (ans, t) ← Tcp.host_call mem s now (.OpenPassive rowIdx localPort bound)
           ok (ans, { t with device_mtu := newMtu })) :
        Result (fictionet_interface_streams.tcp.TcpHostAnswer × Tcp M Bf Rn Rw Ow)) := by
  rw [tcp_set_device_mtu_eq] at run; subst run
  rw [TcpEffect.Tcp.host_call_eq, TcpEffect.Tcp.host_call_eq,
    TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.step_clock_eq]
  simp only [bind_ok, uncurry_apply_pair]
  have hStep : TcpLayerStepClock.stepped ({ s with device_mtu := newMtu } : Tcp M Bf Rn Rw Ow) now =
      { TcpLayerStepClock.stepped s now with device_mtu := newMtu } := by
    unfold TcpLayerStepClock.stepped; split <;> rfl
  rw [hStep]; generalize TcpLayerStepClock.stepped s now = s1
  rw [TcpEffect.Tcp.host_open_passive_eq, TcpEffect.Tcp.host_open_passive_eq]
  rw [result_bind_assoc]; apply result_bind_congr; intro b _
  rw [result_bind_assoc]; apply result_bind_congr; intro o _
  cases o with
  | none => simp [core.option.Option.is_none]
  | some c =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rw [result_bind_assoc]; apply result_bind_congr; intro o1 _
    cases o1 with
    | some e => rw [result_bind_assoc]; apply result_bind_congr; intro te _; simp
    | none =>
      change Aeneas.Std.bind (Tcp.row_reusable mem s1 rowIdx) _ =
        Aeneas.Std.bind (Aeneas.Std.bind (Tcp.row_reusable mem s1 rowIdx) _) _
      rw [result_bind_assoc]; apply result_bind_congr; intro b2 _
      cases b2 with
      | false => simp
      | true =>
        simp only [↓reduceIte, flush_row_reset_with_device_mtu, result_bind_assoc]
        apply result_bind_congr; intro s2 _
        simp only [bind_ok]
        apply result_bind_congr; intro gen _
        apply result_bind_congr; intro p _
        rcases p with ⟨o2, back⟩; simp only [uncurry_apply_pair]
        cases o2 with
        | none => simp
        | some c1 =>
          rw [result_bind_assoc]; apply result_bind_congr; intro res _
          rcases res with ⟨r, c2⟩; simp only [uncurry_apply_pair]
          cases r with
          | Ok _ => simp
          | Err e => rw [result_bind_assoc]; apply result_bind_congr; intro te _; simp

/-- After `Tcp.set_device_mtu mem s newMtu = ok s'`, active OPEN reads `newMtu` and
`open_active_with_mtu` sets `receive_mss`, `send_mss`, and `congestion.mss` from `newMtu`. -/
theorem tcp_open_active_reads_new_device_mtu {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32} {now : U64} {rowIdx : Usize}
    {localAddr remoteAddr : addresses.Address} {localPort remotePort : U16} :
    Tcp.set_device_mtu mem s newMtu = ok s' →
    Tcp.host_call mem s' now (.OpenActive rowIdx localAddr localPort remoteAddr remotePort) =
      Tcp.host_open_active mem (TcpLayerStepClock.stepped s' now) (TcpLayerStepClock.effNow s' now)
        rowIdx (localAddr, localPort) (remoteAddr, remotePort) newMtu ∧
    ∀ {c c' : conn.Conn Bf Rn} {ends : conn.Ends} {t gen : U64},
      user.Conn.open_active_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c ends t gen newMtu = ok (.Ok (), c') →
      c'.incarnation.state = conn.State.SynSent ∧
      c'.incarnation.agreed.receive_mss = TcpEffect.deviceMss ends.network newMtu ∧
      c'.incarnation.agreed.send_mss =
        TcpEffect.lesser (TcpEffect.defaultSendMss ends.network) (TcpEffect.deviceMss ends.network newMtu) ∧
      c'.incarnation.congestion.mss = c'.incarnation.agreed.send_mss := by
  intro run
  have hMtu := (tcp_set_device_mtu_frame run).1
  refine ⟨?_, ?_⟩
  · rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, bind_ok, uncurry_apply_pair, hMtu]
  · intro c c' ends t gen hOpen
    cases TcpEffect.open_active_with_mtu_to_run _ _ _ _ hOpen with
    | opened _ _ _ _ _ _ _ hCg hRef =>
      obtain ⟨_, hMask⟩ := TcpLayerTier1.refresh_cold_mask_eq
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
      rw [hMask] at hRef; cases Library.ok_inj hRef
      obtain ⟨_, -, hCgEq⟩ := TcpEffect.Congestion.opened_state hCg
      exact ⟨rfl, rfl, rfl, by simp [hCgEq, TcpEffect.Congestion.newState]⟩

/-- After `Tcp.set_device_mtu mem s newMtu = ok s'`, `Tcp.arrive` passes `newMtu` into
`arrive_slow` and `accept_syn_with_mtu` sets `agreed.receive_mss = deviceMss ends.network newMtu`. -/
theorem tcp_passive_syn_accept_reads_new_device_mtu {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {newMtu : U32} {now : U64}
    (run : Tcp.set_device_mtu mem s newMtu = ok s') :
    (∀ below,
      (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
          s' now below = Tcp.arrive_slow mem s' now below newMtu) ∧
    (∀ {row out : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
        {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends} {t : U64},
      user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row mss ws sack seg ends t newMtu = ok out →
      out.incarnation.state = conn.State.SynReceived ∧
      out.incarnation.agreed.receive_mss = TcpEffect.deviceMss ends.network newMtu) := by
  have hMtu := (tcp_set_device_mtu_frame run).1
  refine ⟨fun below => by
    change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem s' now below = _
    rw [TcpEffect.Tcp.takes_arrive_eq, hMtu], ?_⟩
  intro row out mss ws sack seg ends t hAcc
  cases TcpEffect.accept_syn_with_mtu_to_run _ _ _ _ hAcc with
  | accepted _ _ _ _ _ _ _ _ _ hAgree _ _ hRef hOff =>
    have hRecvAgree := TcpEffect.agree_receive_mss _ _ _ _ hAgree
    obtain ⟨_, hMask⟩ := TcpLayerTier1.refresh_cold_mask_eq
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
    rw [hMask] at hRef; cases Library.ok_inj hRef
    cases TcpEffect.offer_syn_window_to_run _ _ _ _ hOff with
    | offer _ _ _ =>
      exact ⟨rfl, by simpa only [TcpEffect.synReceivedRow, TcpEffect.synAgreed_receive_mss,
        TcpEffect.irsRowMtu] using hRecvAgree⟩

end SeparationAndOpens

/-! ## Section 3: Dynamic-MTU `ClockInv` and `OpenResolutionRelWithSettle` extensions -/

section DynamicMtuInv

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {receiveBytes : Usize}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}

/-- `tcpHostForm.latest` reads only `CallsEv.time`, which is independent of `deviceMtu`. -/
theorem tcpHostForm_latest_mtu_indep
    (receiveBytes : Usize) (mtu₁ mtu₂ : U32) (key : Std.Array U8 32#usize)
    (cookies : Option Cookie.Tag) (l : List (CallsEv Msg)) :
    (tcpHostForm receiveBytes mtu₁ key cookies).latest l =
      (tcpHostForm receiveBytes mtu₂ key cookies).latest l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Rfc.latest]; exact congrArg (max _) ih

/-- Dynamic-MTU extension of `ClockInv`: keeps all 16 clock, owed-ring, turn,
deferred, fresh-ISN, and cookie-codec invariants while decoupling live
`s.device_mtu = curMtu` (`ValidDeviceMtu curMtu`) from any fixed historical MTU. -/
structure DynamicClockInv (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (receiveBytes : Usize)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (curMtu : U32) (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) : Prop where
  key_eq : s.key = key
  non_decreasing : NonDecreasing l
  clock_eq : s.clock.val = (tcpHostForm receiveBytes 0#u32 key (tcpCookieTags cookieKey)).latest l
  host_time_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ s.clock.val
  owed_cap_pos : 0 < ((owedLaw laws).view s.owed).length
  owed_cap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2
  owed_len_le : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length
  owed_start_lt : s.owed_start.val < ((owedLaw laws).view s.owed).length
  turn_bound : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n →
    0 < n.val → s.turn.val < n.val
  deferred_clock : s.deferred_mask ≠ 0#u8 → s.deferred_at.val ≤ s.clock.val
  row_now_le : ∀ i row, SlotSome mem s i row → row.now.val ≤ s.clock.val
  row_ecn_hold_clock : ∀ i row, SlotSome mem s i row → EcnHoldClock row s.clock
  row_fresh_isn : ∀ i row, SlotSome mem s i row → FreshIsnClock key row s.clock
  clock_lt_far : s.clock.val < seq.FAR.val
  cookie_key_sync : s.cookies = tcpCodecs cookieKey
  cookie_ack_mtu_zero : s.cookie_ack_mtu = 0#u32
  device_mtu_eq : s.device_mtu = curMtu
  device_mtu_range : ValidDeviceMtu curMtu

/-- Embed fixed-MTU `ClockInv` into `DynamicClockInv`. -/
theorem DynamicClockInv.of_clockInv {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (c : ClockInv mem laws receiveBytes key cookieKey deviceMtu s l) :
    DynamicClockInv mem laws receiveBytes key cookieKey deviceMtu s l :=
  ⟨c.key_eq, c.non_decreasing,
    c.clock_eq.trans (tcpHostForm_latest_mtu_indep receiveBytes deviceMtu 0#u32 key _ l),
    c.host_time_le, c.owed_cap_pos, c.owed_cap_ok, c.owed_len_le, c.owed_start_lt, c.turn_bound,
    c.deferred_clock, c.row_now_le, c.row_ecn_hold_clock, c.row_fresh_isn, c.clock_lt_far,
    c.cookie_key_sync, c.cookie_ack_mtu_zero, c.device_mtu_eq, c.device_mtu_range⟩

/-- Recover fixed-MTU `ClockInv` from `DynamicClockInv` at `curMtu`. -/
theorem DynamicClockInv.to_clockInv {curMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (c : DynamicClockInv mem laws receiveBytes key cookieKey curMtu s l) :
    ClockInv mem laws receiveBytes key cookieKey curMtu s l :=
  ⟨c.key_eq, c.non_decreasing,
    c.clock_eq.trans (tcpHostForm_latest_mtu_indep receiveBytes 0#u32 curMtu key _ l),
    c.host_time_le, c.owed_cap_pos, c.owed_cap_ok, c.owed_len_le, c.owed_start_lt, c.turn_bound,
    c.deferred_clock, c.row_now_le, c.row_ecn_hold_clock, c.row_fresh_isn, c.clock_lt_far,
    c.cookie_key_sync, c.cookie_ack_mtu_zero, c.device_mtu_eq, c.device_mtu_range⟩

/-- `DynamicClockInv` is preserved unconditionally across `Tcp.set_device_mtu`
for any `ValidDeviceMtu newMtu` (including `oldMtu ≠ newMtu`). -/
theorem DynamicClockInv.set_device_mtu {oldMtu newMtu : U32} {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)}
    (c : DynamicClockInv mem laws receiveBytes key cookieKey oldMtu s l)
    (hValid : ValidDeviceMtu newMtu) (run : Tcp.set_device_mtu mem s newMtu = ok s') :
    DynamicClockInv mem laws receiveBytes key cookieKey newMtu s' l := by
  rw [tcp_set_device_mtu_eq] at run; subst run
  exact { c with device_mtu_eq := rfl, device_mtu_range := hValid }

private theorem empty_log_all_rows_closed {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs []) :
    ∀ i row, SlotSome mem s i row → row.state = conn.State.Closed := by
  intro i row hslot
  have hwf := rows.slot_wf i row hslot
  cases hst : row.incarnation.state with
  | Closed => exact hst
  | Listen =>
    obtain ⟨_, _, _, hmatch, _⟩ := hwf.listener hst
    have hin := hmatch.in_names; simp [toHostLog, names] at hin
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
    obtain ⟨_, _, hmatch, _⟩ := (hwf.connected hft).matched
    have hin := hmatch.in_names; simp [toHostLog, names] at hin

/-- Direct fixed-to-fixed `OpenResolutionRelWithSettle` transfer at empty log
(`log = []`, `h = []`) for any `ValidDeviceMtu newMtu` (including `oldMtu ≠ newMtu`). -/
theorem openResolutionRelWithSettle_empty_set_device_mtu {oldMtu newMtu : U32}
    {s s' : Tcp M Bf Rn Rw Ow}
    (rel : OpenResolutionRelWithSettle mem laws config key cookieKey oldMtu s [] [])
    (hValid : ValidDeviceMtu newMtu) (run : Tcp.set_device_mtu mem s newMtu = ok s') :
    OpenResolutionRelWithSettle mem laws config key cookieKey newMtu s' [] [] := by
  rw [tcp_set_device_mtu_eq] at run; subst run
  obtain ⟨_, hBase, topInv, named, waits, trace, agrees, accounted⟩ := rel
  obtain ⟨cs, _, rowsPlus, notBefore, due⟩ := topInv.witness
  have hAllClosed := empty_log_all_rows_closed rowsPlus.1
  have hRunRefl : Tcp.set_device_mtu mem s newMtu = ok { s with device_mtu := newMtu } :=
    tcp_set_device_mtu_eq.mpr rfl
  have hClock' := ((DynamicClockInv.of_clockInv topInv.clock_inv).set_device_mtu hValid hRunRefl).to_clockInv
  have hReads' : HostReads (tcpLocalConfigOf config.receive_bytes newMtu) key 0 tcpEndpointConfig
      (toHostLog ([] : List (CallsEv Msg))) (fun _ => []) (tcpCookieTags cookieKey) := by
    refine ⟨fun _ hm => by simp [toHostLog, names] at hm, ?_⟩
    refine ⟨fun _ _ hi => by simp [toHostLog] at hi,
      ⟨fun _ _ _ hi => by simp [toHostLog] at hi, fun _ _ _ _ hi => by simp [toHostLog] at hi⟩,
      fun _ _ _ _ _ hm => by simp [recordAt, stateOf, current] at hm,
      fun _ _ _ _ _ _ _ _ hi => by simp [toHostLog] at hi,
      fun _ hm => by simp [toHostLog, names] at hm, .nil, fun _ _ _ _ hi => by simp [toHostLog] at hi,
      ⟨fun _ _ _ _ _ hi => by simp [toHostLog] at hi, fun _ _ _ _ hi => by simp [toHostLog] at hi⟩⟩
  have hNoAct : ∀ i row inc,
      ActiveRowInc newMtu mem laws { s with device_mtu := newMtu } (fun _ => []) [] i row inc → False :=
    fun i row _ hact => hact.2.1 (hAllClosed i row hact.1)
  have hRows' : RowsInv mem laws config key cookieKey newMtu { s with device_mtu := newMtu } (fun _ => []) [] :=
    { count_ok := rowsPlus.1.count_ok, gen_mono := fun _ _ hm => by simp [toHostLog, names] at hm,
      rows := rowsPlus.1.rows,
      reopen_no_syn_data := fun _ hm => by simp [toHostLog, names] at hm,
      listen_start_clean := fun _ hm => by simp [toHostLog, names] at hm,
      all_syns_ws := fun _ hm => by simp [toHostLog, names] at hm,
      slot_wf := fun i row hslot =>
        (rowsPlus.1.slot_wf i row hslot).frame rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (rowsPlus.1.slot_wf i row hslot).closed
          (fun hlis => by rw [hAllClosed i row hslot] at hlis; cases hlis)
          (fun hft => by rw [hAllClosed i row hslot] at hft; exact False.elim hft),
      closed_inc_ended := fun _ hm => by simp [toHostLog, names] at hm,
      unique_tcb := rowsPlus.1.unique_tcb,
      reopen_saved_sync := fun i row inc hact => False.elim (hNoAct i row inc hact),
      handOffs_complete := rowsPlus.1.handOffs_complete,
      handoff_recipient := fun i row inc hact => False.elim (hNoAct i row inc hact),
      handoff_isn_floor := fun _ _ _ _ _ _ _ _ _ close => by simp [toHostLog] at close }
  have hNotBefore' : NotBeforeInv newMtu mem laws { s with device_mtu := newMtu } (fun _ => []) [] :=
    { rto_floor := fun i row inc hact => False.elim (hNoAct i row inc hact),
      persist_floor := fun i row inc hact => False.elim (hNoAct i row inc hact),
      persist_at_una := fun i row inc hact => False.elim (hNoAct i row inc hact),
      time_wait_exact := fun i row inc hact => False.elim (hNoAct i row inc hact),
      time_wait_only := notBefore.time_wait_only,
      user_timeout_valid := notBefore.user_timeout_valid,
      idle_positive_and_eligible := notBefore.idle_positive_and_eligible,
      idle_deadlines_exact := notBefore.idle_deadlines_exact,
      rtt_min_floor := notBefore.rtt_min_floor, timers_wake_eq := notBefore.timers_wake_eq }
  have hDue' : DueInv newMtu mem laws { s with device_mtu := newMtu } (fun _ => []) [] :=
    { owed_conn_replies := fun i row inc hact => False.elim (hNoAct i row inc hact),
      active_open_syn_due := fun i row inc hact => False.elim (hNoAct i row inc hact),
      ack_deadline_armed := fun i row inc _ _ hact => False.elim (hNoAct i row inc hact),
      unacked_rto_armed := fun i row inc _ hact _ => False.elim (hNoAct i row inc hact),
      unacked_retransmit_armed := fun i row inc hact => False.elim (hNoAct i row inc hact),
      zwp_armed := fun i row inc _ hact _ => False.elim (hNoAct i row inc hact),
      fin_queued_progress := fun i row inc hact => False.elim (hNoAct i row inc hact),
      fin_queued_ready := fun i row inc hact => False.elim (hNoAct i row inc hact),
      unsent_progress := fun i row inc hact => False.elim (hNoAct i row inc hact),
      pending_reset_tracked := due.pending_reset_tracked,
      pending_report_pullable := fun i row inc hact => False.elim (hNoAct i row inc hact) }
  have hRecords' : RecordsInv newMtu laws { s with device_mtu := newMtu } (fun _ => []) := fun i row slot =>
    ⟨.of_not_four (by rw [hAllClosed i row slot]; exact id), (rowsPlus.2.ends i row slot).of_empty⟩
  have hTop' : TcpTopInvPlus mem laws config key cookieKey newMtu { s with device_mtu := newMtu } [] hBase :=
    ⟨⟨HostCalls.form_allowed_nil, topInv.kept.below, topInv.kept.above, topInv.kept.up, topInv.kept.down⟩,
      hClock', tcp_set_device_mtu_keeps_hostQueueInv hRunRefl topInv.host_queue,
      ⟨fun _ => [], hReads', ⟨hRows', hRecords'⟩, hNotBefore', hDue'⟩,
      topInv.no_wire_close, topInv.no_rtt_cleared, topInv.open_first⟩
  have hBaseRel' : OpenResolutionRelOf mem laws config key cookieKey newMtu (SettledBefore [])
      { s with device_mtu := newMtu } [] hBase :=
    ⟨hTop', named.of_same_log ⟨fun _ row slot => ⟨row, slot, rfl, rfl, id⟩, fun _ row slot => ⟨row, slot, rfl, rfl⟩⟩,
      waits, trace, agrees, accounted⟩
  exact ⟨kept_empty_with_settle ⟨HostCalls.form_allowed_nil, waits, trace⟩, hBase, hBaseRel'⟩

/-- Extended TCP log event recording `setDeviceMtu` alongside `TcpSettleEv`. -/
inductive TcpDynamicMtuEv where
  | settle (e : TcpSettleEv)
  | setDeviceMtu (mtu : U32)

def TcpDynamicMtuEv.toSettle : TcpDynamicMtuEv → List TcpSettleEv
  | .settle e => [e]
  | .setDeviceMtu _ => []

def projectDynamicMtu (dynLog : List TcpDynamicMtuEv) : List TcpSettleEv :=
  dynLog.flatMap TcpDynamicMtuEv.toSettle

@[simp] theorem projectDynamicMtu_nil : projectDynamicMtu [] = [] := rfl
@[simp] theorem projectDynamicMtu_append (l₁ l₂ : List TcpDynamicMtuEv) :
    projectDynamicMtu (l₁ ++ l₂) = projectDynamicMtu l₁ ++ projectDynamicMtu l₂ := List.flatMap_append
@[simp] theorem projectDynamicMtu_map_settle (l : List TcpSettleEv) :
    projectDynamicMtu (l.map TcpDynamicMtuEv.settle) = l := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons, projectDynamicMtu, List.flatMap_cons, TcpDynamicMtuEv.toSettle, List.singleton_append]
    exact congrArg _ ih
@[simp] theorem projectDynamicMtu_setDeviceMtu (mtu : U32) :
    projectDynamicMtu [.setDeviceMtu mtu] = [] := rfl

/-- Tracks effective MTU through trailing `setDeviceMtu` writes. -/
def DynamicMtuTrailOk (curMtu lastLogMtu : U32) (dynLog : List TcpDynamicMtuEv) : Prop :=
  (∀ mtu, .setDeviceMtu mtu ∈ dynLog → ValidDeviceMtu mtu) ∧
  (dynLog.all (fun | .settle _ => true | .setDeviceMtu _ => false) = true → curMtu = lastLogMtu)

/-- Dynamic-MTU extension of `OpenResolutionRelWithSettle` across `set_device_mtu`
writes (indexed by `lastLogMtu` and live `curMtu`): prior RFC events stay
governed by `lastLogMtu`, live `s.device_mtu = curMtu`, and fixed-MTU
`OpenResolutionRelWithSettle` is recovered verbatim when `curMtu = lastLogMtu`. -/
structure DynamicMtuOpenRelWithSettle (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (lastLogMtu curMtu : U32) (s : Tcp M Bf Rn Rw Ow)
    (dynLog : List TcpDynamicMtuEv) (h : List LayerEvSettle) : Prop where
  validCurMtu : ValidDeviceMtu curMtu
  curMtuEq : s.device_mtu = curMtu
  priorBase : OpenResolutionRelWithSettle mem laws config key cookieKey lastLogMtu
    { s with device_mtu := lastLogMtu } (projectDynamicMtu dynLog) h
  trailOk : DynamicMtuTrailOk curMtu lastLogMtu dynLog

/-- Embed any fixed-MTU `OpenResolutionRelWithSettle` into `DynamicMtuOpenRelWithSettle`. -/
theorem DynamicMtuOpenRelWithSettle.of_fixed {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
    {log : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    DynamicMtuOpenRelWithSettle mem laws config key cookieKey deviceMtu deviceMtu s
      (log.map TcpDynamicMtuEv.settle) h := by
  have ⟨_, _, topInv, _⟩ := rel
  have hClk := topInv.clock_inv
  have hSame : { s with device_mtu := deviceMtu } = s := tcp_with_device_mtu_self hClk.device_mtu_eq
  exact ⟨hClk.device_mtu_range, hClk.device_mtu_eq,
    by rw [hSame, projectDynamicMtu_map_settle]; exact rel,
    ⟨(fun mtu hmem => by obtain ⟨_, _, heq⟩ := List.mem_map.mp hmem; cases heq), fun _ => rfl⟩⟩

/-- Recover fixed-MTU `OpenResolutionRelWithSettle` whenever `curMtu = lastLogMtu`. -/
theorem DynamicMtuOpenRelWithSettle.to_fixed_of_same_mtu {lastLogMtu curMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (rel : DynamicMtuOpenRelWithSettle mem laws config key cookieKey lastLogMtu curMtu s dynLog h)
    (same : curMtu = lastLogMtu) :
    OpenResolutionRelWithSettle mem laws config key cookieKey curMtu s (projectDynamicMtu dynLog) h := by
  subst same
  have hBase := rel.priorBase
  rw [tcp_with_device_mtu_self rel.curMtuEq] at hBase
  exact hBase

/-- Extract `DynamicClockInv` at live `curMtu` from `DynamicMtuOpenRelWithSettle`. -/
theorem DynamicMtuOpenRelWithSettle.to_dynamicClockInv {lastLogMtu curMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (rel : DynamicMtuOpenRelWithSettle mem laws config key cookieKey lastLogMtu curMtu s dynLog h) :
    DynamicClockInv mem laws config.receive_bytes key cookieKey curMtu s
      (project (projectDynamicMtu dynLog)) := by
  obtain ⟨_, _, topInv, _⟩ := rel.priorBase
  have hBack : Tcp.set_device_mtu mem { s with device_mtu := lastLogMtu } curMtu = ok s :=
    tcp_set_device_mtu_eq.mpr (tcp_with_device_mtu_self rel.curMtuEq).symm
  exact (DynamicClockInv.of_clockInv topInv.clock_inv).set_device_mtu rel.validCurMtu hBack

/-- Extract `HostQueueInv` on live `s` from `DynamicMtuOpenRelWithSettle`. -/
theorem DynamicMtuOpenRelWithSettle.to_hostQueueInv {lastLogMtu curMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (rel : DynamicMtuOpenRelWithSettle mem laws config key cookieKey lastLogMtu curMtu s dynLog h) :
    HostQueueInv mem laws s (project (projectDynamicMtu dynLog)) := by
  obtain ⟨_, _, topInv, _⟩ := rel.priorBase
  have hBack : Tcp.set_device_mtu mem { s with device_mtu := lastLogMtu } curMtu = ok s :=
    tcp_set_device_mtu_eq.mpr (tcp_with_device_mtu_self rel.curMtuEq).symm
  exact tcp_set_device_mtu_keeps_hostQueueInv hBack topInv.host_queue

/-- Unconditional dynamic-MTU transition across `Tcp.set_device_mtu` for any
`ValidDeviceMtu newMtu` (including `oldMtu ≠ newMtu`): appends `[.setDeviceMtu newMtu]`,
updates `curMtu := newMtu`, keeps prior RFC events governed by `lastLogMtu`,
and leaves boundary history `h`, existing rows, and queued reports unchanged. -/
theorem DynamicMtuOpenRelWithSettle.set_device_mtu {lastLogMtu oldMtu newMtu : U32}
    {s s' : Tcp M Bf Rn Rw Ow} {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (rel : DynamicMtuOpenRelWithSettle mem laws config key cookieKey lastLogMtu oldMtu s dynLog h)
    (hValid : ValidDeviceMtu newMtu) (run : Tcp.set_device_mtu mem s newMtu = ok s') :
    DynamicMtuOpenRelWithSettle mem laws config key cookieKey lastLogMtu newMtu s'
      (dynLog ++ [.setDeviceMtu newMtu]) h := by
  rw [tcp_set_device_mtu_eq] at run; subst run
  exact
    { validCurMtu := hValid, curMtuEq := rfl,
      priorBase := by
        simpa only [projectDynamicMtu_append, projectDynamicMtu_setDeviceMtu, List.append_nil]
          using rel.priorBase,
      trailOk := ⟨fun mtu hmem => by
          rcases List.mem_append.mp hmem with h1 | h2
          · exact rel.trailOk.1 mtu h1
          · cases List.mem_singleton.mp h2; exact hValid,
        fun hall => by simp at hall⟩ }

/-- Updating `too_big` preserves `DynamicMtuOpenRelWithSettle`. -/
theorem DynamicMtuOpenRelWithSettle.with_too_big {lastLogMtu curMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (rel : DynamicMtuOpenRelWithSettle mem laws config key cookieKey lastLogMtu curMtu s dynLog h)
    (next : Option fictionet_interface_datagrams.TooBig) :
    DynamicMtuOpenRelWithSettle mem laws config key cookieKey lastLogMtu curMtu
      { s with too_big := next } dynLog h :=
  ⟨rel.validCurMtu, rel.curMtuEq, rel.priorBase.with_too_big next, rel.trailOk⟩

/-- Existential dynamic-MTU TCP layer invariant over `(s, h)` for `LayerSyncStep`. -/
def DynamicTcpMtuInv (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (s : Tcp M Bf Rn Rw Ow) (h : List LayerEvSettle) : Prop :=
  ∃ lastLogMtu curMtu dynLog,
    DynamicMtuOpenRelWithSettle mem laws config key cookieKey lastLogMtu curMtu s dynLog h

end DynamicMtuInv

#print axioms tcp_set_device_mtu_eq
#print axioms tcp_with_device_mtu_self
#print axioms tcp_set_device_mtu_frame
#print axioms tcp_set_device_mtu_slotSome_iff
#print axioms tcp_set_device_mtu_keeps_existing_row_mss
#print axioms tcp_set_device_mtu_keeps_hostQueueInv
#print axioms tcp_set_device_mtu_keeps_waitersAccounted
#print axioms tcp_set_device_mtu_keeps_rowClauses
#print axioms tcp_set_device_mtu_keeps_rowsPlanningFlightWf
#print axioms tcp_set_device_mtu_keeps_tcpQuietReason
#print axioms tcp_set_device_mtu_keeps_tcpDueCacheOk
#print axioms fixed_mtu_receive_mss_mismatch
#print axioms tcp_arrive_open_ignores_device_mtu
#print axioms tcp_open_passive_ignores_device_mtu
#print axioms tcp_open_active_reads_new_device_mtu
#print axioms tcp_passive_syn_accept_reads_new_device_mtu
#print axioms tcpHostForm_latest_mtu_indep
#print axioms DynamicClockInv.of_clockInv
#print axioms DynamicClockInv.to_clockInv
#print axioms DynamicClockInv.set_device_mtu
#print axioms openResolutionRelWithSettle_empty_set_device_mtu
#print axioms DynamicMtuOpenRelWithSettle.of_fixed
#print axioms DynamicMtuOpenRelWithSettle.to_fixed_of_same_mtu
#print axioms DynamicMtuOpenRelWithSettle.to_dynamicClockInv
#print axioms DynamicMtuOpenRelWithSettle.to_hostQueueInv
#print axioms DynamicMtuOpenRelWithSettle.set_device_mtu
#print axioms DynamicMtuOpenRelWithSettle.with_too_big

end StackGlue.Poll
