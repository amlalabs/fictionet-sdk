import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (networkTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section Parametric

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

/-! ## Section 2: Transfer receipts across lower calls, transport turns, and deferred cursors -/

/-- Exact lower receipt (`.Sent` or `.Full`) for any API whose reach extracts
`LayerStatesLive`: advances both `PollReach` and `LayerStatesLive`. -/
theorem layerStatesLive_of_lowerCall_attempted
    {Q A : Type} {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {driver : device.Device D} {now : time.Instant}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {went : iface.Went} {frame : Option (Slice U8)}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (reach : PollReach tcp udp api initial before.joined)
    (call : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst before went frame after)
    (attempted : went ≠ .Nothing) :
    PollReach tcp udp api initial after.joined ∧ LayerStatesLive bundle after.joined := by
  have hReach' := lower_transmit_reaches reach call attempted
  exact ⟨hReach', extract hReach'⟩

/-- Idle lower receipt under `chainScheduleApi`: advances both `PollReach` (via
`lower_idle_reaches`) and `LayerStatesLive`. -/
theorem layerStatesLive_of_lowerCall_idle_chainScheduleApi
    {driver : device.Device D} {now : time.Instant}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    (reach : PollReach tcp udp
      (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄))) initial before.joined)
    (idle : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst before .Nothing none after) :
    PollReach tcp udp
      (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄))) initial after.joined ∧
      LayerStatesLive bundle after.joined := by
  have hReach' := lower_idle_reaches reach idle
  exact ⟨hReach', layerStatesLive_of_reach_schedule hReach'⟩

/-- **Strongest sound pre-commit receipt for `LowerCall.idle` under an arbitrary
API (no `chainScheduleApi` required):** advances `LayerStatesLive` to `after.joined`
via `chain_lower_prepare_none` while keeping `PollReach` at `before.joined` and
`after.joined.upper = before.joined.upper`. -/
theorem layerStatesLive_of_lowerCall_idle_arbitrary_api
    {Q A : Type} {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {driver : device.Device D} {now : time.Instant}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (reach : PollReach tcp udp api initial before.joined)
    (idle : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst before .Nothing none after) :
    PollReach tcp udp api initial before.joined ∧
      after.joined.upper = before.joined.upper ∧
      LayerStatesLive bundle after.joined := by
  cases idle with
  | idle _ prepared upper pending _ =>
    have hAfterEq : { before.joined with lower := after.joined.lower } = after.joined := by
      cases hB : before.joined
      cases hA : after.joined
      simp only [hB, hA] at upper pending ⊢
      simp only [upper, pending]
    have hLive := layerStatesLive_of_lower_idle_prepare (extract reach) prepared
    rw [hAfterEq] at hLive
    exact ⟨reach, upper, hLive⟩

/-- Active settled transport receipt (`TurnStepJoinedByRows` with `.Sent`, `.Full`,
or full-join quiet `.Nothing` via `nothingJoined`) for any API whose reach
extracts `LayerStatesLive`. -/
theorem layerStatesLive_of_turnStep_settled
    {Q A : Type} {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {driver : device.Device D} {now : time.Instant}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {went : iface.Went} {frames : List (FrameOp D)}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (reach : PollReach tcp udp api initial before.joined)
    (step : TurnStepJoinedByRows driver tcp udp now
      before.concrete.ifaceState before.concrete.dev before.concrete.sockets
      before.control before.joined went frames
      after.concrete.ifaceState after.concrete.dev after.concrete.sockets
      after.control after.joined)
    (settled : went = .Sent ∨ went = .Full ∨
      (went = .Nothing ∧
        StackDriven.Prepare.ifacePrepare tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst R MB before.joined
          before.concrete.ifaceState.stack.last_now = ok (none, after.joined))) :
    PollReach tcp udp api initial after.joined ∧ LayerStatesLive bundle after.joined := by
  have hReach' : PollReach tcp udp api initial after.joined := by
    rcases settled with rfl | rfl | ⟨rfl, hPrep⟩
    · exact (turn_transmit_reaches (before := before) (after := after) reach step (Or.inl rfl)).1
    · exact (turn_transmit_reaches (before := before) (after := after) reach step (Or.inr rfl)).1
    · exact Reach.prepare reach hPrep
  exact ⟨hReach', extract hReach'⟩

/-- **Pre-commit half-idle transport receipt (`TransportStep.nothingHalf`):**
when one transport prepares `none` while the other transport and the lower chain
stay unchanged, all four per-layer RFC relations `Rel₁..Rel₄` remain live on
`after.joined` without requiring a full joined `PollReach` step. -/
theorem layerStatesLive_of_turnStep_nothingHalf
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    (liveBefore : LayerStatesLive bundle before.joined)
    (beforeRel : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (afterRel : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      after.concrete.ifaceState after.concrete.sockets after.control after.joined)
    (sameIface : after.concrete.ifaceState = before.concrete.ifaceState)
    (halfIdle :
      ((StackHeadlineJoin.tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.prepare
          before.joined.upper.first before.concrete.ifaceState.stack.last_now =
        ok (none, after.joined.upper.first) ∧
        after.concrete.sockets.udp.udp = before.concrete.sockets.udp.udp) ∨
      ((StackHeadlineJoin.udpTakes udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare
          before.joined.upper.second before.concrete.ifaceState.stack.last_now =
        ok (none, after.joined.upper.second) ∧
        after.joined.upper.first = before.joined.upper.first)) :
    (∃ g₁ h₁, Rel₁ after.joined.lower.lower g₁ h₁) ∧
      (∃ g₂ h₂, Rel₂ after.joined.lower.upper g₂ h₂) ∧
      (∃ g₃ h₃, Rel₃ after.joined.upper.first g₃ h₃) ∧
      (∃ g₄ h₄, Rel₄ after.joined.upper.second g₄ h₄) := by
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, -, rel₁, rel₂, rel₃, rel₄, -, -⟩ := liveBefore.unpacked
  have hLinkEq : after.joined.lower.lower = before.joined.lower.lower := by
    have hA := congrArg (fun j : Joined R MB TM UM B G C O U P Rows Addr => j.lower.lower) afterRel.2
    have hB := congrArg (fun j : Joined R MB TM UM B G C O U P Rows Addr => j.lower.lower) beforeRel.2
    rw [hA, hB]; dsimp only [withTcpRows, joinedView]; rw [sameIface]
  have hIpEq : after.joined.lower.upper = before.joined.lower.upper := by
    have hA := congrArg (fun j : Joined R MB TM UM B G C O U P Rows Addr => j.lower.upper) afterRel.2
    have hB := congrArg (fun j : Joined R MB TM UM B G C O U P Rows Addr => j.lower.upper) beforeRel.2
    rw [hA, hB]; dsimp only [withTcpRows, joinedView]; rw [sameIface]
  refine ⟨⟨g₁, h₁, hLinkEq.symm ▸ rel₁⟩, ⟨g₂, h₂, hIpEq.symm ▸ rel₂⟩, ?_, ?_⟩
  · rcases halfIdle with ⟨hTcpPrep, -⟩ | ⟨-, hTcpSame⟩
    · obtain ⟨o', s', es, hPrep', hRel', -⟩ :=
        bundle.m₃.prepare before.concrete.ifaceState.stack.last_now rel₃
      have hEq := Library.ok_inj (hPrep'.symm.trans hTcpPrep)
      simp only [Prod.mk.injEq] at hEq
      exact ⟨g₃ ++ es, h₃, hEq.2 ▸ hRel'⟩
    · exact ⟨g₃, h₃, hTcpSame.symm ▸ rel₃⟩
  · rcases halfIdle with ⟨-, hUdpSame⟩ | ⟨hUdpPrep, -⟩
    · have hUdpEq : after.joined.upper.second = before.joined.upper.second := by
        have hA := congrArg (fun j : Joined R MB TM UM B G C O U P Rows Addr => j.upper.second) afterRel.2
        have hB := congrArg (fun j : Joined R MB TM UM B G C O U P Rows Addr => j.upper.second) beforeRel.2
        rw [hA, hB]; dsimp only [withTcpRows, joinedView]; exact hUdpSame
      exact ⟨g₄, h₄, hUdpEq.symm ▸ rel₄⟩
    · obtain ⟨o', s', es, hPrep', hRel', -⟩ :=
        bundle.m₄.prepare before.concrete.ifaceState.stack.last_now rel₄
      have hEq := Library.ok_inj (hPrep'.symm.trans hUdpPrep)
      simp only [Prod.mk.injEq] at hEq
      exact ⟨g₄ ++ es, h₄, hEq.2 ▸ hRel'⟩

/-- Active settled `TurnHistoryOutcome.settled` extraction for any API whose
reach extracts `LayerStatesLive`. -/
theorem layerStatesLive_of_turnHistoryOutcome_settled
    {Q A : Type} {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {driver : device.Device D} {now : time.Instant}
    {inv : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
    {dev0 : D} {went : iface.Went}
    {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (outcome : TurnHistoryOutcome driver now tcp udp api initial inv dev0 went out)
    (notRetry : went ≠ .Retry) :
    ∃ pt ops, pt.concrete = out ∧
      PollReach tcp udp api initial pt.joined ∧
      TxDeviceTrace driver now dev0 ops out.dev ∧
      inv pt ∧ LayerStatesLive bundle pt.joined := by
  cases outcome with
  | settled _ reach tx live =>
    exact ⟨_, _, rfl, reach, tx, live, extract reach⟩
  | retry _ _ _ _ => exact (notRetry rfl).elim

/-- **Pre-commit receipt for `EgressCursor` under an arbitrary API (no
`chainScheduleApi` required):** both `.exact` and `.afterLowerIdle` yield full
`LayerStatesLive` at the cursor's current concrete point (via
`chain_lower_prepare_none` in the `.afterLowerIdle` branch). -/
theorem layerStatesLive_of_egressCursor_arbitrary_api
    {Q A : Type} {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {driver : device.Device D} {now : time.Instant}
    {inv : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
    {dev0 : D} {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready) :
    ∃ pt ops, pt.concrete = ready ∧
      TxDeviceTrace driver now dev0 ops ready.dev ∧
      inv pt ∧ LayerStatesLive bundle pt.joined := by
  cases cursor with
  | exact reach tx live =>
    exact ⟨_, _, rfl, tx, live, extract reach⟩
  | afterLowerIdle reach tx lower _ _ _ livePost =>
    obtain ⟨-, -, hLivePost⟩ :=
      layerStatesLive_of_lowerCall_idle_arbitrary_api extract reach lower
    exact ⟨_, _, rfl, tx, livePost, hLivePost⟩

/-- Upgraded `EgressCursor` receipt under `chainScheduleApi`: yields both
`PollReach` (via `egress_idle_cursor_exact`) and `LayerStatesLive` at the
current concrete point. -/
theorem layerStatesLive_of_egressCursor_chainScheduleApi
    {driver : device.Device D} {now : time.Instant}
    {inv : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
    {dev0 : D} {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    (cursor : EgressCursor driver now tcp udp
      (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄))) initial inv dev0 ready) :
    ∃ pt ops, pt.concrete = ready ∧
      PollReach tcp udp
        (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄))) initial pt.joined ∧
      TxDeviceTrace driver now dev0 ops ready.dev ∧
      inv pt ∧ LayerStatesLive bundle pt.joined := by
  obtain ⟨pt, ops, hEq, hReach, hTx, hInv⟩ := egress_idle_cursor_exact cursor
  exact ⟨pt, ops, hEq, hReach, hTx, hInv, layerStatesLive_of_reach_schedule hReach⟩

/-- **Pre-commit deferred-retry receipt for `TurnHistoryOutcome.retry`:**
keeps `PollReach` and `LayerStatesLive` attached to `preRetry`, and proves that
for any subsequent `LowerCall` from `mid` to `after` (`.Sent`, `.Full`, or
`.Nothing`), the shared-prepare `RetryHandoff` restores full `PollReach` and
`LayerStatesLive` at `after`. -/
theorem layerStatesLive_of_turnHistoryOutcome_retry
    {Q A : Type} {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {driver : device.Device D} {now : time.Instant}
    {inv : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
    {dev0 : D} {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (outcome : TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Retry out) :
    ∃ (preRetry mid : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr) (ops : List (FrameOp D)),
      mid.concrete = out ∧
      PollReach tcp udp api initial preRetry.joined ∧
      LayerStatesLive bundle preRetry.joined ∧
      TxDeviceTrace driver now dev0 ops out.dev ∧
      inv mid ∧
      (∀ {went : iface.Went} {frame : Option (Slice U8)}
          {after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr},
        LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst mid went frame after →
        ∃ stepOps,
          PollReach tcp udp api initial after.joined ∧
          LayerStatesLive bundle after.joined ∧
          TxDeviceTrace driver now mid.concrete.dev stepOps after.concrete.dev ∧
          stepOps.map FrameOp.bytes = frame.toList) := by
  cases outcome with
  | settled notRetry _ _ _ => exact (notRetry rfl).elim
  | retry reach tx handoff liveMid =>
    refine ⟨_, _, _, rfl, reach, extract reach, tx, liveMid, ?_⟩
    intro went frame after lower
    obtain ⟨stepOps, hReach', hTx', hBytes⟩ := handoff reach lower
    exact ⟨stepOps, hReach', extract hReach', hTx', hBytes⟩

/-- **Phase-accurate upper-layer receipt for `TransportStep.retry`:**
keeps lower facts attached to `preRetry` / `joinedAfterLower` until the handoff
consumes the lower prepare, while proving that `joinedAfterLower` already has
`PollReach` (`Reach.prepare`) and `LayerStatesLive` — so `Rel₃` and `Rel₄`
already hold on `mid.joined.upper = joinedAfterLower.upper` immediately after
the retry step. -/
theorem layerStatesLive_of_transportStep_retry_upper
    {Q A : Type} {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {driver : device.Device D} {now : time.Instant}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {preRetry mid : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (reach : PollReach tcp udp api initial preRetry.joined)
    (retry : TurnStepJoinedByRows driver tcp udp now
      preRetry.concrete.ifaceState preRetry.concrete.dev preRetry.concrete.sockets
      preRetry.control preRetry.joined .Retry []
      mid.concrete.ifaceState mid.concrete.dev mid.concrete.sockets
      mid.control mid.joined) :
    ∃ joinedAfterLower,
      PollReach tcp udp api initial joinedAfterLower ∧
      LayerStatesLive bundle joinedAfterLower ∧
      joinedAfterLower.upper = mid.joined.upper ∧
      (∃ g₃ h₃, Rel₃ mid.joined.upper.first g₃ h₃) ∧
      (∃ g₄ h₄, Rel₄ mid.joined.upper.second g₄ h₄) := by
  rcases preRetry with ⟨⟨s, dev, set⟩, control, joined⟩
  rcases mid with ⟨⟨s', dev', set'⟩, control', joined'⟩
  cases retry with
  | retry _ prep _ _ upperSame _ _ =>
    have hReachAfter := Reach.prepare reach prep
    have hLiveAfter := extract hReachAfter
    obtain ⟨_, _, _, _, g₃, h₃, g₄, h₄, -, -, -, rel₃, rel₄, -, -⟩ := hLiveAfter.unpacked
    refine ⟨_, hReachAfter, hLiveAfter, upperSame, ?_, ?_⟩
    · have hFirst := congrArg (fun p => p.first) upperSame
      exact ⟨g₃, h₃, hFirst ▸ rel₃⟩
    · have hSecond := congrArg (fun p => p.second) upperSame
      exact ⟨g₄, h₄, hSecond ▸ rel₄⟩

/-- Each active transport step yields both upper-layer relations, including
the native retry point before its lower continuation commits the reach. -/
theorem layerStatesLive_of_active_transport_upper
    {Q A : Type} {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {driver : device.Device D} {now : time.Instant}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {went : iface.Went} {ops : List (FrameOp D)}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (reach : PollReach tcp udp api initial before.joined)
    (step : TurnStepJoinedByRows driver tcp udp now
      before.concrete.ifaceState before.concrete.dev before.concrete.sockets before.control before.joined
      went ops after.concrete.ifaceState after.concrete.dev after.concrete.sockets after.control after.joined)
    (active : went ≠ .Nothing) :
    (∃ log calls, Rel₃ after.joined.upper.first log calls) ∧
      (∃ log calls, Rel₄ after.joined.upper.second log calls) := by
  by_cases retry : went = .Retry
  · subst went
    have noFrames : ops = [] := by
      rcases before with ⟨⟨_, _, _⟩, _, _⟩
      rcases after with ⟨⟨_, _, _⟩, _, _⟩
      cases step
      rfl
    subst ops
    obtain ⟨_, _, _, _, tcpLive, udpLive⟩ := layerStatesLive_of_transportStep_retry_upper extract reach step
    exact ⟨tcpLive, udpLive⟩
  · have transmits : went = .Sent ∨ went = .Full := by
      cases went with
      | Nothing => exact (active rfl).elim
      | Retry => exact (retry rfl).elim
      | Sent => exact Or.inl rfl
      | Full => exact Or.inr rfl
    obtain ⟨reached, _⟩ := turn_transmit_reaches reach step transmits
    obtain ⟨_, _, _, _, g₃, h₃, g₄, h₄, _, _, _, tcpLive, udpLive, _, _⟩ := (extract reached).unpacked
    exact ⟨⟨g₃, h₃, tcpLive⟩, ⟨g₄, h₄, udpLive⟩⟩

end Parametric

#print axioms layerStatesLive_of_outerChainInv
#print axioms layerStatesLive_of_reach_schedule
#print axioms layerStatesLive_of_schedule_from
#print axioms layerStatesLive_of_acquire_from
#print axioms layerStatesLive_of_acquire_transport_choice_from
#print axioms layerStatesLive_of_reach_acquire_transport_choice
#print axioms layerStatesLive_choose_transport
#print axioms layerStatesLive_of_reach_transport_choice
#print axioms layerStatesLive_of_reach_base
#print axioms layerStatesLive_of_lower_idle_prepare
#print axioms LayerStatesLive.udpRetryNetworkOfLower
#print axioms LayerStatesLive.udpRetryNetwork
#print axioms udp_active_step_replay_of_layerStatesLive
#print axioms layerStatesLive_of_lowerCall_attempted
#print axioms layerStatesLive_of_lowerCall_idle_chainScheduleApi
#print axioms layerStatesLive_of_lowerCall_idle_arbitrary_api
#print axioms layerStatesLive_of_turnStep_settled
#print axioms layerStatesLive_of_turnStep_nothingHalf
#print axioms layerStatesLive_of_turnHistoryOutcome_settled
#print axioms layerStatesLive_of_egressCursor_arbitrary_api
#print axioms layerStatesLive_of_egressCursor_chainScheduleApi
#print axioms layerStatesLive_of_turnHistoryOutcome_retry
#print axioms layerStatesLive_of_transportStep_retry_upper
#print axioms layerStatesLive_of_active_transport_upper
#print axioms scheduled_upper_send_of_live_emitter

end StackGlue.Poll
