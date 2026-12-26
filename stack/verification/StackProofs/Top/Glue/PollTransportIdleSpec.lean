import LayerJoin.ChainIdle
import StackProofs.Top.Glue.PollHeadline
import StackProofs.Top.Glue.PollLayerLiveHistoryParametric

/-! Standalone schedule call and nested-chain history lift for an actual idle
prepare of exactly one addressed transport member (TCP or UDP) at the observed
clock.

Given `member.prepare ... = ok (none, written)`, the addressed call updates
only that transport, preserving the untouched transport, both protocol numbers,
`holder`, persistent `turn`, lower state, and incoming outer reservation
(`pending`) without emitting any synthetic RFC answer event. The member's
`Lawful.prepare` deferrals lift cleanly through `PairInv` (via
`Merge.grown_first` / `Merge.grown_second`) and outer `ChainInv` (via
`chain_grown`), and `chain_transport_idle_reach_of` composes over any base API
preserving `ChainInv`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackDriven.Prepare (networkTakes transportsTakes)
open StackGlue (tcpLayer udpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Addressed idle-prepare schedule call and API wrapper -/

/-- Separate scheduler call for an actual idle prepare of exactly one
addressed transport member (`tcp` = first, `udp` = second) at the observed
clock, or for the start of the wait of the text TCP holds back. -/
inductive TransportIdleCall where
  | tcp (tick : U64)
  | udp (tick : U64)
  | textWaits
  | runTimers

section GenericApi

variable {L A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ KB Q A' : Type}

local notation "PairS" =>
  layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂
local notation "ChainS" =>
  layer.Chain L PairS (layer.Either Rq₁ Rq₂) Rd N

/-- Extend any joined chain API whose upper layer is a `Pair` with addressed
idle-prepare calls for its first or second transport member.
Updates only the addressed member when `tick = now` and `prepare` returns
`none`; preserves the untouched member, both protocol numbers, `holder`,
persistent `turn`, lower state, and incoming outer reservation (`pending`). -/
def chainTransportIdleApiOf
    (first : layer.Layer A Rq₁ Rd N) (second : layer.Layer B Rq₂ Rd N) (waits timers : A → U64 → Result A)
    (api : Api ChainS Q A') : Api ChainS (Sum Q TransportIdleCall) (Sum A' Bool) where
  admits state request := match request with
    | .inl q => api.admits state q
    | .inr (.tcp tick) => ∃ written, first.prepare state.upper.first tick = ok (none, written)
    | .inr (.udp tick) => ∃ written, second.prepare state.upper.second tick = ok (none, written)
    | .inr .textWaits => True
    | .inr .runTimers => True
  call state now request := match request with
    | .inl q => do
      let (answer, next) ← api.call state now q
      ok (.inl answer, next)
    | .inr (.tcp tick) =>
      if tick = now then do
        let (offer, prepared) ← first.prepare state.upper.first tick
        match offer with
        | none => ok (.inr true, { state with upper := { state.upper with first := prepared } })
        | some _ => ok (.inr false, state)
      else ok (.inr false, state)
    | .inr (.udp tick) =>
      if tick = now then do
        let (offer, prepared) ← second.prepare state.upper.second tick
        match offer with
        | none => ok (.inr true, { state with upper := { state.upper with second := prepared } })
        | some _ => ok (.inr false, state)
      else ok (.inr false, state)
    | .inr .textWaits => do
      let waiting ← waits state.upper.first now
      ok (.inr true, { state with upper := { state.upper with first := waiting } })
    | .inr .runTimers => do
      let timed ← timers state.upper.first now
      ok (.inr true, { state with upper := { state.upper with first := timed } })

theorem chainTransportIdleApiOf.call_tcp
    {first : layer.Layer A Rq₁ Rd N} {second : layer.Layer B Rq₂ Rd N} {waits timers : A → U64 → Result A}
    {api : Api ChainS Q A'} {state : ChainS} {written : A} {tick : U64}
    (idle : first.prepare state.upper.first tick = ok (none, written)) :
    (chainTransportIdleApiOf first second waits timers api).call state tick (.inr (.tcp tick)) =
      ok (.inr true, { state with upper := { state.upper with first := written } }) := by
  simp [chainTransportIdleApiOf, idle]

theorem chainTransportIdleApiOf.call_udp
    {first : layer.Layer A Rq₁ Rd N} {second : layer.Layer B Rq₂ Rd N} {waits timers : A → U64 → Result A}
    {api : Api ChainS Q A'} {state : ChainS} {written : B} {tick : U64}
    (idle : second.prepare state.upper.second tick = ok (none, written)) :
    (chainTransportIdleApiOf first second waits timers api).call state tick (.inr (.udp tick)) =
      ok (.inr true, { state with upper := { state.upper with second := written } }) := by
  simp [chainTransportIdleApiOf, idle]

end GenericApi

section StackApi

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- Wrap any joined-stack API with single-member addressed idle-prepare calls for TCP and UDP. -/
abbrev chainTransportIdleApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) : Api Layers (Sum Q TransportIdleCall) (Sum A Bool) :=
  chainTransportIdleApiOf
    (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst)
    (udpLayer udp.fictionet_layer_udpmemoryMemoryInst)
    (fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst)
    (fictionet_layer_tcp.Tcp.run_timers tcp.fictionet_layer_tcpmemoryMemoryInst) api

/-- Open poll API extended with single-member addressed idle-prepare calls for TCP and UDP. -/
abbrev openPollTransportIdleApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) :
    Api Layers
      (Sum (Sum (layer.Either TcpLayerTopJoin.TcpSettleCall UdpLayerTop.UdpPullCall) ChainScheduleCall)
        TransportIdleCall)
      (Sum (Sum (layer.Either TcpLayerTopJoin.TcpSettleAnswer UdpLayerTop.UdpPullAnswer) Bool) Bool) :=
  chainTransportIdleApi tcp udp (openPollApi tcp udp deviceMtu)

theorem chainTransportIdleApi.call_tcp
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {state : Layers}
    {written : fictionet_layer_tcp.Tcp TM B G C O} {tick : U64}
    (idle : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare state.upper.first tick = ok (none, written)) :
    (chainTransportIdleApi tcp udp api).call state tick (.inr (.tcp tick)) =
      ok (.inr true, { state with upper := { state.upper with first := written } }) :=
  chainTransportIdleApiOf.call_tcp idle

theorem chainTransportIdleApi.call_udp
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {state : Layers}
    {written : fictionet_layer_udp.Udp UM U P Rows Addr} {tick : U64}
    (idle : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare state.upper.second tick = ok (none, written)) :
    (chainTransportIdleApi tcp udp api).call state tick (.inr (.udp tick)) =
      ok (.inr true, { state with upper := { state.upper with second := written } }) :=
  chainTransportIdleApiOf.call_udp idle

end StackApi

end StackGlue.Poll

/-! ## Section 2: `Reach` lifts into `chainTransportIdleApiOf` -/

namespace Machines.Calls

/-- Lift any joined-chain `Reach` trace into `chainTransportIdleApiOf`. -/
theorem Reach.withTransportIdleCallsOf
    {L A B Bl₀ Bl Ab₁ Ab₂ Rf₀ Rf Ur₁ Ur₂ Rq₁ Rq₂ Rd₀ Rd N KA KB KChain Q A' : Type}
    {first : layer.Layer A Rq₁ Rd N} {second : layer.Layer B Rq₂ Rd N} {waits timers : A → U64 → Result A}
    {chain : layer.Takes (layer.Chain L
        (layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂) (layer.Either Rq₁ Rq₂) Rd N)
      Bl₀ (layer.Either Ab₁ Ab₂) Rf₀ (layer.Either Ur₁ Ur₂) (layer.Either Rq₁ Rq₂) Rd₀ N KChain}
    {api : Api (layer.Chain L (layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂)
      (layer.Either Rq₁ Rq₂) Rd N) Q A'}
    {backUp : layer.Either Ur₁ Ur₂ → layer.Either Ab₁ Ab₂ → Prop}
    {sized : layer.Either Rq₁ Rq₂ → Nat → Prop}
    {initial final : layer.Chain L (layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂)
      (layer.Either Rq₁ Rq₂) Rd N}
    (run : Reach chain api backUp initial sized final) :
    Reach chain (StackGlue.Poll.chainTransportIdleApiOf first second waits timers api) backUp initial sized final := by
  refine run.oneCall
    (P := Reach chain (StackGlue.Poll.chainTransportIdleApiOf first second waits timers api) backUp initial sized)
    .start ?_
  intro before after tick kind reached step
  cases step with
  | arrive e neq => exact .arrive reached e neq
  | refused arrive backs refuse => exact .refused reached arrive backs refuse
  | release arrive release => exact .release reached arrive release
  | heldRefused arrive held backs refuse release => exact .heldRefused reached arrive held backs refuse release
  | @call _ request answer admitted returned =>
    refine .call (now := tick) (q := .inl request) (x := .inl answer) reached admitted ?_
    simp [StackGlue.Poll.chainTransportIdleApiOf, returned]
  | pull e => exact .pull reached e
  | pulledRefused pull backs refuse => exact .pulledRefused reached pull backs refuse
  | want e => exact .want reached e
  | prepare e => exact .prepare reached e
  | emit prepare len emit => exact .emit reached prepare len emit
  | unsent prepare unsent => exact .unsent reached prepare unsent
  | deferred prepare defer => exact .deferred reached prepare defer
  | wrap header len sized wrap => exact .wrap reached header len sized wrap

/-- Lift any joined-stack `PollReach` trace into `chainTransportIdleApi`. -/
theorem Reach.withTransportIdleCalls
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr Q A : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {api : Api (StackGlue.Poll.Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {initial final : StackGlue.Poll.Joined R MB TM UM B G C O U P Rows Addr}
    (run : StackGlue.Poll.PollReach tcp udp api initial final) :
    StackGlue.Poll.PollReach tcp udp (StackGlue.Poll.chainTransportIdleApi tcp udp api) initial final :=
  run.withTransportIdleCallsOf

end Machines.Calls

namespace StackGlue.Poll

section IdleReachSteps

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- Replay one actual idle TCP prepare under `chainTransportIdleApi`, updating
only TCP while preserving UDP (including any stale `chosen`), both protocol
numbers, `holder`, persistent `turn`, lower state, and outer reservation. -/
theorem tcp_idle_prepare_reaches {Q A : Type} {api : Api Layers Q A} {initial current : Layers}
    {written : fictionet_layer_tcp.Tcp TM B G C O} {tick : U64}
    (prior : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial current)
    (idle : (tcpLayer Tcp).prepare current.upper.first tick = ok (none, written)) :
    PollReach tcp udp (chainTransportIdleApi tcp udp api) initial
      { current with upper := { current.upper with first := written } } :=
  Reach.call (now := tick) (q := .inr (.tcp tick)) (x := .inr true)
    prior ⟨written, idle⟩ (chainTransportIdleApi.call_tcp idle)

/-- Replay one actual idle UDP prepare under `chainTransportIdleApi`, updating
only UDP while preserving TCP, both protocol numbers, `holder`, persistent
`turn`, lower state, and outer reservation. -/
theorem udp_idle_prepare_reaches {Q A : Type} {api : Api Layers Q A} {initial current : Layers}
    {written : fictionet_layer_udp.Udp UM U P Rows Addr} {tick : U64}
    (prior : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial current)
    (idle : (udpLayer Udp).prepare current.upper.second tick = ok (none, written)) :
    PollReach tcp udp (chainTransportIdleApi tcp udp api) initial
      { current with upper := { current.upper with second := written } } :=
  Reach.call (now := tick) (q := .inr (.udp tick)) (x := .inr true)
    prior ⟨written, idle⟩ (chainTransportIdleApi.call_udp idle)

/-- Replay TCP's call that starts the wait of held text, updating only TCP. -/
theorem tcp_text_waits_reaches {Q A : Type} {api : Api Layers Q A} {initial current : Layers}
    {written : fictionet_layer_tcp.Tcp TM B G C O} {tick : U64}
    (prior : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial current)
    (waits : fictionet_layer_tcp.Tcp.held_text_waits Tcp current.upper.first tick = ok written) :
    PollReach tcp udp (chainTransportIdleApi tcp udp api) initial
      { current with upper := { current.upper with first := written } } :=
  Reach.call (now := tick) (q := .inr .textWaits) (x := .inr true)
    prior trivial (by simp [chainTransportIdleApiOf, waits])

/-- Replay TCP's call that runs its timers, updating only TCP. -/
theorem tcp_run_timers_reaches {Q A : Type} {api : Api Layers Q A} {initial current : Layers}
    {written : fictionet_layer_tcp.Tcp TM B G C O} {tick : U64}
    (prior : PollReach tcp udp (chainTransportIdleApi tcp udp api) initial current)
    (timers : fictionet_layer_tcp.Tcp.run_timers Tcp current.upper.first tick = ok written) :
    PollReach tcp udp (chainTransportIdleApi tcp udp api) initial
      { current with upper := { current.upper with first := written } } :=
  Reach.call (now := tick) (q := .inr .runTimers) (x := .inr true)
    prior trivial (by simp [chainTransportIdleApiOf, timers])

/-- Replay an idle lower prepare under `chainTransportIdleApi` wrapped around `chainScheduleApi`. -/
theorem lower_idle_reaches_with_transport_idle {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {before after : Point}
    (reach : PollReach tcp udp
      (chainTransportIdleApi tcp udp (chainScheduleApi (networkTakes R MB) (transportsTakes Tcp Udp).LayerInst api))
      initial before.joined)
    (idle : LowerCall driver now Tcp Udp before .Nothing none after) :
    PollReach tcp udp
      (chainTransportIdleApi tcp udp (chainScheduleApi (networkTakes R MB) (transportsTakes Tcp Udp).LayerInst api))
      initial after.joined :=
  reach.append ((lower_idle_reaches Reach.start idle).withTransportIdleCalls)

end IdleReachSteps

/-! ## Section 3: Member `Lawful.prepare` lift through `PairInv` and outer `ChainInv` -/

section PairAndChainHistory

variable {L A B Bl₀ Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd₀ Rd Rf₀ Rf Q₀ A₀ Q₁ Q₂ X₁ X₂ N KL KA KB : Type}
  {lo : layer.Takes L Bl₀ Bl Rf₀ (layer.PairRefusal Bl Rf) Rd Rd₀ N KL}
  {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {num : layer.Routed Bl} {a₁ : Api A Q₁ X₁} {a₂ : Api B Q₂ X₂} {bA bB : Nat}
  {backMid : Rf → Bl → Prop} {u₁ : Ur₁ → Ab₁ → Prop} {u₂ : Ur₂ → Ab₂ → Prop}
  {lowerInv : L → List (Ev Bl₀ Bl Rd (layer.PairRefusal Bl Rf) Rd₀ Rf₀ Q₀ A₀ N) → Prop}
  {IA : A → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → Prop}
  {IB : B → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N) → Prop}
  {szA : Rq₁ → Nat → Prop} {szB : Rq₂ → Nat → Prop} {szMid : Rd → Nat → Prop}
  {okT : U64 → Prop} {dA : A → U64 → Prop} {dB : B → U64 → Prop} {okA okB : Bl → Prop}

local notation "PairS" => layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂
local notation "ChainS" => layer.Chain L PairS (layer.Either Rq₁ Rq₂) Rd N
local notation "PairH" => List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)
local notation "ChainH" => List (Ev Bl₀ (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd₀ Rf₀ (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)

/-- An actual idle `prepare` of the first pair member lifts its `Lawful.prepare`
writeback and deferrals through `PairInv`, keeping the second member, both
protocol numbers, `holder`, and persistent `turn` unchanged. -/
theorem pair_first_prepare_none
    (hA : Lawful la a₁ bA backMid u₁ IA szA szMid okT dA okA)
    {s : PairS} {tick : U64} {written : A} {H : PairH}
    (timeOk : okT tick) (inv : PairInv num IA IB s H)
    (idle : la.LayerInst.prepare s.first tick = ok (none, written)) :
    ∃ H', GrownOnly (dA s.first tick) (callTime tick) H H' ∧
      PairInv num IA IB ({ s with first := written } : PairS) H' := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  obtain ⟨o₁, w₁, h₁', ep₁, g₁, j₁, _⟩ := hA.prepare tick timeOk i₁
  rw [idle] at ep₁
  simp only [ok.injEq, Prod.mk.injEq] at ep₁
  obtain ⟨rfl, rfl⟩ := ep₁
  obtain ⟨H', gH, mg'⟩ := mg.grown_first g₁
  exact ⟨H', gH, h₁', h₂, j₁, i₂, mg'⟩

/-- An actual idle `prepare` of the second pair member lifts its `Lawful.prepare`
writeback and deferrals through `PairInv`, keeping the first member, both
protocol numbers, `holder`, and persistent `turn` unchanged. -/
theorem pair_second_prepare_none
    (hB : Lawful lb a₂ bB backMid u₂ IB szB szMid okT dB okB)
    {s : PairS} {tick : U64} {written : B} {H : PairH}
    (timeOk : okT tick) (inv : PairInv num IA IB s H)
    (idle : lb.LayerInst.prepare s.second tick = ok (none, written)) :
    ∃ H', GrownOnly (dB s.second tick) (callTime tick) H H' ∧
      PairInv num IA IB ({ s with second := written } : PairS) H' := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  obtain ⟨o₂, w₂, h₂', ep₂, g₂, j₂, _⟩ := hB.prepare tick timeOk i₂
  rw [idle] at ep₂
  simp only [ok.injEq, Prod.mk.injEq] at ep₂
  obtain ⟨rfl, rfl⟩ := ep₂
  obtain ⟨H', gH, mg'⟩ := mg.grown_second g₂
  exact ⟨H', gH, h₁, h₂', i₁, j₂, mg'⟩

/-- Lift an actual idle `prepare` of the first pair member through outer
`ChainInv`, keeping lower state/history and the incoming outer reservation
(`state.pending`) untouched while carrying all actual deferrals. -/
theorem chain_pair_first_prepare_none
    (hA : Lawful la a₁ bA backMid u₁ IA szA szMid okT dA okA)
    {state : ChainS} {tick : U64} {written : A} {history : ChainH}
    (timeOk : okT tick)
    (inv : ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB) state history)
    (idle : la.LayerInst.prepare state.upper.first tick = ok (none, written)) :
    ∃ nextHistory, GrownOnly (dA state.upper.first tick) (callTime tick) history nextHistory ∧
      ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB)
        { state with upper := { state.upper with first := written } } nextHistory :=
  chain_upper_writeback inv (fun _ related => pair_first_prepare_none hA timeOk related idle)

/-- Lift an actual idle `prepare` of the second pair member through outer
`ChainInv`, keeping lower state/history and the incoming outer reservation
(`state.pending`) untouched while carrying all actual deferrals. -/
theorem chain_pair_second_prepare_none
    (hB : Lawful lb a₂ bB backMid u₂ IB szB szMid okT dB okB)
    {state : ChainS} {tick : U64} {written : B} {history : ChainH}
    (timeOk : okT tick)
    (inv : ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB) state history)
    (idle : lb.LayerInst.prepare state.upper.second tick = ok (none, written)) :
    ∃ nextHistory, GrownOnly (dB state.upper.second tick) (callTime tick) history nextHistory ∧
      ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB)
        { state with upper := { state.upper with second := written } } nextHistory :=
  chain_upper_writeback inv (fun _ related => pair_second_prepare_none hB timeOk related idle)

/-- A call on the first pair member that hands nothing up or down keeps its histories, whatever its log gains. -/
abbrev TextWaitsStep (waits : A → U64 → Result A) (I : A → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → Prop) : Prop :=
  ∀ {s s' : A} {h} {now : U64}, I s h → waits s now = ok s' → I s' h

/-- Such a call on the first pair member keeps every history of the outer `ChainInv`. -/
theorem chain_pair_first_text_waits {waits : A → U64 → Result A} (hW : TextWaitsStep waits IA)
    {state : ChainS} {now : U64} {written : A} {history : ChainH}
    (inv : ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB) state history)
    (ran : waits state.upper.first now = ok written) :
    ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB)
      { state with upper := { state.upper with first := written } } history := by
  obtain ⟨_, _, lower, ⟨_, _, first, second, merge⟩, frame⟩ := inv
  exact ⟨_, _, lower, ⟨_, _, hW first ran, second, merge⟩, frame⟩

/-! ## Section 4: Composable `Reach` preservation and four-layer headline -/

/-- Completely API-generic `Reach` preservation for `chainTransportIdleApiOf`:
composes with any `baseApi` (such as `chainApi`, `chainScheduleApi`, or an
addressed active-choice API) whose `Reach` preserves outer `ChainInv`. -/
theorem chain_transport_idle_reach_of
    {KChain QBase ABase : Type}
    {chain : layer.Takes ChainS Bl₀ (layer.Either Ab₁ Ab₂) Rf₀ (layer.Either Ur₁ Ur₂)
      (layer.Either Rq₁ Rq₂) Rd₀ N KChain}
    {baseApi : Api ChainS QBase ABase}
    {backUp : layer.Either Ur₁ Ur₂ → layer.Either Ab₁ Ab₂ → Prop}
    {sizedUp : layer.Either Rq₁ Rq₂ → Nat → Prop}
    (hA : Lawful la a₁ bA backMid u₁ IA szA szMid (fun _ => True) dA okA)
    (hB : Lawful lb a₂ bB backMid u₂ IB szB szMid (fun _ => True) dB okB)
    {waits timers : A → U64 → Result A} (hW : TextWaitsStep waits IA) (hT : TextWaitsStep timers IA)
    (baseStep : ∀ {before after history},
      Reach chain baseApi backUp before sizedUp after →
      ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB) before history →
      ∃ nextHistory, ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB) after nextHistory)
    {initial final : ChainS}
    (run : Reach chain (chainTransportIdleApiOf la.LayerInst lb.LayerInst waits timers baseApi)
      backUp initial sizedUp final)
    {history : ChainH}
    (start : ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB) initial history) :
    ∃ nextHistory, ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB) final nextHistory := by
  refine run.oneCall
    (P := fun state => ∃ h, ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB) state h)
    ⟨history, start⟩ ?_
  intro before after now kind witnessed step
  obtain ⟨h, inv⟩ := witnessed
  cases step with
  | @call _ request answer admitted returned =>
    cases request with
    | inl q =>
      change baseApi.admits before q at admitted
      change (do
        let (value, state) ← baseApi.call before now q
        ok (Sum.inl value, state)) = ok (answer, after) at returned
      obtain ⟨⟨value, state⟩, called, hok⟩ := Library.bind_ok_inv returned
      have hstate : state = after := congrArg Prod.snd (Library.ok_inj hok)
      subst hstate
      exact baseStep (.call (now := now) (q := q) (x := value) .start admitted called) inv
    | inr idleReq =>
      cases idleReq with
      | tcp tick =>
        obtain ⟨written, idle⟩ := admitted
        by_cases current : tick = now
        · subst tick
          have eq := (chainTransportIdleApiOf.call_tcp idle).symm.trans returned
          simp only [ok.injEq, Prod.mk.injEq] at eq
          obtain ⟨_, rfl⟩ := eq
          obtain ⟨h', _, kept⟩ := chain_pair_first_prepare_none hA trivial inv idle
          exact ⟨h', kept⟩
        · simp [chainTransportIdleApiOf, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
      | udp tick =>
        obtain ⟨written, idle⟩ := admitted
        by_cases current : tick = now
        · subst tick
          have eq := (chainTransportIdleApiOf.call_udp idle).symm.trans returned
          simp only [ok.injEq, Prod.mk.injEq] at eq
          obtain ⟨_, rfl⟩ := eq
          obtain ⟨h', _, kept⟩ := chain_pair_second_prepare_none hB trivial inv idle
          exact ⟨h', kept⟩
        · simp [chainTransportIdleApiOf, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
      | textWaits =>
        obtain ⟨_, ran, done⟩ := Library.bind_ok_inv returned
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj done
        exact ⟨h, chain_pair_first_text_waits hW inv ran⟩
      | runTimers =>
        obtain ⟨_, ran, done⟩ := Library.bind_ok_inv returned
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj done
        exact ⟨h, chain_pair_first_text_waits hT inv ran⟩
  | arrive e neq => exact baseStep (.arrive .start e neq) inv
  | refused arrive backs refuse => exact baseStep (.refused .start arrive backs refuse) inv
  | release arrive release => exact baseStep (.release .start arrive release) inv
  | heldRefused arrive held backs refuse release =>
    exact baseStep (.heldRefused .start arrive held backs refuse release) inv
  | pull e => exact baseStep (.pull .start e) inv
  | pulledRefused pull backs refuse => exact baseStep (.pulledRefused .start pull backs refuse) inv
  | want e => exact baseStep (.want .start e) inv
  | prepare e => exact baseStep (.prepare .start e) inv
  | emit prepare len emit => exact baseStep (.emit .start prepare len emit) inv
  | unsent prepare unsent => exact baseStep (.unsent .start prepare unsent) inv
  | deferred prepare defer => exact baseStep (.deferred .start prepare defer) inv
  | wrap header len sized wrap => exact baseStep (.wrap .start header len sized wrap) inv

/-- Instantiate `chain_transport_idle_reach_of` over `chainScheduleApi`. -/
theorem chain_transport_idle_schedule_reach
    {KChain : Type}
    {chain : layer.Takes ChainS Bl₀ (layer.Either Ab₁ Ab₂) Rf₀ (layer.Either Ur₁ Ur₂)
      (layer.Either Rq₁ Rq₂) Rd₀ N KChain}
    {baseApi : Api ChainS (layer.Either Q₁ Q₂) (layer.Either X₁ X₂)}
    {lowerApi : Api L Q₀ A₀} {lowerBound chainBound upperBound : Nat}
    {back : Rf₀ → Bl₀ → Prop}
    {backUp : layer.Either Ur₁ Ur₂ → layer.Either Ab₁ Ab₂ → Prop}
    {sizedUp : layer.Either Rq₁ Rq₂ → Nat → Prop} {sizedDown : Rd₀ → Nat → Prop}
    {lowerInside : L → U64 → Prop} {chainInside : ChainS → U64 → Prop}
    {upperApi : Api PairS (layer.Either Q₁ Q₂) (layer.Either X₁ X₂)}
    {upperInside : PairS → U64 → Prop} {upperArrival : Bl → Prop}
    (lowerLaws : Lawful lo lowerApi lowerBound back (pairBack backMid) lowerInv szMid sizedDown
      (fun _ => True) lowerInside)
    (hA : Lawful la a₁ bA backMid u₁ IA szA szMid (fun _ => True) dA okA)
    (hB : Lawful lb a₂ bB backMid u₂ IB szB szMid (fun _ => True) dB okB)
    {waits timers : A → U64 → Result A} (hW : TextWaitsStep waits IA) (hT : TextWaitsStep timers IA)
    (upperLaws : Lawful (pairT num lb la) upperApi upperBound (pairBack backMid) backUp
      (PairInv num IA IB) sizedUp szMid (fun _ => True) upperInside upperArrival)
    (res : JoinResolution lo (pairT num lb la) lowerInv (PairInv num IA IB) (fun _ => True))
    (chainLaws : Lawful chain baseApi chainBound back backUp
      (ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB))
      sizedUp sizedDown (fun _ => True) chainInside)
    (answers : Answers chain backUp (ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB)))
    {initial final : ChainS}
    (run : Reach chain
      (chainTransportIdleApiOf la.LayerInst lb.LayerInst waits timers
        (chainScheduleApi lo (pairT num lb la).LayerInst baseApi))
      backUp initial sizedUp final)
    {history : ChainH}
    (start : ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB) initial history) :
    ∃ nextHistory, ChainInv lo (pairT num lb la) lowerInv (PairInv num IA IB) final nextHistory :=
  chain_transport_idle_reach_of hA hB hW hT
    (fun one inv => chain_schedule_reach lowerLaws upperLaws res chainLaws answers one inv)
    run start

end PairAndChainHistory

section FourLayer

variable {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rq Rq₀ Rq₁ Rq₂ Rd Rf Rf' Ur Ur₁ Ur₂ : Type}
  {Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ N KL KL₂ KA KB : Type}
  {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}

/-- Four-layer stack refinement matching `iface_reach_joined_recorded` while
admitting single-member addressed idle-prepare calls on TCP or UDP alongside
`chainScheduleApi`. -/
theorem iface_reach_joined_recorded_with_transport_idle
    {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
    {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'} {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂) (Item Rq Ur)}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₁ : Rq → Nat → Prop} {sz₀ : Rd → Nat → Prop} {al₁ al₂ al₃ al₄ : Bool}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀ al₁)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂)
    {ev₃ ev₄ : Option (Ab' → Prop)}
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ al₃ ev₃)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ al₄ ev₄)
    (hand : HandsOff (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (nh₁ : ∀ t now b t', l₁.arrive t now b ≠ ok (.Held, t'))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {ci : Q₂ → Bool} {ai : A₂ → Bool}
    {Lessoni : Type} {ti : layer.Told _ Lessoni} {rix : layer.Learns _ Lessoni} {vi : Lessoni → Prop}
    (joini : JoinLessons l₁ l₂ ti rix (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      bk₁ (pairBack bk₂) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons (chainT l₂ l₁ ti rix) (pairT num u₂ u₁) t rx
      (Unlessoned ci ai (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) (fun _ => True))
    (res : JoinResolution (chainT l₂ l₁ ti rix) (pairT num u₂ u₁)
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    {waits timers : A₀ → U64 → Result A₀} (hW : TextWaitsStep waits (fun s h => ∃ l, Rel₃ s l h))
    (hT : TextWaitsStep timers (fun s h => ∃ l, Rel₃ s l h))
    {s₀ s}
    (run : Reach (chainT (pairT num u₂ u₁) (chainT l₂ l₁ ti rix) t rx)
      (chainTransportIdleApiOf u₁.LayerInst u₂.LayerInst waits timers
        (chainScheduleApi (chainT l₂ l₁ ti rix) (pairT num u₂ u₁).LayerInst (chainApi (pairApi a₃ a₄))))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower.lower [] []) (start₂ : Rel₂ s₀.lower.upper [] [])
    (start₃ : Rel₃ s₀.upper.first [] []) (start₄ : Rel₄ s₀.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower.lower g₁ h₁ ∧ Rel₂ s.lower.upper g₂ h₂ ∧ Rel₃ s.upper.first g₃ h₃ ∧
      Rel₄ s.upper.second g₄ h₄ ∧ Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ci ai r₂ rd₂ r₃ rd₃ r₄ rd₄ num
        s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hC := chain_lawful joini.toHeldLessons insideRetry resi m₁.lawful m₁.answers m₂.lawful
    p₂.ofRel (by omega) (fun _ _ _ _ _ => trivial)
  have haC := chain_answers joini resi m₁.lawful m₁.answers m₂.lawful m₂.answers
    (fun _ _ _ _ _ => trivial)
  have hP := pair_lawful (num := num) m₃.lawful m₄.lawful fwd₃ fwd₄ total
  have haP := pair_answers (num := num) m₃.lawful m₄.lawful m₃.answers m₄.answers total
  have hc := chain_lawful join.toHeldLessons retries (res.unlessoned ci ai) hC.unlessoned
    haC.unlessoned hP (pair_padsNothing p₃.ofRel p₄.ofRel) hb hand.unlessoned
  have ha := chain_answers join (res.unlessoned ci ai) hC.unlessoned haC.unlessoned hP haP
    hand.unlessoned
  obtain ⟨_, -, H, ⟨hC', ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, lk₁, -, -, -, eu, ea, eh₁, -, -⟩, rfl⟩,
      ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk, -, -, -, -, -, -⟩ :=
    chain_transport_idle_schedule_reach hC.unlessoned m₃.lawful m₄.lawful hW hT hP
      (res.unlessoned ci ai) hc ha run (history := [])
      ⟨[], [], ⟨[], ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, Linked.nil, rfl, rfl,
        rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩, rfl⟩,
        ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, Linked.nil, rfl, rfl, rfl, rfl,
        rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  refine ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨m₁.kept rel₁, m₂.kept rel₂, lk₁.records⟩,
    ⟨m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, ⟨?_, ?_⟩, mg⟩⟩
  have nl : losts hC' = [] := by
    rcases eh₁ with e | ⟨⟨t, n, b, t', e⟩, -⟩
    · exact e
    · exact absurd e (nh₁ t n b t')
  · rw [← lk.up, ups_unlesson, ups_unlesson, ← eu, outs_of_losts _ nl]
  · rw [← lk.down, aboves_unlesson, aboves_unlesson, ea]

end FourLayer

/-! ## Section 5: `ParametricJoinedBundle` live extraction -/

section ParametricLive

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
  {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
  {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
  {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
  {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
  {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
  {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop} {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
  {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
  {bk₂ : fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
  {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
  {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
  {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
  {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
  {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
  {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
  {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
  {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)} {initial : Joined R MB TM UM B G C O U P Rows Addr}

local notation "Bundle" =>
  ParametricJoinedBundle R MB tcp udp a₃ a₄
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial

/-- API-independent transfer of `LayerStatesLive` across an actual idle TCP
prepare, keeping UDP, lower state, and incoming outer reservation untouched. -/
theorem layerStatesLive_of_transport_idle_tcp {bundle : Bundle}
    {pre : Joined R MB TM UM B G C O U P Rows Addr}
    {written : fictionet_layer_tcp.Tcp TM B G C O} {tick : U64}
    (livePre : LayerStatesLive bundle pre)
    (idle : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare pre.upper.first tick = ok (none, written)) :
    LayerStatesLive bundle { pre with upper := { pre.upper with first := written } } := by
  obtain ⟨H, hInv⟩ := livePre.outerInv
  obtain ⟨H', -, hInv'⟩ := chain_pair_first_prepare_none bundle.m₃.lawful trivial hInv idle
  exact layerStatesLive_of_outerChainInv ⟨H', hInv'⟩

/-- API-independent transfer of `LayerStatesLive` across an actual idle UDP
prepare, keeping TCP, lower state, and incoming outer reservation untouched. -/
theorem layerStatesLive_of_transport_idle_udp {bundle : Bundle}
    {pre : Joined R MB TM UM B G C O U P Rows Addr}
    {written : fictionet_layer_udp.Udp UM U P Rows Addr} {tick : U64}
    (livePre : LayerStatesLive bundle pre)
    (idle : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare pre.upper.second tick = ok (none, written)) :
    LayerStatesLive bundle { pre with upper := { pre.upper with second := written } } := by
  obtain ⟨H, hInv⟩ := livePre.outerInv
  obtain ⟨H', -, hInv'⟩ := chain_pair_second_prepare_none bundle.m₄.lawful trivial hInv idle
  exact layerStatesLive_of_outerChainInv ⟨H', hInv'⟩

/-- Generic `LayerStatesLive` extraction under `chainTransportIdleApi tcp udp baseApi`
for any `baseApi` preserving `OuterChainInv bundle`. -/
theorem layerStatesLive_of_reach_transport_idle_of {QBase ABase : Type}
    {baseApi : Api (Joined R MB TM UM B G C O U P Rows Addr) QBase ABase}
    {bundle : Bundle} {pre s : Joined R MB TM UM B G C O U P Rows Addr}
    (baseStep : ∀ {before after}, PollReach tcp udp baseApi before after →
      OuterChainInv bundle before → OuterChainInv bundle after)
    (run : PollReach tcp udp (chainTransportIdleApi tcp udp baseApi) pre s)
    (seed : OuterChainInv bundle pre := by exact (layerStatesLive_start (bundle := bundle)).outerInv) :
    LayerStatesLive bundle s := by
  obtain ⟨H₀, hStart⟩ := seed
  obtain ⟨H, hInv⟩ := chain_transport_idle_reach_of bundle.m₃.lawful bundle.m₄.lawful bundle.textWaits bundle.runTimers
    (fun one inv => baseStep one ⟨_, inv⟩) run hStart
  exact layerStatesLive_of_outerChainInv ⟨H, hInv⟩

/-- Direct `LayerStatesLive` extraction under `chainTransportIdleApi` wrapped
around `chainScheduleApi` (specializing directly to `openPollTransportIdleApi`). -/
theorem layerStatesLive_of_reach_transport_idle_schedule {bundle : Bundle}
    {s : Joined R MB TM UM B G C O U P Rows Addr}
    (run : PollReach tcp udp
      (chainTransportIdleApi tcp udp (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄))))
      initial s) :
    LayerStatesLive bundle s := by
  have hC := chain_lawful bundle.joini.toHeldLessons bundle.insideRetry bundle.resi
    bundle.m₁.lawful bundle.m₁.answers bundle.m₂.lawful bundle.p₂.ofRel
    (Nat.le_trans (Nat.le_add_right _ _) bundle.hb) bundle.hand₁
  have haC := chain_answers bundle.joini bundle.resi bundle.m₁.lawful bundle.m₁.answers
    bundle.m₂.lawful bundle.m₂.answers bundle.hand₁
  have hP := pair_lawful (num := ipUpRouted) bundle.m₃.lawful bundle.m₄.lawful
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  have haP := pair_answers (num := ipUpRouted) bundle.m₃.lawful bundle.m₄.lawful
    bundle.m₃.answers bundle.m₄.answers ipUpRouted_total
  have hc := chain_lawful bundle.join.toHeldLessons bundle.retries
    (bundle.res.unlessoned ipLessonCall ipLessonAnswer) hC.unlessoned haC.unlessoned hP
    (pair_padsNothing bundle.p₃.ofRel bundle.p₄.ofRel) bundle.hb bundle.hand.unlessoned
  have ha := chain_answers bundle.join (bundle.res.unlessoned ipLessonCall ipLessonAnswer)
    hC.unlessoned haC.unlessoned hP haP bundle.hand.unlessoned
  exact layerStatesLive_of_reach_transport_idle_of
    (fun one ⟨_, inv⟩ =>
      chain_schedule_reach hC.unlessoned hP (bundle.res.unlessoned ipLessonCall ipLessonAnswer)
        hc ha one inv)
    run

end ParametricLive

#print axioms chainTransportIdleApiOf.call_tcp
#print axioms chainTransportIdleApiOf.call_udp
#print axioms chainTransportIdleApi.call_tcp
#print axioms chainTransportIdleApi.call_udp
#print axioms Machines.Calls.Reach.withTransportIdleCallsOf
#print axioms Machines.Calls.Reach.withTransportIdleCalls
#print axioms tcp_idle_prepare_reaches
#print axioms udp_idle_prepare_reaches
#print axioms lower_idle_reaches_with_transport_idle
#print axioms pair_first_prepare_none
#print axioms pair_second_prepare_none
#print axioms chain_pair_first_prepare_none
#print axioms chain_pair_second_prepare_none
#print axioms tcp_text_waits_reaches
#print axioms chain_pair_first_text_waits
#print axioms chain_transport_idle_reach_of
#print axioms chain_transport_idle_schedule_reach
#print axioms iface_reach_joined_recorded_with_transport_idle
#print axioms layerStatesLive_of_transport_idle_tcp
#print axioms layerStatesLive_of_transport_idle_udp
#print axioms layerStatesLive_of_reach_transport_idle_of
#print axioms layerStatesLive_of_reach_transport_idle_schedule

end StackGlue.Poll
