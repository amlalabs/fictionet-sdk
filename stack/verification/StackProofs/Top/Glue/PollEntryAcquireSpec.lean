import IpLayer.Top.Rfc.Acquire4
import StackProofs.Top.Glue.PollEntryIpState
import StackProofs.Top.Glue.PollHeadline
import LayerJoin.ChainIdle

/-! Typed IPv4 acquisition call wrapper and nested-chain history lift.

A native `set_acquiring4` command emits no upward IP answer, so it is
modeled as an outer scheduler-level control call (`IpAcquireCall`) on the
joined four-layer stack rather than through IP's two-event `Lawful.call`
interface. Across the nested layers, one acquisition call:
1. appends `[Whole.Ev.setAcquiring4 enabled]` to the IP RFC host log `g₂`
   with zero clock change and no `Whole.Up` / `Whole.Down` output;
2. appends `[Ev.above (.call (.acquiring enabled))]` to the IP call history
   `h₂` (under `ipControlReading`) and to the inner `Chain Link Ip` history;
3. leaves the unlessoned inner network history, Link `(g₁, h₁)`, TCP `(g₃, h₃)`,
   UDP `(g₄, h₄)`, merged transport history `H`, and outer chain history
   literally unchanged. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- Outer control command for native IPv4 address acquisition. -/
inductive IpAcquireCall where
  | setAcquiring4 (active : Bool)

/-- Effective IP acquisition mode for a link medium: enabled only on Ethernet,
always `false` on bare IP. -/
def acquiringEnabled (medium : fictionet_layer_link.Medium) (active : Bool) : Bool :=
  match medium with
  | .Ethernet => active
  | .Ip => false

/-- Extend a nested four-layer chain API with the outer IPv4 acquisition call,
updating only the inner upper (IP) component via `setAcquire`. -/
def chainAcquireApiOf
    {L₁ L₂ U Rq₁ Rq₂ Rq₃ N Q A : Type}
    (setAcquire : L₁ → L₂ → Bool → Result L₂)
    (api : Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N) Q A) :
    Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N)
      (Sum Q IpAcquireCall) (Sum A Unit) where
  admits state request := match request with
    | .inl q => api.admits state q
    | .inr (.setAcquiring4 _) => True
  call state now request := match request with
    | .inl q => do
      let (answer, next) ← api.call state now q
      ok (.inl answer, next)
    | .inr (.setAcquiring4 active) => do
      let ip' ← setAcquire state.lower.lower state.lower.upper active
      ok (.inr (), { state with lower := { state.lower with upper := ip' } })

theorem chainAcquireApiOf.call_setAcquiring4
    {L₁ L₂ U Rq₁ Rq₂ Rq₃ N Q A : Type}
    {setAcquire : L₁ → L₂ → Bool → Result L₂}
    {api : Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N) Q A}
    {state : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N}
    {ip' : L₂} {now : U64} {active : Bool}
    (write : setAcquire state.lower.lower state.lower.upper active = ok ip') :
    (chainAcquireApiOf setAcquire api).call state now (.inr (.setAcquiring4 active)) =
      ok (.inr (), { state with lower := { state.lower with upper := ip' } }) := by
  simp [chainAcquireApiOf, write]

section StackApi

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- Wrap any joined-stack API with the native IP `set_acquiring4` control call. -/
abbrev chainAcquireApi {Q A : Type} (api : Api Layers Q A) :
    Api Layers (Sum Q IpAcquireCall) (Sum A Unit) :=
  chainAcquireApiOf
    (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
      Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip (acquiringEnabled link.medium active))
    api

/-- Open poll API extended with the typed IPv4 acquisition control call. -/
abbrev openPollAcquireApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) :
    Api Layers
      (Sum (Sum (layer.Either TcpLayerTopJoin.TcpSettleCall UdpLayerTop.UdpPullCall)
        ChainScheduleCall) IpAcquireCall)
      (Sum (Sum (layer.Either TcpLayerTopJoin.TcpSettleAnswer UdpLayerTop.UdpPullAnswer)
        Bool) Unit) :=
  chainAcquireApi (openPollApi tcp udp deviceMtu)

/-- Host-only IP API over `IpControlCall`. Ordinary IP calls (`maxSizes`,
`pathTooBig`) execute with real `Whole.Up` answers; one-way acquisition
commands are excluded from the two-event `Lawful.call` interface. -/
def ipControlHostApi (R MB : Usize) :
    Api (StackDriven.IpState R MB) IpControlCall RfcFormIpReading.IpAnswer where
  admits state request := match request with
    | .host q => (IpLayerTop.ipTransportApi (StackEffect.Tx.ipMem R MB)).admits state q
    | .acquiring _ => False
  call state now request := match request with
    | .host q => (IpLayerTop.ipTransportApi (StackEffect.Tx.ipMem R MB)).call state now q
    | .acquiring _ => fail .assertionFailure

theorem chainAcquireApi.call_setAcquiring4
    {Q A : Type} {api : Api Layers Q A} {state : Layers}
    {ip' : StackDriven.IpState R MB} {now : U64} {active : Bool}
    (write : Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) state.lower.upper
      (acquiringEnabled state.lower.lower.medium active) = ok ip') :
    (chainAcquireApi api).call state now (.inr (.setAcquiring4 active)) =
      ok (.inr (), { state with lower := { state.lower with upper := ip' } }) :=
  chainAcquireApiOf.call_setAcquiring4 write

end StackApi

end StackGlue.Poll

namespace Machines.Calls

/-- Lift any joined-chain `Reach` trace into the acquisition-extended API. -/
theorem Reach.withAcquireCallsOf
    {L₁ L₂ U Bl Ab' Rq₁ Rq₂ Rq₃ Rd Rf Ur' Q A N K : Type}
    {setAcquire : L₁ → L₂ → Bool → Result L₂}
    {chain : layer.Takes (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N)
      Bl Ab' Rf Ur' Rq₃ Rd N K}
    {api : Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N) Q A}
    {backUp : Ur' → Ab' → Prop} {sized : Rq₃ → Nat → Prop}
    {initial final : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N}
    (run : Reach chain api backUp initial sized final) :
    Reach chain (StackGlue.Poll.chainAcquireApiOf setAcquire api) backUp initial sized final := by
  refine run.oneCall
    (P := Reach chain (StackGlue.Poll.chainAcquireApiOf setAcquire api) backUp initial sized)
    .start ?_
  intro before after tick kind reached step
  cases step with
  | arrive e neq => exact .arrive reached e neq
  | refused arrive backs refuse => exact .refused reached arrive backs refuse
  | release arrive release => exact .release reached arrive release
  | heldRefused arrive held backs refuse release =>
    exact .heldRefused reached arrive held backs refuse release
  | @call _ request answer admitted returned =>
    refine .call (now := tick) (q := .inl request) (x := .inl answer) reached admitted ?_
    simp [StackGlue.Poll.chainAcquireApiOf, returned]
  | pull e => exact .pull reached e
  | pulledRefused pull backs refuse => exact .pulledRefused reached pull backs refuse
  | want e => exact .want reached e
  | prepare e => exact .prepare reached e
  | emit prepare len emit => exact .emit reached prepare len emit
  | unsent prepare unsent => exact .unsent reached prepare unsent
  | deferred prepare defer => exact .deferred reached prepare defer
  | wrap header len sized wrap => exact .wrap reached header len sized wrap

/-- Lift any joined-stack `Reach` / `PollReach` trace into `chainAcquireApi`. -/
theorem Reach.withAcquireCalls
    {R MB : Usize} {TM UM B G C O U P Rows Addr Bl Ab' Rd Rf Ur' Q A K : Type}
    {chain : layer.Takes (StackGlue.Poll.Joined R MB TM UM B G C O U P Rows Addr)
      Bl Ab' Rf Ur' (layer.Either layer.NoUnit layer.NoUnit) Rd
      fictionet_interface_datagrams.SendRefusal K}
    {api : Api (StackGlue.Poll.Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {backUp : Ur' → Ab' → Prop}
    {sized : layer.Either layer.NoUnit layer.NoUnit → Nat → Prop}
    {initial final : StackGlue.Poll.Joined R MB TM UM B G C O U P Rows Addr}
    (run : Reach chain api backUp initial sized final) :
    Reach chain (StackGlue.Poll.chainAcquireApi api) backUp initial sized final :=
  run.withAcquireCallsOf

end Machines.Calls

namespace StackGlue.Poll

section AcquireReach

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- One `Ip.set_acquiring4` transition extends `PollReach` under `chainAcquireApi`. -/
theorem ip_set_acquiring4_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial current : Layers}
    {ip' : StackDriven.IpState R MB} {active : Bool}
    (prior : PollReach tcp udp (chainAcquireApi api) initial current)
    (write : Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) current.lower.upper
      (acquiringEnabled current.lower.lower.medium active) = ok ip') :
    PollReach tcp udp (chainAcquireApi api) initial
      { current with lower := { current.lower with upper := ip' } } := by
  refine Reach.call (now := 0#u64) (q := .inr (.setAcquiring4 active)) (x := .inr ())
    prior trivial ?_
  exact chainAcquireApi.call_setAcquiring4 write

end AcquireReach

/-! ## IP control relation and acquisition step -/

/-- A one-way acquisition transition on the IP layer: `setAcquire` always
succeeds on related IP states and appends one RFC event to `g₂` and one
control-call input event to `h₂` (with no upward answer). -/
def IpAcquireStep
    {L₁ L₂ E₂ Ab Ab' Rq₀ Ur₂ Rq Ur Q₂ A₂ N : Type}
    (setAcquire : L₁ → L₂ → Bool → Result L₂)
    (modeOf : L₁ → Bool → Bool)
    (evOf : Bool → E₂)
    (callOf : Bool → Q₂)
    (Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ Ur₂ Rq Ur Q₂ A₂ N) → Prop) : Prop :=
  ∀ (link : L₁) (ip : L₂) (g₂ : List E₂) (h₂ : List (Ev Ab Ab' Rq₀ Ur₂ Rq Ur Q₂ A₂ N))
    (active : Bool),
    Rel₂ ip g₂ h₂ →
    let enabled := modeOf link active
    ∃ ip', setAcquire link ip active = ok ip' ∧
      Rel₂ ip' (g₂ ++ [evOf enabled]) (h₂ ++ [.above (.call (callOf enabled))])

/-- Existential IP boundary relation matching `IpRelHosts` while allowing
one-way acquisition commands in `calls`. -/
def IpControlRel (R MB : Usize) (hosts : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) (ip : StackDriven.IpState R MB)
    (log : List Whole.Ev) (calls : List IpControlEv) : Prop :=
  ∃ c e6 q, GatewayOf c₀ c ∧ IpControlAt hosts c e4 e6 g4 g6 ct ip log calls q

theorem ipControlRel_of_hosts {R MB : Usize} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : StackDriven.IpState R MB}
    {log : List Whole.Ev} {original : List IpEv}
    (rel : IpRelHosts (StackEffect.Tx.ipMem R MB) hosts c₀ e4 g4 g6 ct ip log original)
    (off : ip.host.config.any_ip = false) :
    IpControlRel R MB hosts c₀ e4 g4 g6 ct ip log (original.map ipHostEvent) :=
  IpControlAt.of_hosts rel off

theorem ipControlRel_kept {R MB : Usize} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : StackDriven.IpState R MB}
    {log : List Whole.Ev} {calls : List IpControlEv}
    (rel : IpControlRel R MB hosts c₀ e4 g4 g6 ct ip log calls) :
    Kept (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading log calls := by
  obtain ⟨_, _, _, _, live⟩ := rel
  exact live.kept

/-- Real IP `Ip.set_acquiring4` satisfies `IpAcquireStep` on `IpControlRel`,
preserving clock, reassembly, constructor restriction, and `Kept`. -/
theorem ipControlRel_acquireStep (R MB : Usize) (hosts : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      Whole.Ev.setAcquiring4
      IpControlCall.acquiring
      (IpControlRel R MB hosts c₀ e4 g4 g6 ct) := by
  intro link ip log calls active rel
  dsimp only
  set enabled := acquiringEnabled link.medium active
  obtain ⟨c, e6, q, cfgRel, live⟩ := rel
  obtain ⟨ip', q', post⟩ :=
    set_acquiring4_spec (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q live.inv enabled
  have next : q' = { q with acquiring4 := enabled } := post.step
  have same : ip'.host.now = ip.host.now := by
    have h := post.set_eq
    unfold Ip.set_acquiring4 at h
    split at h <;> rw [← Library.ok_inj h]
  obtain ⟨runs, host⟩ := runs_snoc_nr live.runs live.host post.step (by simp [Whole.Ev.Reconfig]) (by simp [Whole.Ev.SetsHost])
    (owedAtomic_of_ok post.inv.owedOk)
  have kept : Kept (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading
      (log ++ [Whole.Ev.setAcquiring4 enabled]) (calls ++ [.above (.call (.acquiring enabled))]) := by
    refine ⟨⟨q', runs.runs⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, live.kept.below, tookBelow_append, List.nil_append]
      rfl
    · rw [List.flatMap_append, live.kept.above, tookAbove_append, List.nil_append]
      rfl
    · rw [ups_append]
      change List.Forall₂ _ (ups calls ++ [])
        ((log ++ [Whole.Ev.setAcquiring4 enabled]).flatMap (Whole.wholeAnyIds4 hosts ipChoices).up)
      rw [List.append_nil, List.flatMap_append]
      change List.Forall₂ _ _ ((Whole.wholeAnyIds4 hosts ipChoices).madeUp log ++ [])
      rw [List.append_nil]
      exact live.kept.up
    · rw [downs_append]
      change List.Forall₂ _ (downs calls ++ [])
        ((log ++ [Whole.Ev.setAcquiring4 enabled]).flatMap (Whole.wholeAnyIds4 hosts ipChoices).down)
      rw [List.append_nil, List.flatMap_append]
      change List.Forall₂ _ _ ((Whole.wholeAnyIds4 hosts ipChoices).madeDown log ++ [])
      rw [List.append_nil]
      exact live.kept.down
  refine ⟨ip', post.set_eq, c, e6, q', cfgRel, runs, host, post.inv, ?_, kept, ?_, ?_, live.anyIpOff⟩
  · rw [next]
    exact live.entries
  · rw [same, live.clock, IpLayerTop.latest_append, IpLayerTop.latest_singleton_none _ _ rfl,
      Nat.max_zero]
  · rw [next, same]
    exact live.aged

/-- Replay acquisition in the ordinary IP host relation used by the joined layers. -/
theorem ipRelHosts_acquireStep (R MB : Usize) (hosts : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      Whole.Ev.setAcquiring4 RfcFormIpReading.IpCall.acquiring
      (IpRelHosts (StackEffect.Tx.ipMem R MB) hosts c₀ e4 g4 g6 ct) :=
  fun link _ _ _ active live => ipRelHosts_set_acquiring4 live (acquiringEnabled link.medium active)

/-! ## Nested-chain history lift for one-way acquisition calls -/

section NestedHistory

variable {L₁ L₂ U Bl Ab Ab' Ab'' Rq₁ Rq₂ Rq₃ Rd Rf Ur₁ Ur₂ Ur₃ Q₁ A₁ Q₂ A₂ Q₃ A₃ N KL₁ KL₂ KNet KU KChain : Type}
  {lo : layer.Takes L₁ Bl Ab Rf Ur₁ Rq₁ Rd N KL₁}
  {up : layer.Takes L₂ Ab Ab' Ur₁ Ur₂ Rq₂ Rq₁ N KL₂}
  {netTakes : layer.Takes (layer.Chain L₁ L₂ Rq₂ Rq₁ N) Bl Ab' Rf Ur₂ Rq₂ Rd N KNet}
  {transTakes : layer.Takes U Ab' Ab'' Ur₂ Ur₃ Rq₃ Rq₂ N KU}
  {I₁ : L₁ → List (Ev Bl Ab Rq₁ Ur₁ Rd Rf Q₁ A₁ N) → Prop}
  {I₂ : L₂ → List (Ev Ab Ab' Rq₂ Ur₂ Rq₁ Ur₁ Q₂ A₂ N) → Prop}
  {upperInv : U → List (Ev Ab' Ab'' Rq₃ Ur₃ Rq₂ Ur₂ Q₃ A₃ N) → Prop}
  {ci : Q₂ → Bool} {ai : A₂ → Bool}

/-- Appending one control call to the upper layer of the inner chain
advances the inner chain history by the exact same event while leaving the
lower layer, `Linked`, and `KeepsDeferrals` untouched. -/
theorem chain_inner_acquire_step
    {net : layer.Chain L₁ L₂ Rq₂ Rq₁ N} {ip' : L₂} {q : Q₂}
    {H_inner : List (Ev Bl Ab' Rq₂ Ur₂ Rd Rf Q₂ A₂ N)}
    (inv : ChainInv lo up I₁ I₂ net H_inner)
    (hstep : ∀ h₂, I₂ net.upper h₂ → I₂ ip' (h₂ ++ [.above (.call q)])) :
    ChainInv lo up I₁ I₂ { net with upper := ip' } (H_inner ++ [.above (.call q)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ec, ed, eu, ea, el, kd⟩ := inv
  refine ⟨h₁, h₂ ++ [.above (.call q)], i₁, hstep h₂ i₂,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals simp [lk.up, lk.down, lk.failed, lk.waiting, eb, ec, ed, eu, ea, el,
    kd.lower, kd.upper, kd.resolving, kd.failed]

/-- When `ci` classifies the control call as a network-internal lesson event,
the unlessoned inner chain history does not change at all. -/
theorem unlessoned_acquire_step
    {net : layer.Chain L₁ L₂ Rq₂ Rq₁ N} {ip' : L₂} {q : Q₂}
    {H_u : List (Ev Bl Ab' Rq₂ Ur₂ Rd Rf Q₂ A₂ N)}
    (hci : ci q = true)
    (inv : Unlessoned ci ai (ChainInv lo up I₁ I₂) net H_u)
    (hstep : ∀ h₂, I₂ net.upper h₂ → I₂ ip' (h₂ ++ [.above (.call q)])) :
    Unlessoned ci ai (ChainInv lo up I₁ I₂) { net with upper := ip' } H_u := by
  obtain ⟨H_inner, inv_inner, heq⟩ := inv
  refine ⟨H_inner ++ [.above (.call q)], chain_inner_acquire_step inv_inner hstep, ?_⟩
  rw [unlesson_append, heq, unlesson_cons, lessonEv, hci]
  simp

/-- The outer chain invariant (joining the unlessoned inner network chain to
the upper transports) is preserved with unchanged outer history and unchanged
upper transport state/history. -/
theorem chain_outer_acquire_step
    {state : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N}
    {ip' : L₂} {q : Q₂} {H_outer : List (Ev Bl Ab'' Rq₃ Ur₃ Rd Rf Q₃ A₃ N)}
    (hci : ci q = true)
    (inv : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂))
      upperInv state H_outer)
    (hstep : ∀ h₂, I₂ state.lower.upper h₂ → I₂ ip' (h₂ ++ [.above (.call q)])) :
    ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv
      { state with lower := { state.lower with upper := ip' } } H_outer := by
  obtain ⟨hC, hU, iC, iU, frame⟩ := inv
  exact ⟨hC, hU, unlessoned_acquire_step hci iC hstep, iU, frame⟩

/-- Extend `chain_schedule_reach` to replay `chainAcquireApiOf` steps alongside
all ordinary chain operations and `chainScheduleApi` scheduler calls. -/
theorem chain_acquire_schedule_reach
    {chain : layer.Takes (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N)
      Bl Ab'' Rf Ur₃ Rq₃ Rd N KChain}
    {baseApi : Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N) Q₃ A₃}
    {lowerApi : Api (layer.Chain L₁ L₂ Rq₂ Rq₁ N) Q₂ A₂}
    {lowerBound chainBound : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur₂ → Ab' → Prop} {backUp : Ur₃ → Ab'' → Prop}
    {sizedMid : Rq₂ → Nat → Prop} {sizedUp : Rq₃ → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {lowerInside : layer.Chain L₁ L₂ Rq₂ Rq₁ N → U64 → Prop}
    {chainInside : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N → U64 → Prop}
    (lowerLaws : Lawful netTakes lowerApi lowerBound back backMid
      (Unlessoned ci ai (ChainInv lo up I₁ I₂)) sizedMid sizedDown (fun _ => True) lowerInside)
    {upperApi : Api U Q₃ A₃} {upperBound : Nat}
    {upperInside : U → U64 → Prop} {upperArrival : Ab' → Prop}
    (upperLaws : Lawful transTakes upperApi upperBound backMid backUp upperInv
      sizedUp sizedMid (fun _ => True) upperInside upperArrival)
    (res : JoinResolution netTakes transTakes
      (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv (fun _ => True))
    (chainLaws : Lawful chain baseApi chainBound back backUp
      (ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv)
      sizedUp sizedDown (fun _ => True) chainInside)
    (answers : Answers chain backUp
      (ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv))
    {setAcquire : L₁ → L₂ → Bool → Result L₂}
    {modeOf : L₁ → Bool → Bool} {callOf : Bool → Q₂}
    (hci : ∀ b, ci (callOf b) = true)
    (stepAcquire : ∀ link ip h₂ active, I₂ ip h₂ →
      ∃ ip', setAcquire link ip active = ok ip' ∧
        I₂ ip' (h₂ ++ [.above (.call (callOf (modeOf link active)))]))
    {initial final : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N}
    (run : Reach chain
      (chainAcquireApiOf setAcquire (chainScheduleApi netTakes transTakes.LayerInst baseApi))
      backUp initial sizedUp final)
    {history : List (Ev Bl Ab'' Rq₃ Ur₃ Rd Rf Q₃ A₃ N)}
    (start : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂))
      upperInv initial history) :
    ∃ nextHistory, ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂))
      upperInv final nextHistory := by
  let schedApi := chainScheduleApi netTakes transTakes.LayerInst baseApi
  refine run.oneCall
    (P := fun state => ∃ h,
      ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv state h)
    ⟨history, start⟩ ?_
  intro before after now kind witnessed step
  obtain ⟨h, inv⟩ := witnessed
  have replay (one : Reach chain schedApi backUp before sizedUp after) :
      ∃ h', ChainInv netTakes transTakes
        (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv after h' :=
    chain_schedule_reach lowerLaws upperLaws res chainLaws answers one inv
  cases step with
  | @call _ request answer admitted returned =>
    cases request with
    | inl q =>
      change schedApi.admits before q at admitted
      change (do
        let (value, state) ← schedApi.call before now q
        ok (Sum.inl value, state)) = ok (answer, after) at returned
      obtain ⟨⟨value, state⟩, called, hok⟩ := Library.bind_ok_inv returned
      have hstate : state = after := congrArg Prod.snd (Library.ok_inj hok)
      subst hstate
      exact replay (.call (now := now) (q := q) (x := value) .start admitted called)
    | inr acq =>
      cases acq with
      | setAcquiring4 active =>
        change (do
          let ip' ← setAcquire before.lower.lower before.lower.upper active
          ok (Sum.inr (), { before with lower := { before.lower with upper := ip' } })) =
            ok (answer, after) at returned
        obtain ⟨ip', hset, hok⟩ := Library.bind_ok_inv returned
        have hafter : { before with lower := { before.lower with upper := ip' } } = after :=
          congrArg Prod.snd (Library.ok_inj hok)
        subst hafter
        refine ⟨h, chain_outer_acquire_step (hci (modeOf before.lower.lower active)) inv ?_⟩
        intro h₂ hi₂
        obtain ⟨ip'', hset'', hi₂'⟩ := stepAcquire before.lower.lower before.lower.upper h₂ active hi₂
        cases Library.ok_inj (hset.symm.trans hset'')
        exact hi₂'
  | arrive e neq => exact replay (.arrive .start e neq)
  | refused arrive backs refuse => exact replay (.refused .start arrive backs refuse)
  | release arrive release => exact replay (.release .start arrive release)
  | heldRefused arrive held backs refuse release =>
    exact replay (.heldRefused .start arrive held backs refuse release)
  | pull e => exact replay (.pull .start e)
  | pulledRefused pull backs refuse => exact replay (.pulledRefused .start pull backs refuse)
  | want e => exact replay (.want .start e)
  | prepare e => exact replay (.prepare .start e)
  | emit prepare len emit => exact replay (.emit .start prepare len emit)
  | unsent prepare unsent => exact replay (.unsent .start prepare unsent)
  | deferred prepare defer => exact replay (.deferred .start prepare defer)
  | wrap header len sized wrap => exact replay (.wrap .start header len sized wrap)

end NestedHistory

/-! ## Four-layer stack refinement with acquisition calls -/

section FourLayer

variable {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rq Rq₀ Rq₁ Rq₂ Rd Rf Rf' Ur Ur₁ Ur₂ : Type}
  {Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ N KL KL₂ KA KB : Type}
  {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}

/-- Four-layer stack refinement matching `iface_reach_joined_recorded` while
admitting one-way outer acquisition calls on the IP layer. Every acquisition
call advances only `g₂` and `h₂`; Link, TCP, UDP, the unlessoned IP-to-transport
join, and the merged transport history `H` stay exact. -/
theorem iface_reach_joined_recorded_with_acquire
    {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
    {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N)
      (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂) (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₁ : Rq → Nat → Prop} {sz₀ : Rd → Nat → Prop}
    {al₁ al₂ al₃ al₄ : Bool}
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
    (joini : JoinLessons l₁ l₂ ti rix
      (fun s h => ∃ l, Rel₁ s l h)
      (fun s h => ∃ l, Rel₂ s l h)
      bk₁ (pairBack bk₂) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons (chainT l₂ l₁ ti rix) (pairT num u₂ u₁) t rx
      (Unlessoned ci ai (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      (fun _ => True))
    (res : JoinResolution (chainT l₂ l₁ ti rix) (pairT num u₂ u₁)
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    {setAcquire : L → L₂ → Bool → Result L₂}
    {modeOf : L → Bool → Bool} {evOf : Bool → E₂} {callOf : Bool → Q₂}
    (acquireStep : IpAcquireStep setAcquire modeOf evOf callOf Rel₂)
    (hAcquireLesson : ∀ b, ci (callOf b) = true)
    {s₀ s}
    (run : Reach (chainT (pairT num u₂ u₁) (chainT l₂ l₁ ti rix) t rx)
      (chainAcquireApiOf setAcquire
        (chainScheduleApi (chainT l₂ l₁ ti rix) (pairT num u₂ u₁).LayerInst
          (chainApi (pairApi a₃ a₄))))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower.lower [] []) (start₂ : Rel₂ s₀.lower.upper [] [])
    (start₃ : Rel₃ s₀.upper.first [] []) (start₄ : Rel₄ s₀.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower.lower g₁ h₁ ∧ Rel₂ s.lower.upper g₂ h₂ ∧ Rel₃ s.upper.first g₃ h₃ ∧
      Rel₄ s.upper.second g₄ h₄ ∧
      Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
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
  have stepAcquire : ∀ link ip h₂ active, (∃ l, Rel₂ ip l h₂) →
      ∃ ip', setAcquire link ip active = ok ip' ∧
        ∃ l', Rel₂ ip' l' (h₂ ++ [.above (.call (callOf (modeOf link active)))]) := by
    rintro link ip h₂ active ⟨g₂, rel₂⟩
    obtain ⟨ip', hset, rel₂'⟩ := acquireStep link ip g₂ h₂ active rel₂
    exact ⟨ip', hset, _, rel₂'⟩
  obtain ⟨_, -, H, ⟨hC', ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, lk₁, -, -, -, eu, ea, eh₁, -, -⟩, rfl⟩,
      ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk, -, -, -, -, -, -⟩ :=
    chain_acquire_schedule_reach hC.unlessoned hP (res.unlessoned ci ai) hc ha
      hAcquireLesson stepAcquire run (history := [])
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

#print axioms chainAcquireApiOf.call_setAcquiring4
#print axioms chainAcquireApi.call_setAcquiring4
#print axioms Reach.withAcquireCallsOf
#print axioms Reach.withAcquireCalls
#print axioms ip_set_acquiring4_reaches
#print axioms ipControlRel_of_hosts
#print axioms ipControlRel_kept
#print axioms ipControlRel_acquireStep
#print axioms ipRelHosts_acquireStep
#print axioms chain_inner_acquire_step
#print axioms unlessoned_acquire_step
#print axioms chain_outer_acquire_step
#print axioms chain_acquire_schedule_reach
#print axioms iface_reach_joined_recorded_with_acquire

end StackGlue.Poll
