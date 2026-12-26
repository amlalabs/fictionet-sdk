import StackProofs.Top.Glue.PollEntryAdmittedClockBundle
import StackProofs.Top.Glue.PollEntryAdmittedClockReach
import StackProofs.Top.Glue.PollEntryAddressedConfig
import StackProofs.Top.Glue.PollClosingSweep

/-! # Admitted-clock four-layer `PollReachAt` transfers and closing-sweep preservation

Instantiates `ReachAt` on the native four-layer `AdmittedClockJoinedBundle` at
`okT := fun now => now = T` (`T.val < U64.max`), providing:
1. `PollReachAt`, `poll_transport_choice_reachAt_invariant`,
   `ip_set_acquiring4_keeps_now`, `OuterChainInvAtIpCeiling.chooseTransport`.
2. `outerChainInvAtIpCeiling_of_schedule_reachAt` and
   `outerChainInvAtIpCeiling_of_configured_reachAt`.
3. Unconditional upper-transport call preservation
   (`chain_upper_call_keeps_outerChainInvAtIpCeiling`), finite TCP pull/settle
   preservation, and full closing-sweep preservation
   (`finish_egress_poll_preserves_outerChainInvAtIpCeiling`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (linkTakes ipTakes ipLayer networkTakes networkTold transportsTakes transportsLearns)
open StackEffect.Tx (ipMem)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted ipUpRouted_total tcpTakes udpTakes)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section AdmittedReachAndClosing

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
variable {sz₂ : IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Bundle" =>
  AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial

/-- `ReachAt` specialized to the native four-layer poll machine. -/
abbrev PollReachAt (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (okT : U64 → Prop) (s₀ s : Layers) : Prop :=
  ReachAt (pollTakes tcp udp R MB) api
    (pairBackUp (fun _ _ => True) (fun _ _ => True)) okT s₀ (fun _ _ => True) s

/-- Arbitrary-`okT` counterpart of `poll_transport_choice_invariant`. -/
theorem poll_transport_choice_reachAt_invariant {Q A : Type} {api : Api Layers Q A}
    {okT : U64 → Prop} {s₀ s : Layers} {Invariant : Layers → Prop}
    (run : PollReachAt tcp udp (pollTransportChoiceApi api) okT s₀ s)
    (start : Invariant s₀)
    (keeps : ∀ {pre post}, PollReachAt tcp udp api okT pre post → Invariant pre → Invariant post)
    (choose : ∀ pre turn, Invariant pre → Invariant (chooseTransport pre turn))
    (expire : ∀ {pre ip tick}, okT tick → pre.lower.upper.host.now.val ≤ callTime tick →
      fictionet_layer_ip.Ip.expire (ipMem R MB) pre.lower.upper tick = ok ip →
      Invariant pre → Invariant (joinedWithIp pre ip)) :
    Invariant s := by
  induction run with
  | start => exact start
  | @step pre post tick _ _ htick step ih =>
    refine dispatchOneCall htick step ?_ (fun sub => keeps sub ih)
    intro request answer admitted called
    cases request with
    | inl q =>
      obtain ⟨⟨_, post'⟩, replayed, returned⟩ := Library.bind_ok_inv called
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj returned
      exact keeps (.step .start htick (.call admitted replayed)) ih
    | inr request =>
      cases request with
      | turn turn =>
        simp [pollTransportChoiceApi] at called
        obtain ⟨_, rfl⟩ := called
        exact choose pre turn ih
      | expire tick' =>
        simp only [pollTransportChoiceApi] at called
        split at called
        · next same =>
          obtain ⟨ip, ended, returned⟩ := Library.bind_ok_inv called
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj returned
          exact expire (same ▸ htick) admitted ended ih
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj called
          exact ih

/-- `Ip.set_acquiring4` never alters `ip.host.now`. -/
theorem ip_set_acquiring4_keeps_now {ip ip' : StackDriven.IpState R MB} {active : Bool}
    (h : fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip active = ok ip') :
    ip'.host.now = ip.host.now := by
  unfold fictionet_layer_ip.Ip.set_acquiring4 at h
  split at h <;> (cases Library.ok_inj h; rfl)

/-- Transport turn selection preserves `OuterChainInvAtIpCeiling bundle T`. -/
theorem OuterChainInvAtIpCeiling.chooseTransport {bundle : Bundle} {T : U64} {s : Layers}
    (inv : OuterChainInvAtIpCeiling bundle T s) (turn : layer.Turn) :
    OuterChainInvAtIpCeiling bundle T (StackGlue.Poll.chooseTransport s turn) := by
  obtain ⟨H, h₁, h₂, lower, upper, frame⟩ := inv
  exact ⟨H, h₁, h₂, lower, upper, frame⟩

theorem reachAt_weaken_sized {S Bl Ab Rf Ur Rq Rd N K Q A : Type}
    {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
    {backUp : Ur → Ab → Prop} {okT : U64 → Prop} {s₀ s : S} {sz₁ sz₂ : Rq → Nat → Prop}
    (imp : ∀ rq n, sz₁ rq n → sz₂ rq n) (run : ReachAt m api backUp okT s₀ sz₁ s) :
    ReachAt m api backUp okT s₀ sz₂ s := by
  induction run with
  | start => exact .start
  | @step _ _ _ k _ hnow c ih =>
    refine .step (k := k) ih hnow ?_
    cases c with
    | arrive h neq => exact .arrive h neq
    | refused h bk hr => exact .refused h bk hr
    | release h hr => exact .release h hr
    | heldRefused h hh bk hr hrel => exact .heldRefused h hh bk hr hrel
    | call hadm hcall => exact .call hadm hcall
    | pull h => exact .pull h
    | pulledRefused h bk hr => exact .pulledRefused h bk hr
    | want h => exact .want h
    | prepare h => exact .prepare h
    | emit hp hl he => exact .emit hp hl he
    | unsent hp hu => exact .unsent hp hu
    | deferred hp hd => exact .deferred hp hd
    | wrap hh hl hsz hw => exact .wrap hh hl (imp _ _ hsz) hw

/-- Transfer `OuterChainInvAtIpCeiling bundle T` across any fixed-tick
`chainScheduleApi` `PollReachAt` segment at `okT := fun now => now = T`. -/
theorem AdmittedClockJoinedBundle.outerChainInvAtIpCeiling_of_schedule_reachAt
    {bundle : Bundle} {T : U64} (hCap : T.val < U64.max) {pre s : Layers}
    (before : OuterChainInvAtIpCeiling bundle T pre)
    (run : PollReachAt tcp udp
      (chainScheduleApi (networkTakes R MB) (transportsTakes Tcp Udp).LayerInst
        (chainApi (pairApi a₃ a₄))) (fun now => now = T) pre s) :
    OuterChainInvAtIpCeiling bundle T s := by
  obtain ⟨H, hStart⟩ := before
  have hC := bundle.networkLawfulAt T hCap
  have hP := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  exact chain_schedule_reachAt hC.unlessoned hP
    ((bundle.outerResAt T).unlessoned ipLessonCall ipLessonAnswer)
    (bundle.outerLawfulAt T hCap) (bundle.outerAnswersAt T hCap)
    (reachAt_weaken_sized (fun rq _ _ => by cases rq <;> trivial) run)
    hStart

/-- Transfer `OuterChainInvAtIpCeiling bundle T` across a fixed-tick
`openPollAddressedConfigApi` `PollReachAt` segment at `okT := fun now => now = T`. -/
theorem AdmittedClockJoinedBundle.outerChainInvAtIpCeiling_of_configured_reachAt
    {deviceMtu : U32} {allowTcp : Bool}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {T : U64} (hCap : T.val < U64.max) {pre s : Layers}
    {event : Bool → E₂}
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (tcpSync : allowTcp = true → TcpSyncStep Tcp (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : UdpSyncStep Udp (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (ipStepClock : ∀ (ip ip' : StackDriven.IpState R MB) ic, applyIpRoutesCall ip ic = ok ip' →
      ip.host.now.val ≤ callTime T → ip'.host.now.val ≤ callTime T)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (before : OuterChainInvAtIpCeiling bundle T pre)
    (run : PollReachAt tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (fun now => now = T) pre s) :
    OuterChainInvAtIpCeiling bundle T s := by
  have hC := bundle.networkLawfulAt T hCap
  have hP := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  have hAcq : ∀ {a b},
      PollReachAt tcp udp (openPollAcquireApi tcp udp deviceMtu) (fun now => now = T) a b →
      OuterChainInvAtIpCeiling bundle T a → OuterChainInvAtIpCeiling bundle T b := by
    intro a b r ⟨H, inv⟩
    refine chain_acquire_schedule_reachAt hC.unlessoned hP
      ((bundle.outerResAt T).unlessoned ipLessonCall ipLessonAnswer)
      (bundle.outerLawfulAt T hCap) (bundle.outerAnswersAt T hCap)
      (fun _ => rfl)
      (fun link ip h₂ active ⟨⟨l, rel⟩, hclk⟩ => by
        obtain ⟨ip', hrun, hrel'⟩ := acquire link ip l h₂ active rel
        exact ⟨ip', hrun, ⟨_, hrel'⟩, by rw [ip_set_acquiring4_keeps_now hrun]; exact hclk⟩)
      (reachAt_weaken_sized (fun rq _ _ => by cases rq <;> trivial) r)
      inv
  have hSync : ∀ {a b},
      PollReachAt tcp udp
        (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu) allowTcp)
        (fun now => now = T) a b →
      OuterChainInvAtIpCeiling bundle T a → OuterChainInvAtIpCeiling bundle T b := by
    intro a b r h0
    induction r with
    | start => exact h0
    | @step x y now _ _ hnow step ih =>
      obtain ⟨H, inv⟩ := ih
      refine dispatchOneCall (okT := fun t => t = T) hnow step ?_ (fun sub => hAcq sub ⟨H, inv⟩)
      intro request answer admitted returned
      cases request with
      | inl q =>
        obtain ⟨⟨_, state⟩, hsched, hok⟩ := Library.bind_ok_inv returned
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
        exact hAcq (.step .start hnow (.call admitted hsched)) ⟨H, inv⟩
      | inr syncReq =>
        cases syncReq with
        | udp q =>
          obtain ⟨u', hu', hok⟩ := Library.bind_ok_inv returned
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
          exact ⟨H, chain_outer_socket_sync_step (runFirst := fun t (_ : Empty) => ok t)
            (runSecond := runUdpSyncCall Udp) inv (fun {_ _ _ q} _ _ => nomatch q) udpSync
            (.inr q : Sum Empty (UdpSyncCall Addr)) ⟨u', hu', rfl⟩⟩
        | tcp q =>
          cases hallow : allowTcp with
          | false => simp [chainSocketSyncApi, hallow] at admitted
          | true =>
            obtain ⟨t', ht', hok⟩ := Library.bind_ok_inv returned
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
            exact ⟨H, chain_outer_socket_sync_step (runFirst := runTcpSyncCall Tcp)
              (runSecond := runUdpSyncCall Udp) inv (tcpSync hallow) udpSync
              (.inl q : Sum TcpSyncCall (UdpSyncCall Addr)) ⟨t', ht', rfl⟩⟩
  have hRoutes : ∀ {a b},
      PollReachAt tcp udp
        (chainRoutesApi (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu) allowTcp))
        (fun now => now = T) a b →
      OuterChainInvAtIpCeiling bundle T a → OuterChainInvAtIpCeiling bundle T b := by
    intro a b r ⟨H, inv⟩
    exact chain_routes_reachAt_of (fun {_ _} sub {_} h0 => hSync sub ⟨_, h0⟩) internalCall
      (fun link h₁ lc ⟨l, rel⟩ =>
        let ⟨link', _, hrun, hrel'⟩ := linkStep link l h₁ lc rel
        ⟨link', hrun, _, hrel'⟩)
      (fun ip h₂ ic ⟨⟨l, rel⟩, hclk⟩ =>
        let ⟨ip', _, hrun, hrel'⟩ := ipStep ip l h₂ ic rel
        ⟨ip', hrun, ⟨_, hrel'⟩, ipStepClock ip ip' ic hrun hclk⟩)
      r inv
  have hChoice : ∀ {a b},
      PollReachAt tcp udp
        (pollTransportChoiceApi (chainRoutesApi
          (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu) allowTcp)))
        (fun now => now = T) a b →
      OuterChainInvAtIpCeiling bundle T a → OuterChainInvAtIpCeiling bundle T b := by
    intro a b r h0
    exact poll_transport_choice_reachAt_invariant r h0
      (fun {_ _} sub cur => hRoutes sub cur) (fun _ turn cur => cur.chooseTransport turn)
      (fun same clock ended cur => cur.expire (le_of_eq (congrArg callTime same)) clock ended)
  obtain ⟨H, hStart⟩ := before
  exact chain_transport_idle_reachAt_of
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₄.lawful) bundle.textWaits
    bundle.runTimers
    (fun {_ _ _} sub inv => hChoice sub ⟨_, inv⟩) run hStart

/-- Any upper-transport API call (`chainApi (pairApi a₃ a₄)`) at ANY `now : U64`
preserves `OuterChainInvAtIpCeiling bundle T` without touching `s.lower` or
`ip.host.now`. -/
theorem AdmittedClockJoinedBundle.chain_upper_call_keeps_outerChainInvAtIpCeiling
    {bundle : Bundle} {T now : U64} {s s' : Layers}
    {q : layer.Either Q₃ Q₄} {x : layer.Either A₃ A₄}
    (admitted : (chainApi (pairApi a₃ a₄)).admits s q)
    (called : (chainApi (pairApi a₃ a₄)).call s now q = ok (x, s'))
    (inv : OuterChainInvAtIpCeiling bundle T s) :
    OuterChainInvAtIpCeiling bundle T s' := by
  obtain ⟨H, hInv⟩ := inv
  have hP := pair_lawful (num := ipUpRouted) bundle.m₃.lawful bundle.m₄.lawful
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  obtain ⟨_, s'', hcall', hInv'⟩ := chain_call hP now trivial q admitted hInv
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (called.symm.trans hcall')
  exact ⟨_, hInv'⟩

/-- Every finite TCP closing-report drain (`TcpPullSteps`) at any `now : U64`
preserves `OuterChainInvAtIpCeiling bundle T` via TCP's unconditional `m₃.lawful.call`. -/
theorem AdmittedClockJoinedBundle.tcp_pull_steps_keep_outerChainInvAtIpCeiling
    {deviceMtu : U32}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu) a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {T now : U64} {joined : Layers} {nextTcp : fictionet_layer_tcp.Tcp TM B G C O} {reports : List _}
    (steps : TcpPullSteps Tcp now joined.upper.first reports nextTcp)
    (inv : OuterChainInvAtIpCeiling bundle T joined) :
    OuterChainInvAtIpCeiling bundle T { joined with upper := { joined.upper with first := nextTcp } } := by
  generalize hsrc : joined.upper.first = src at steps
  induction steps generalizing joined with
  | nil _ =>
    cases hsrc
    exact inv
  | @cons _ mid _ report _ read _ ih =>
    cases hsrc
    let middle : Layers := { joined with upper := { joined.upper with first := mid } }
    have hCall : (chainApi (pairApi (tcpHostApiWithSettleOn Tcp deviceMtu) a₄)).call
        joined now (.First (.inr (.inr ()))) = ok (.First (.inr (.inr report)), middle) := by
      dsimp only [tcpTakesOf] at read
      simp [chainApi, pairApi, middle, read]
    exact ih (joined := middle)
      (bundle.chain_upper_call_keeps_outerChainInvAtIpCeiling (q := .First (.inr (.inr ()))) trivial hCall inv) rfl

/-- Every finite TCP slot settlement (`TcpSettleSteps`) preserves
`OuterChainInvAtIpCeiling bundle T` via TCP's unconditional `m₃.lawful.call`. -/
theorem AdmittedClockJoinedBundle.tcp_settle_steps_keep_outerChainInvAtIpCeiling
    {deviceMtu : U32}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu) a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {T : U64} {joined : Layers} {nextTcp : fictionet_layer_tcp.Tcp TM B G C O} {settled : List Usize}
    (steps : TcpSettleSteps Tcp joined.upper.first settled nextTcp)
    (inv : OuterChainInvAtIpCeiling bundle T joined) :
    OuterChainInvAtIpCeiling bundle T { joined with upper := { joined.upper with first := nextTcp } } := by
  generalize hsrc : joined.upper.first = src at steps
  induction steps generalizing joined with
  | nil _ =>
    cases hsrc
    exact inv
  | @cons _ mid _ at_ _ hsettle _ ih =>
    cases hsrc
    let middle : Layers := { joined with upper := { joined.upper with first := mid } }
    have hCall : (chainApi (pairApi (tcpHostApiWithSettleOn Tcp deviceMtu) a₄)).call
        joined 0#u64 (.First (.inr (.inl at_))) = ok (.First (.inr (.inl true)), middle) := by
      simp [chainApi, pairApi, middle, hsettle]
    exact ih (joined := middle)
      (bundle.chain_upper_call_keeps_outerChainInvAtIpCeiling (q := .First (.inr (.inl at_))) trivial hCall inv) rfl

/-- Full native closing-sweep (`finish_egress_poll`) transfer for
`AdmittedClockJoinedBundle`: extends native `PollReach`, preserves
`RelatedByRows`, yields `ClosingSweepBookkeeping`, and preserves
`OuterChainInvAtIpCeiling bundle T` (and `AdmittedLayerStatesLive bundle`)
without touching Link/IP or requiring any clock guard on closing TCP calls. -/
theorem AdmittedClockJoinedBundle.finish_egress_poll_preserves_outerChainInvAtIpCeiling
    {Q A : Type} {api : Api Layers Q A} {deviceMtu : U32}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu) a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {T : U64} {startJoined joined : Layers} {mid out : State} {control : Control} {swept : Bool}
    (rowsLaw : RowsLawful rowOps)
    (embed : ∀ {before after}, PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu a₄)
      before after → PollReach tcp udp api before after)
    (prior : PollReach tcp udp api startJoined joined)
    (related : RelatedByRows rowOps mid.ifaceState mid.sockets control joined)
    (inv : OuterChainInvAtIpCeiling bundle T joined)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets))
    (ifaceEq : mid.ifaceState = out.ifaceState) :
    ∃ final,
      PollReach tcp udp api startJoined final ∧
      RelatedByRows rowOps out.ifaceState out.sockets control final ∧
      ClosingSweepBookkeeping tcp mid.sockets swept out.sockets ∧
      OuterChainInvAtIpCeiling bundle T final ∧
      AdmittedLayerStatesLive bundle final := by
  have hbook := finish_egress_poll_bookkeeping (tcp := tcp) (udp := udp) rowsLaw sweep
  unfold sockets.upper.SocketSet.finish_egress_poll at sweep
  cases ht : mid.sockets.tcp.touched with
  | false =>
    rw [ht, ite_eq_right Bool.false_ne_true] at sweep
    obtain ⟨_, hout⟩ := Prod.mk.inj (Library.ok_inj sweep)
    refine ⟨joined, prior, ?_, hbook, inv, inv.to_layerStatesLive⟩
    rw [← ifaceEq, ← hout]; exact related
  | true =>
    rw [ht, ite_eq_left rfl] at sweep
    obtain ⟨⟨entries, ep, rg⟩, _, sweep⟩ := Library.bind_ok_inv sweep
    simp only [Std.uncurry_apply_pair] at sweep
    cases hp : mid.sockets.tcp.pending with
    | false =>
      rw [hp, ite_eq_right Bool.false_ne_true] at sweep
      obtain ⟨_, hout⟩ := Prod.mk.inj (Library.ok_inj sweep)
      refine ⟨joined, prior, ?_, hbook, inv, inv.to_layerStatesLive⟩
      rw [← ifaceEq, ← hout]; exact related
    | true =>
      rw [hp, ite_eq_left rfl] at sweep
      obtain ⟨⟨_, ts⟩, hsettle, sweep⟩ := Library.bind_ok_inv sweep
      obtain ⟨_, hout⟩ := Prod.mk.inj (Library.ok_inj sweep)
      have hfirst : joined.upper.first = { mid.sockets.tcp.host with rows := joined.upper.first.rows } := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.first) related.2
      have hsame0 : RowsAgree rowOps
          ({ mid.sockets.tcp with
              touched := false, called := false, reported := false,
              pending := true, entries, epoch := ep, room_given := rg }).host.rows
          joined.upper.first.rows := related.1
      obtain ⟨midHost, midRows, outRows, reports, settled, hpull, hsettleSteps, hagree, _⟩ :=
        tcp_settle_pending_rows rowsLaw hsame0 hsettle
      rw [← hfirst] at hpull
      let jMid : Layers :=
        { joined with upper := { joined.upper with first := { midHost with rows := midRows } } }
      let final : Layers :=
        { jMid with upper := { jMid.upper with first := { ts.host with rows := outRows } } }
      have hpullReach : PollReach tcp udp (pollTcpCallsApi tcp deviceMtu a₄) joined jMid :=
        tcp_report_pulls_reach_joined hpull
      have hsettleReach : PollReach tcp udp (pollTcpCallsApi tcp deviceMtu a₄) jMid final :=
        tcp_settle_steps_reaches (initial := joined) hpullReach hsettleSteps tcp_settle_reaches_joined
      have hFinalReach : PollReach tcp udp api startJoined final :=
        prior.append (embed (hpullReach.append hsettleReach).withScheduleCalls)
      have hInvMid : OuterChainInvAtIpCeiling bundle T jMid :=
        bundle.tcp_pull_steps_keep_outerChainInvAtIpCeiling hpull inv
      have hInvFinal : OuterChainInvAtIpCeiling bundle T final :=
        bundle.tcp_settle_steps_keep_outerChainInvAtIpCeiling hsettleSteps hInvMid
      have hFinalRel : RelatedByRows rowOps out.ifaceState out.sockets control final := by
        rw [← ifaceEq, ← hout]
        refine ⟨hagree, ?_⟩
        have hbase := related.2
        change final = withTcpRows (joinedView mid.ifaceState { mid.sockets with tcp := ts } control) outRows
        simp only [final, jMid, withTcpRows, joinedView]
        have hlow : joined.lower = ⟨mid.ifaceState.stack.link, mid.ifaceState.stack.ip, control.networkPending⟩ := by
          simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.lower) hbase
        have hsec : joined.upper.second = mid.sockets.udp.udp := by
          simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.second) hbase
        have hpf : joined.upper.first_number = fictionet_layer_tcp.PROTOCOL := by
          simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.first_number) hbase
        have hps : joined.upper.second_number = fictionet_layer_udp.PROTOCOL := by
          simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.second_number) hbase
        have hturn : joined.upper.turn = mid.ifaceState.stack.turn := by
          simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.turn) hbase
        have hhold : joined.upper.holder = control.holder := by
          simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.holder) hbase
        have hpend : joined.pending = control.transportPending := by
          simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.pending) hbase
        cases joined with
        | mk lo up pe =>
          cases up with
          | mk f fp s sp tu ho =>
            simp only at hlow hsec hpf hps hturn hhold hpend
            subst hlow hsec hpf hps hturn hhold hpend
            rfl
      exact ⟨final, hFinalReach, hFinalRel, hbook, hInvFinal, hInvFinal.to_layerStatesLive⟩

end AdmittedReachAndClosing

#print axioms poll_transport_choice_reachAt_invariant
#print axioms ip_set_acquiring4_keeps_now
#print axioms OuterChainInvAtIpCeiling.chooseTransport
#print axioms AdmittedClockJoinedBundle.outerChainInvAtIpCeiling_of_schedule_reachAt
#print axioms AdmittedClockJoinedBundle.outerChainInvAtIpCeiling_of_configured_reachAt
#print axioms AdmittedClockJoinedBundle.chain_upper_call_keeps_outerChainInvAtIpCeiling
#print axioms AdmittedClockJoinedBundle.tcp_pull_steps_keep_outerChainInvAtIpCeiling
#print axioms AdmittedClockJoinedBundle.tcp_settle_steps_keep_outerChainInvAtIpCeiling
#print axioms AdmittedClockJoinedBundle.finish_egress_poll_preserves_outerChainInvAtIpCeiling

end StackGlue.Poll
