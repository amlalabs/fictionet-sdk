import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollPublicSlowSyncLogged
import StackProofs.Top.Glue.PollSegmentsPlacedStep

/-! # A poll step in which one transport talks to its sockets alone

Nothing crosses the transport's lower side in such a step: every new boundary item is
a report, an answer or a call from above. The other layers stay, and the run of
crossings goes on by those items. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle)

set_option autoImplicit false

namespace StackGlue.Poll

section Side

variable {Bl Ab Rq Ur Rd Rf Q A N : Type}

/-- The item passed between a layer and the layer or the sockets above it, or tells the layer that its output waits. -/
def EvAboveOnly : Ev Bl Ab Rq Ur Rd Rf Q A N → Prop
  | .above (.call _) | .up (.record _) | .up (.answer _) | .deferred _ => True
  | _ => False

theorem above_only_lifted {items : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (above : ∀ e ∈ items, EvAboveOnly e)
    {Ab' Rq' Ur' Rf' Q' A' : Type} (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (ff : Rf → Rf') (fq : Q → Q')
    (fx : A → A') :
    came (items.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) = [] ∧
      downs (items.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) = [] := by
  induction items with
  | nil => exact ⟨rfl, rfl⟩
  | cons head rest ih =>
    have tail := ih fun e here => above e (.tail _ here)
    have first := above head (.head _)
    cases head with
    | above a => cases a with | call => exact tail | _ => cases first
    | up u => cases u with | record => exact tail | answer => exact tail | _ => cases first
    | deferred => exact tail
    | _ => cases first

theorem above_only_below {items : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (above : ∀ e ∈ items, EvAboveOnly e) :
    arrivals items = [] ∧ faileds items = [] := by
  induction items with
  | nil => exact ⟨rfl, rfl⟩
  | cons head rest ih =>
    have tail := ih fun e here => above e (.tail _ here)
    have first := above head (.head _)
    cases head with
    | above a => cases a with | call => exact tail | _ => cases first
    | up u => cases u with | record => exact tail | answer => exact tail | _ => cases first
    | deferred => exact tail
    | _ => cases first

end Side

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- What a step of TCP alone shows of TCP. -/
private theorem tcps_shown (steps : List TcpLayerTopJoin.TcpSettleEv) (items : List LayerEvSettle) :
    PublicObservation.tcps (p := p) (steps.map .tcpStep ++ items.map .tcp) = items := by
  simp [PublicObservation.tcps, List.filterMap_map]

/-- Items that stay above TCP and hold no report are nothing heard. -/
private theorem unheard_above (steps : List TcpLayerTopJoin.TcpSettleEv) {items : List LayerEvSettle}
    (above : ∀ e ∈ items, EvAboveOnly e) (none_ : ∀ e ∈ items, ¬ TellsReport e) :
    PublicUnheard (p := p) (steps.map .tcpStep ++ items.map .tcp) := by
  refine ⟨?_, by rwa [tcps_shown], by simp [PublicObservation.udps, List.filterMap_map]⟩
  rw [tcps_shown]
  refine List.filterMap_eq_nil_iff.mpr fun e here => ?_
  cases e with
  | below _ => cases above _ here
  | _ => rfl

/-- No segment crossed in a step of items that stay above TCP. -/
private theorem PublicPollAt.tcp_placed (at_ : PublicPollAt p before model) {host}
    {steps : List TcpLayerTopJoin.TcpSettleEv} {items : List LayerEvSettle} (above : ∀ e ∈ items, EvAboveOnly e)
    (live : TcpLeftRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer model.base.tcpCfg model.base.tcpKey
      model.base.cookieKey model.base.mtu host (model.tcpLog ++ steps) (model.tcpEvents ++ items)) :
    SegmentsPlaced model.base.ipCfg model.base.linkCfg steps items [] [] := by
  have quiet := above_only_below above
  refine at_.crossed.segments_placed (Q := Unit) (A := Unit) (link := []) (ip := []) (udp := [])
    (by simpa using at_.crossed.lower.lower)
    (by simpa using at_.crossed.ip) live.1.1 ⟨rfl, rfl⟩ ?_
    (.first items .nil (fun b here => by rw [quiet.1] at here; cases here) quiet.2)
    (fun _ here => (above _ here).elim) (.inl ⟨nofun, nofun⟩)
  constructor
  · rw [List.nil_append, (above_only_lifted above _ _ _ _ _ _).1]; rfl
  · rw [List.nil_append, (above_only_lifted above _ _ _ _ _ _).2]; rfl

/-- The state after TCP went on by items that stay above it is reached at the model with them. -/
theorem PublicPollAt.tcpStepped {next : p.TcpTable} (at_ : PublicPollAt p before model)
    (mtu : next.host.device_mtu = model.base.mtu) {steps : List TcpLayerTopJoin.TcpSettleEv}
    {items : List LayerEvSettle} (above : ∀ e ∈ items, EvAboveOnly e)
    (live : TcpLeftRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer
      model.base.tcpCfg model.base.tcpKey model.base.cookieKey model.base.mtu next.host (model.tcpLog ++ steps)
      (model.tcpEvents ++ items)) :
    PublicPollAt p (before.withTcp next)
      { model with tcpLog := model.tcpLog ++ steps, tcpEvents := model.tcpEvents ++ items } := by
  refine at_.of_same_link rfl rfl rfl { at_.lower with } ?_ ?_ ?_ (.inl mtu)
  · change TcpLeftRel _ _ _ _ _ _ (tcpAtMtu next.host model.base.mtu) _ _
    rw [tcpAtMtu_self mtu]; exact live
  · have udp := at_.udp.withTcp next
    exact { udp with }
  · obtain ⟨lower, ip, _, udp, stays, crossed, H, log, written, linked, merge, answered⟩ := at_.crossed
    refine ⟨lower, ip, live.1.1, udp, stays, crossed, _, log, written, ?_, .first items merge ?_ ?_,
      answered.on_first (above_only_lifted above _ _ _ _ _ _)⟩
    · constructor
      · rw [linked.1, came_append, (above_only_lifted above _ _ _ _ _ _).1, List.append_nil]
      · rw [linked.2, downs_append, (above_only_lifted above _ _ _ _ _ _).2, List.append_nil]
    · intro b here; rw [(above_only_below above).1] at here; cases here
    · exact (above_only_below above).2

/-- The sockets' side of the state changed and no layer did. IP is not called. `heard` says what tells of
a report among the items, and `reports` that the entries hold them. -/
theorem PublicPollAt.tcpStep {next : p.TcpTable} (at_ : PublicPollAt p before model)
    (mtu : next.host.device_mtu = model.base.mtu) {steps : List TcpLayerTopJoin.TcpSettleEv}
    {items : List LayerEvSettle} (above : ∀ e ∈ items, EvAboveOnly e)
    (quiet : ∀ e ∈ items, ¬ TcpUserEvent e)
    (live : TcpLeftRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer
      model.base.tcpCfg model.base.tcpKey model.base.cookieKey model.base.mtu next.host (model.tcpLog ++ steps)
      (model.tcpEvents ++ items))
    (stamped : Stamped model.tcpRules model.tcpLog before.ifaceState.stack.last_now (model.tcpLog ++ steps))
    {told : Prop} (heard : SocketsMarked before.sockets ∨ (∃ e ∈ items, TellsReport e) → told)
    (reports : TcpReportsKept before.sockets.tcp next items)
    (stood : PublicTcpStood model before.sockets.tcp.host next.host steps)
    (micros : next.host.micros = before.sockets.tcp.host.micros) :
    PublicPollRan (told := told) p before (before.withTcp next) model (PublicNoDevice before (before.withTcp next))
      (fun last => last.base = model.base ∧ PublicBelowStill model last ∧
        PublicTransportsLogged model last steps items [] []) := by
  refine ⟨{ model with tcpLog := model.tcpLog ++ steps, tcpEvents := model.tcpEvents ++ items },
    steps.map .tcpStep ++ items.map .tcp, ?_, ⟨?_, rfl⟩, ?_, ?_, ?_, ?_, rfl,
    ⟨.of_empty rfl rfl (by simp [PublicObservation.ipSteps, List.filterMap_map])
      (by simp [PublicObservation.linkSteps, List.filterMap_map])
      (fun h => heard (h.imp_right fun loud => by_contra fun silent =>
        loud (unheard_above steps above fun e here report => silent ⟨e, here, report⟩)))
      (by simp [PublicObservation.udps, List.filterMap_map])
      (by rwa [tcps_shown]), by rw [tcps_shown]; exact reports,
      ⟨[], by simpa [PublicObservation.udps, List.filterMap_map] using PublicUdpCrossing.nil,
        .of_entries rfl fun _ => rfl⟩,
      by simpa [PublicObservation.tcpSteps, PublicObservation.tcps, PublicObservation.ipSteps,
        PublicObservation.linkSteps, List.filterMap_map] using at_.tcp_placed above live,
      by simpa [PublicObservation.tcpSteps, List.filterMap_map] using stood⟩,
    ⟨rfl, micros, .refl _ _, .refl _ _, stamped⟩,
    at_.tcpStepped mtu above live, rfl, .same, rfl, rfl, rfl, rfl, (List.append_nil _).symm,
      (List.append_nil _).symm⟩
  · constructor <;> simp [PublicObservation.linkSteps, PublicObservation.links, PublicObservation.ipSteps,
      PublicObservation.ips, PublicObservation.tcpSteps, PublicObservation.tcps, PublicObservation.udpSteps,
      PublicObservation.udps, PublicObservation.udpEnds, List.filterMap_map, UdpRowsMade.same]
  · simp [PublicObservation.device, List.filterMap_map]
  · simp [PublicObservation.links, PublicObservation.deviceLinkFrames, List.filterMap_map, linkDeviceFrames]
  · intro _ here; simp at here
  · intro _ here; simp [PublicObservation.framesRead, List.filterMap_map] at here
  · intro _ here; simp [PublicObservation.framesOverLimit, List.filterMap_map] at here

#print axioms PublicPollAt.tcpStep

end StackGlue.Poll
