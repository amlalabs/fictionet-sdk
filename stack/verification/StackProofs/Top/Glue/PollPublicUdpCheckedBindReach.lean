import StackProofs.Top.Glue.PollReach
import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative
import UdpLayer.Top.ResolutionBind

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports
open Machines Machines.Calls UdpLayerSim UdpLayerTop UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The existing native poll calls and the checked bind on the row selected
by the typed socket wrapper. The row index stays part of the command. -/
def pollApiWithSelectedUdpBind
    (mem : memory.Memory UM U P Rows Addr) {Q A : Type} (api : Api Layers Q A) :
    Api Layers (Sum Q (Usize × BindRequest)) (Sum A BindOutcome) where
  admits s
    | .inl ask => api.admits s ask
    | .inr (slot, _) =>
      ∃ row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.upper.second.rows slot =
        ok (some row) ∧ row.port = 0#u16
  call s now
    | .inl ask => do
      let (answer, next) ← api.call s now ask
      ok (.inl answer, next)
    | .inr (slot, rq) => do
      let (answer, next) ← Udp.bind_at mem s.upper.second slot rq
      ok (.inr answer, { s with upper := { s.upper with second := next } })

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {Q A : Type}
local notation "Memory" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "SelectedApi" =>
  (@pollApiWithSelectedUdpBind R MB TM UM B G C O U P Rows Addr Memory Q A)

/-- Native calls already recorded in a poll reach keep their exact results in
the extended API, with no change to the reached layer state. -/
theorem pollReach_with_selected_udp_bind {api : Api Layers Q A} {initial current : Layers}
    (run : PollReach tcp udp api initial current) :
    PollReach tcp udp (SelectedApi api) initial current := by
  refine Reach.oneCall run (P := PollReach tcp udp (SelectedApi api) initial) .start ?_
  intro before after tick kind reached step
  cases step with
  | arrive call stable => exact .arrive reached call stable
  | refused call backs refuse => exact .refused reached call backs refuse
  | release call release => exact .release reached call release
  | heldRefused call held backs refuse release =>
    exact .heldRefused reached call held backs refuse release
  | @call _ request answer admitted returned =>
    refine Reach.call (now := tick) (q := .inl request) (x := .inl answer) reached ?_ ?_
    · exact admitted
    · simp [pollApiWithSelectedUdpBind, returned]
  | pull call => exact .pull reached call
  | pulledRefused call backs refuse => exact .pulledRefused reached call backs refuse
  | want call => exact .want reached call
  | prepare call => exact .prepare reached call
  | emit prepare len emit => exact .emit reached prepare len emit
  | unsent prepare unsent => exact .unsent reached prepare unsent
  | deferred prepare defer => exact .deferred reached prepare defer
  | wrap header len sized wrap => exact .wrap reached header len sized wrap

/-- Bind the actual chosen unbound row in the joined UDP component, retaining
the actual command and answer as an admitted native API call. -/
theorem pollReach_selected_udp_bind
    {api : Api Layers Q A} {initial current : Layers} {tick : U64} {slot : Usize} {row : Socket U P}
    {rq : BindRequest} {answer : BindOutcome} {next : Udp UM U P Rows Addr}
    (prior : PollReach tcp udp (SelectedApi api) initial current)
    (read : (Memory).fictionet_corelayerRowsSelf_RowsSocketInst.row current.upper.second.rows slot = ok (some row))
    (free : row.port = 0#u16)
    (native : Udp.bind_at Memory current.upper.second slot rq = ok (answer, next)) :
    let reached := { current with upper := { current.upper with second := next } }
    (SelectedApi api).admits current (.inr (slot, rq)) ∧ (SelectedApi api).call current tick (.inr (slot, rq)) = ok (.inr answer, reached) ∧
      PollReach tcp udp (SelectedApi api) initial reached := by
  intro reached
  have admitted : (SelectedApi api).admits current (.inr (slot, rq)) := ⟨row, read, free⟩
  have actual : (SelectedApi api).call current tick (.inr (slot, rq)) = ok (.inr answer, reached) := by
    simp [pollApiWithSelectedUdpBind, native, reached]
  exact ⟨admitted, actual, .call prior admitted actual⟩

/-- Which joined call was made by one typed bind. A wrapper refusal on
handle or socket state never enters the UDP layer. -/
theorem public_udp_checked_bind_reaches
    {api : Api Layers Q A} {initial current : Layers} {before after : UdpSocks} {tick : U64}
    {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.udp.BindError}
    (prior : PollReach tcp udp (SelectedApi api) initial current)
    (related : current.upper.second = before.udp)
    (run : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (answer, after)) :
    let reached := { current with upper := { current.upper with second := after.udp } }
    PollReach tcp udp (SelectedApi api) initial reached ∧
    ((after = before ∧ reached = current) ∨
      ∃ slot layerAnswer,
        let rq : BindRequest := { address := endpoint.address, port := endpoint.port, remote := none }
        sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot) ∧
        answer = publicUdpBindResult layerAnswer ∧
        (SelectedApi api).admits current (.inr (slot, rq)) ∧
        (SelectedApi api).call current tick (.inr (slot, rq)) = ok (.inr layerAnswer, reached)) := by
  intro reached
  have unchanged : { current with upper := { current.upper with second := before.udp } } = current := by
    rw [← related]
  cases udpSockets_checked_bind_of_run run with
  | invalidHandle _ _ | missingRow _ _ _ | occupiedRow _ _ _ _ _ =>
    have sameState : reached = current := unchanged
    exact ⟨sameState.symm ▸ prior, Or.inl ⟨rfl, sameState⟩⟩
  | checked slot row result next lookup read free ran =>
    have read' : (Memory).fictionet_corelayerRowsSelf_RowsSocketInst.row current.upper.second.rows slot =
        ok (some row) := by rw [related]; exact read
    have ran' : Udp.bind_at Memory current.upper.second slot
        { address := endpoint.address, port := endpoint.port, remote := none } = ok (result, next) := by
      rw [related]
      exact ran
    obtain ⟨admitted, actual, advanced⟩ := pollReach_selected_udp_bind (tick := tick) prior read' free ran'
    exact ⟨advanced, Or.inr ⟨slot, result, lookup, rfl, admitted, actual⟩⟩

/-- The selected public bind advances the actual joined state and UDP call
history together, including native ephemeral-draw refusals. -/
theorem public_udp_checked_bind_reaches_with_history
    {api : Api Layers Q A} {initial current : Layers} {before after : UdpSocks} {tick : U64}
    {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.udp.BindError}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {l h q tagged}
    (metaLaw : Lawful (Memory).coreconvertAsRefSelf_MetaSliceMetaInst (Memory).coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (Memory).fictionet_corelayerRowsSelf_RowsSocketInst)
    (cfgOk : CfgOk cfg) (layerFacts : LayerFactsOf cfg facts)
    (prior : PollReach tcp udp (SelectedApi api) initial current)
    (related : current.upper.second = before.udp)
    (model : ResolutionCallRel Memory cfg facts n before.udp l h q tagged)
    (run : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (answer, after)) :
    let reached := { current with upper := { current.upper with second := after.udp } }
    PollReach tcp udp (SelectedApi api) initial reached ∧
    ((after = before ∧ reached = current ∧ ResolutionCallRel Memory cfg facts n after.udp l h q tagged) ∨
      ∃ slot layerAnswer q' events,
        let rq : BindRequest := { address := endpoint.address, port := endpoint.port, remote := none }
        let empty : Slice U8 := Slice.from [] (by simp)
        sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot) ∧
        answer = publicUdpBindResult layerAnswer ∧
        (SelectedApi api).admits current (.inr (slot, rq)) ∧
        (SelectedApi api).call current tick (.inr (slot, rq)) = ok (.inr layerAnswer, reached) ∧
        ResolutionCallRel Memory cfg facts n after.udp (l ++ events)
          (h ++ [.above (.call (.Bind rq, empty)),
            .up (.answer (some (.Bound layerAnswer (boundHandle slot layerAnswer)), empty))]) q' tagged ∧
        (q.ReportSlotSound → q'.ReportSlotSound)) := by
  intro reached
  obtain ⟨actualReach, outcome⟩ := public_udp_checked_bind_reaches (tick := tick) prior related run
  refine ⟨actualReach, ?_⟩
  rcases outcome with ⟨unchanged, state⟩ | ⟨slot, layerAnswer, readback, answerRead, admitted, actual⟩
  · exact Or.inl ⟨unchanged, state, by rwa [unchanged]⟩
  · right
    let rq : BindRequest := { address := endpoint.address, port := endpoint.port, remote := none }
    let empty : Slice U8 := Slice.from [] (by simp)
    have free : Free (Memory).fictionet_corelayerRowsSelf_RowsSocketInst before.udp.rows slot := by
      change ∃ row, (Memory).fictionet_corelayerRowsSelf_RowsSocketInst.row before.udp.rows slot =
        ok (some row) ∧ row.port = 0#u16
      rw [← related]
      exact admitted
    obtain ⟨nativeAnswer, nativeUdp, q', events, native, udpHistory, sound⟩ :=
      model.bind_at metaLaw rows cfgOk layerFacts.host_addresses layerFacts.ephemeral
        layerFacts.ephemeral_draw layerFacts.max_ports free rq empty
    have sameCall : (SelectedApi api).call current tick (.inr (slot, rq)) =
        ok (.inr nativeAnswer, { current with upper := { current.upper with second := nativeUdp } }) := by
      simp [pollApiWithSelectedUdpBind, related, native]
    obtain ⟨answerEq, reachedEq⟩ := Library.ok_pair_inj (sameCall.symm.trans actual)
    cases answerEq
    have sameUdp : nativeUdp = after.udp := congrArg (fun value : Layers => value.upper.second) reachedEq
    exact ⟨slot, _, q', events, readback, answerRead, admitted, actual,
      by rw [← sameUdp]; exact udpHistory, sound⟩

#print axioms public_udp_checked_bind_reaches_with_history
#print axioms pollReach_with_selected_udp_bind
#print axioms pollReach_selected_udp_bind
#print axioms public_udp_checked_bind_reaches

end StackGlue.Poll
