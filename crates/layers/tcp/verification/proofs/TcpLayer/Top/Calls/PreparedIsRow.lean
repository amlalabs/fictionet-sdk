import TcpLayer.Effect.Tcp.PreparedIsRow
import TcpLayer.Top.Calls.Relation

/-! # `Tcp::prepared_is_row`

When the layers below put off the segment `prepare` just answered, for want of the next hop's IPv6
address, the stack names the address (`waiting_for_v6`) and says "later" (`deferred`). Then
`prepared_is_row`, read before, says whether a connection waits for the address: a reset of the
host's own names none. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

private theorem mem_resolutions {es : List (CallsEv Msg)} {e : ResolutionEvent}
    (member : CallsEv.resolution e ∈ es) : e ∈ resolutions es :=
  List.mem_filterMap.mpr ⟨_, member, rfl⟩

/-- `prepared_is_row` is true exactly when the wait is recorded for a connection. -/
theorem preparedIsRow {offered : Tcp M Bf Rn Rw Ow} {now : U64}
    {hd : fictionet_core.layer.Header Rd} (token : U128) (nonzero : token ≠ 0#u128)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, offered)) :
    let r := tcpForm config key cookieKey deviceMtu
    ∃ row marked next es, Tcp.prepared_is_row mem offered = ok row ∧
      (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      TcpRel mem laws config key cookieKey deviceMtu next (log ++ es)
        (h ++ [.waiting token.val, .deferred (callTime now)]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) ∧
      (row = true ↔ ∃ nm, .base (.resolution (.waiting token.val (some nm))) ∈ es) := by
  intro r
  obtain ⟨kept, crossed, base⟩ := rel
  obtain ⟨out, ready, chosen, read, readyRel, chosenAt, sent, -⟩ :=
    (tcp_meets_open_resolution (lasting_settledBefore log)).prepare now base
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (read.symm.trans prepared)
  obtain ⟨-, -, chosenOn, -⟩ := sent hd rfl
  obtain ⟨marked, next, put, record, waited, deferred, ⟨-, putQuiet, named⟩, nextRel, putAt, putOn⟩ :=
    waiting_v6_extends_resolution_trace tcp_prepare_keeps token nonzero ⟨_, base.1⟩ prepared readyRel
      (lasting_settledBefore log)
  obtain ⟨row, isRow, rowIff⟩ := TcpEffect.Tcp.prepared_is_row_spec mem ready
  have chosenQuiet : resolutions chosen = [] :=
    resolutions_of_ordinary base.1 (crossed := []) (by simpa only [List.append_nil] using readyRel.1) rfl
  rw [clock_append_at chosenAt] at putAt putOn
  have nextBase : OpenResolutionRelOf mem laws (config.after log) key cookieKey deviceMtu (SettledBefore log) next
      (project log ++ (chosen ++ (put ++ [.resolution (.waiting token.val record)])))
      (crossed ++ [.waiting token.val, .deferred (callTime now)]) := by
    simpa only [List.append_assoc] using nextRel
  have nextTop : TcpRel mem laws config key cookieKey deviceMtu next
      (log ++ List.map TcpSettleEv.base (chosen ++ (put ++ [.resolution (.waiting token.val record)])))
      (h ++ [.waiting token.val, .deferred (callTime now)]) := step_base kept base nextBase
  refine ⟨row, marked, next, _, isRow, waited, deferred, nextTop, ?_, ?_, ?_⟩
  · dsimp only [r]
    rw [settle_clock_eq kept.allowed.2]
    exact settle_at_map_base (at_append chosenAt putAt)
  · dsimp only [r]
    rw [settle_clock_eq kept.allowed.2]
    exact settle_onTime_of_base kept.allowed.2 fun start => by
      simpa only [List.append_assoc] using putOn (chosenOn start)
  · rw [rowIff, ← named]
    constructor
    · intro some_name
      obtain ⟨nm, rfl⟩ := Option.isSome_iff_exists.mp some_name
      exact ⟨nm, List.mem_map_of_mem (by simp)⟩
    · rintro ⟨nm, member⟩
      obtain ⟨e, inside, same⟩ := List.mem_map.mp member
      obtain rfl := TcpSettleEv.base.inj same
      have := mem_resolutions inside
      rw [resolutions_append, resolutions_append, chosenQuiet, putQuiet] at this
      have recorded : ResolutionEvent.waiting token.val (some nm) = .waiting token.val record := by
        simpa [resolutions] using this
      cases recorded
      rfl

end TcpTop
