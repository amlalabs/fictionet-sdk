import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Calls
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.PathLimit

/-! # The calls of a size refusal taken as a lost segment that lowers the path limit

A size refusal whose limit keeps the send MSS but lowers the path limit of
the log takes the segment as lost (`unsent_chosen`) and logs, at time `t`,
`pathLimited nm pair t L tx more true`: IP's refusal and the reduction
(RFC 1191 section 6.4, RFC 8201 section 5.4), then the segment as sent; and,
when a congestion state is in force, the congestion record after them. Its
host log is that of a reduction that keeps the segment
(`pathLimited … false`), then the plain lost segment's (`unsentSeg`), then
the congestion record (`sizeCallsLost_hostLog_split`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- The calls of a size refusal taken as a lost segment that lowers the path
limit: the refusal, then the congestion record when there is one. -/
def sizeCallsLost (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat) (tx : Tx)
    (more : SendMore) (current : Option CongestionVars) : List (CallsEv Msg) :=
  .pathLimited nm pair t L tx more true ::
    (sizeCongestionTail t current).map (fun entry => .host (.conn nm ⟨none, none, .entry entry⟩))

variable (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat) (tx : Tx)
  (more : SendMore) (current : Option CongestionVars)

theorem sizeCallsLost_hostLog :
    toHostLog (sizeCallsLost nm pair t L tx more current) =
      (sizeReductionTags pair t L true tx more current).map (HostEv.conn nm) := by
  cases current <;> rfl

/-- The host log of the reduction and the lost segment is that of the
reduction alone, then that of the plain lost segment, then the congestion
record. -/
theorem sizeCallsLost_hostLog_split (refusal : IpRefusal) :
    toHostLog (sizeCallsLost nm pair t L tx more current) =
      toHostLog (CallsEv.pathLimited nm pair t L tx more false ::
        CallsEv.unsentSeg nm pair tx more refusal ::
        (sizeCongestionTail t current).map (fun entry => .host (.conn nm ⟨none, none, .entry entry⟩))) := by
  cases current <;> rfl

theorem sizeCallsLost_time :
    ∀ e ∈ sizeCallsLost nm pair t L tx more current, e.time = some t := by
  intro e member
  cases current <;>
    simp only [sizeCallsLost, sizeCongestionTail, Option.toList_none, Option.toList_some,
      List.map_nil, List.map_cons, List.mem_cons, List.not_mem_nil, or_false] at member
  · subst e; rfl
  · rcases member with rfl | rfl <;> rfl

theorem sizeCallsLost_below :
    (sizeCallsLost nm pair t L tx more current).flatMap CallsEv.below = [.sizeRefusal L] := by
  cases current <;> rfl

theorem sizeCallsLost_above :
    (sizeCallsLost nm pair t L tx more current).flatMap CallsEv.above = [] := by
  cases current <;> rfl

theorem sizeCallsLost_up :
    (sizeCallsLost nm pair t L tx more current).flatMap CallsEv.up = [] := by
  cases current <;> rfl

theorem sizeCallsLost_down :
    (sizeCallsLost nm pair t L tx more current).flatMap CallsEv.down =
      [.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more)] := by
  cases current <;> rfl

theorem sizeCallsLost_owed (log : List (CallsEv Msg)) :
    owedState (log ++ sizeCallsLost nm pair t L tx more current) = owedState log := by
  unfold owedState
  rw [owedFrom_append]
  cases current <;> cases owedFrom OwedState.empty log <;> rfl

theorem sizeCallsLost_reports (log : List (CallsEv Msg)) :
    pendingReports (log ++ sizeCallsLost nm pair t L tx more current) = pendingReports log := by
  unfold pendingReports
  rw [pendingReportsFrom_append]
  cases current <;> cases pendingReportsFrom [] log <;> rfl

theorem sizeCallsLost_not_unmatched :
    ∀ x ∈ sizeCallsLost nm pair t L tx more current, ∀ t' e, x ≠ .unmatchedIcmp t' e := by
  intro x member t' e same
  subst same
  cases current <;> simp [sizeCallsLost, sizeCongestionTail] at member

theorem sizeCallsLost_no_deferred :
    ∀ time n, CallsEv.deferred time n ∉ sizeCallsLost nm pair t L tx more current := by
  intro time n member
  cases current <;> simp [sizeCallsLost, sizeCongestionTail] at member

theorem sizeCallsLost_mem {x : CallsEv Msg} (member : x ∈ sizeCallsLost nm pair t L tx more current) :
    x = .pathLimited nm pair t L tx more true ∨ x.sizeQuiet = true := by
  cases current <;>
    simp only [sizeCallsLost, sizeCongestionTail, Option.toList_none, Option.toList_some,
      List.map_nil, List.map_cons, List.mem_cons, List.not_mem_nil, or_false] at member
  · exact Or.inl member
  · rcases member with same | same
    · exact Or.inl same
    · subst same; exact Or.inr rfl

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

/-- `PathLimitOk` across the calls of a lost segment whose limit lowers the
path limit under every reading of the log before it. -/
theorem pathLimitOk_append_sizeCallsLost {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (CallsEv Msg)}
    (h : PathLimitOk cfgOf secret tolPpm cfg log cookies)
    (lowered : ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies →
      lowersPath (cfgOf secret) cs (toHostLog log) nm pair L = true) :
    PathLimitOk cfgOf secret tolPpm cfg (log ++ sizeCallsLost nm pair t L tx more current)
      cookies := by
  intro i x hi cs hr
  by_cases hlt : i < log.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hr ⊢
    exact h i x hi cs hr
  · rw [List.getElem?_append_right (by omega)] at hi
    rcases sizeCallsLost_mem nm pair t L tx more current (List.mem_of_getElem? hi) with same | quiet
    · subst same
      have first : i - log.length = 0 := by
        by_contra later
        obtain ⟨k, hk⟩ : ∃ k, i - log.length = k + 1 := ⟨i - log.length - 1, by omega⟩
        rw [hk] at hi
        cases current with
        | none => cases k <;> simp [sizeCallsLost, sizeCongestionTail] at hi
        | some c =>
          cases k with
          | zero => simp [sizeCallsLost, sizeCongestionTail] at hi
          | succ k => simp [sizeCallsLost, sizeCongestionTail] at hi
      have atLog : i = log.length := by omega
      subst atLog
      rw [List.take_left' rfl] at hr ⊢
      exact lowered cs hr
    · exact sizeRefusalOk_of_quiet quiet

end TcpLayerSizeRefusal
