import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Calls
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.PathLimit

/-! # The calls of a size refusal taken as a lost segment that lowers the path limit

A size refusal whose limit keeps the send MSS but lowers the path limit of
the log is logged in native order (owner ruling (a)): native
`too_large_chosen` runs `limit_segment` first (the path MSS lowered; the
congestion record belongs to that reduction, as on the ICMP path) and only
then `unsent_chosen` (the segment counts as sent, lost on the way). So the
log at time `t` reads IP's refusal and the reduction (RFC 1191 section 6.4,
RFC 8201 section 5.4), the congestion record when a congestion state is in
force, and then the segment sent: the reduction's host events
(`sizeReductionHostTags`), then the plain lost segment
`unsentSeg nm pair tx more (.tooLarge L)`, which takes IP's refusal from
below and gives the segment down. At the lost segment the limit lowers no
path limit of the log any more: the reduction is logged before it
(`pathLimitOk_append_sizeCallsLost`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- The host events of the reduction: IP's refusal, the reduction, then the
congestion record when there is one. -/
def sizeLostHostCalls (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat)
    (current : Option CongestionVars) : List (CallsEv Msg) :=
  (sizeReductionHostTags pair t L current).map (fun x => .host (.conn nm x))

/-- The calls of a size refusal taken as a lost segment that lowers the path
limit: the reduction's host events, then the segment as a lost segment. -/
def sizeCallsLost (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat) (tx : Tx)
    (more : SendMore) (current : Option CongestionVars) : List (CallsEv Msg) :=
  sizeLostHostCalls nm pair t L current ++ [.unsentSeg nm pair tx more (.tooLarge L)]

variable (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat) (tx : Tx)
  (more : SendMore) (current : Option CongestionVars)

theorem sizeLostHostCalls_hostLog :
    toHostLog (sizeLostHostCalls nm pair t L current) =
      (sizeReductionHostTags pair t L current).map (HostEv.conn nm) := by
  cases current <;> rfl

/-- The host log: IP's refusal, the reduction, the congestion record, then
the segment sent. -/
theorem sizeCallsLost_hostLog :
    toHostLog (sizeCallsLost nm pair t L tx more current) =
      (sizeReductionHostTags pair t L current).map (HostEv.conn nm) ++
        [.conn nm ⟨some pair, none, .entry (.sent tx more)⟩] := by
  cases current <;> rfl

theorem sizeCallsLost_time (sentAt : tx.t = t) :
    ∀ e ∈ sizeCallsLost nm pair t L tx more current, e.time = some t := by
  intro e member
  cases current <;>
    simp only [sizeCallsLost, sizeLostHostCalls, sizeReductionHostTags, sizeCongestionTail,
      Option.toList_none, Option.toList_some, List.map_nil, List.map_cons, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  · rcases member with rfl | rfl | rfl <;> first | rfl | exact congrArg some sentAt
  · rcases member with rfl | rfl | rfl | rfl <;> first | rfl | exact congrArg some sentAt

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
  cases current <;>
    simp [sizeCallsLost, sizeLostHostCalls, sizeReductionHostTags, sizeCongestionTail] at member

theorem sizeCallsLost_no_deferred :
    ∀ time n, CallsEv.deferred time n ∉ sizeCallsLost nm pair t L tx more current := by
  intro time n member
  cases current <;>
    simp [sizeCallsLost, sizeLostHostCalls, sizeReductionHostTags, sizeCongestionTail] at member

theorem sizeLostHostCalls_quiet :
    ∀ x ∈ sizeLostHostCalls nm pair t L current, x.sizeQuiet = true := by
  intro x member
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  rfl

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

/-- `PathLimitOk` across the calls of a lost segment whose limit lowers the
path limit: the reduction's host events are no size refusal, and at the lost
segment, after the reduction, the limit lowers no path limit under every
reading of the log before it. -/
theorem pathLimitOk_append_sizeCallsLost {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (CallsEv Msg)}
    (h : PathLimitOk cfgOf secret tolPpm cfg log cookies)
    (unlowered : ∀ cs, HostReads cfgOf secret tolPpm cfg
        (toHostLog (log ++ sizeLostHostCalls nm pair t L current)) cs cookies →
      lowersPath (cfgOf secret) cs (toHostLog (log ++ sizeLostHostCalls nm pair t L current))
        nm pair L = false) :
    PathLimitOk cfgOf secret tolPpm cfg (log ++ sizeCallsLost nm pair t L tx more current)
      cookies := by
  have hostPart := pathLimitOk_append h (sizeLostHostCalls_quiet nm pair t L current)
  rw [sizeCallsLost, ← List.append_assoc]
  intro i x hi cs hr
  by_cases hlt : i < (log ++ sizeLostHostCalls nm pair t L current).length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hr ⊢
    exact hostPart i x hi cs hr
  · rw [List.getElem?_append_right (by omega)] at hi
    have atEnd : i = (log ++ sizeLostHostCalls nm pair t L current).length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_singleton] at this
      omega
    subst atEnd
    rw [Nat.sub_self] at hi
    obtain rfl := (Option.some.inj hi).symm
    rw [List.take_left' rfl] at hr ⊢
    exact unlowered cs hr

end TcpLayerSizeRefusal
