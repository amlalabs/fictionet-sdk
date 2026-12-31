import RfcFormTcpCalls.OldestTo
import StackProofs.Top.Accept.SynsApart
import StackProofs.Top.Glue.PollNetTraceReached
import TcpLayer.Top.Calls.LastOpening
import TcpLayer.Top.Calls.OrderOnRecord

/-! # `RecordsHold.resetsFirst`: the resets of a pair and its SYN leave in order -/

open fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open StackGlue.Poll
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {o : Offsets} {s : Settings} {r : Records}

/-- A queued reply between the two sockets of a pair has its addresses. -/
private theorem way_of_pair {reply : QueuedReply} {pair : Lookup.Pair HostForm.Address} (same : reply.pair = pair) :
    (pair.localSocket.address, pair.remoteSocket.address) = (reply.way.1, reply.way.2.1) := by
  subst same; cases reply <;> rfl

/-- An event of the host is in the calls' log at one place of TCP's. -/
private theorem split_project {log : List TcpSettleEv} {e : HostEv Msg} {a b : List (CallsEv Msg)}
    (split : project log = a ++ .host e :: b) :
    ∃ before since, log = before ++ .base (.host e) :: since ∧ project before = a ∧ project since = b := by
  induction log generalizing a with
  | nil => simp [project] at split
  | cons first log ih =>
    cases a with
    | nil =>
      cases first with
      | base => cases split; exact ⟨[], log, rfl, rfl, rfl⟩
      | settleFlush => cases split
      | _ => obtain ⟨before, since, rfl, rest⟩ := ih split; exact ⟨_ :: before, since, rfl, rest⟩
    | cons _ a =>
      cases first with
      | base | settleFlush =>
        obtain ⟨rfl, rest⟩ := List.cons.inj split
        obtain ⟨before, since, rfl, rfl, rfl⟩ := ih rest
        exact ⟨_ :: before, since, rfl, rfl, rfl⟩
      | _ => obtain ⟨before, since, rfl, rest⟩ := ih split; exact ⟨_ :: before, since, rfl, rest⟩

private theorem opens_base {nm : Nat} {e : CallsEv Msg} : opensConnection nm (.base e) = opens nm e := by
  unfold opensConnection opens
  split <;> simp_all

private theorem queuedBy_same (st : OwedState) (log : List (CallsEv Msg)) : queuedBy st log = TcpLayerTopInv.queuedBy st log := by
  induction log generalizing st with
  | nil => rfl
  | cons e log ih => simp only [queuedBy, TcpLayerTopInv.queuedBy, ih]; cases HostCalls.owedStep st e <;> rfl

/-- What was owed when a connection opened, read off the whole log. -/
private theorem owedAtOpening_of_calls {done : List TcpSettleEv} {nm : Nat} {pair : Lookup.Pair HostForm.Address} {old : List QueuedReply}
    {owed : OwedState} (opened : TcpLayerTopInv.OwedAtOpening (project done) nm pair old) (owes : owedState (project done) = some owed) :
    OwedAtOpening done nm pair owed.replies old ∧ ∃ later, owed.replies = old ++ later := by
  obtain ⟨before, opening, since, was, now, later, cut, is, others, start, none_, state, queue, new⟩ := opened
  cases owes.symm.trans state
  obtain ⟨y, rfl⟩ := TcpTop.conn_of_opens is
  obtain ⟨before, since, rfl, rfl, rfl⟩ := split_project cut
  refine ⟨⟨before, _, since, was, later, rfl, opens_base.trans is, fun e there => ?_, start, none_, queue, queuedBy_same .. ▸ new⟩, later, queue⟩
  cases e with
  | base e => exact opens_base.trans (others e (List.mem_flatMap.mpr ⟨_, there, List.mem_singleton_self e⟩))
  | _ => rfl

theorem SynsApart.resets_first (apart : SynsApart o s r) (reached : PublicReached p state m) (logs : r.tcpLog = m.tcpLog) :
    ResetsFirst o s r := by
  intro done e later split
  have passes := apart _ _ _ split
  obtain ⟨leads, last, owed, next, owes, step⟩ :=
    TcpTop.TcpRel.at_event reached.tcp.1 (logs.symm.trans split)
  dsimp only
  split
  · intro syn
    obtain ⟨pair, owed, rfl, owes, aborts⟩ := leads syn
    obtain ⟨_, old, ⟨⟩, opened⟩ := TcpTop.TcpRel.owed_at_opening reached.tcp.1 (logs.symm.trans split) rfl syn
    obtain ⟨opened, later, queue⟩ := owedAtOpening_of_calls opened owes
    exact ⟨pair, owed, rfl, owes, aborts, old, opened, fun reset inside _ its =>
      passes syn pair owed rfl owes reset (queue ▸ List.mem_append_left later inside) its _ (List.mem_singleton.mpr rfl) (way_of_pair its)⟩
  · intro _
    simp only [HostCalls.owedStep] at step
    split at step
    · rename_i taken
      split at step
      · obtain ⟨before, after, queue, -, way, others⟩ := takeOldestTo_eq_some.mp taken
        rename_i same
        obtain ⟨destination, source, rfl, rfl⟩ := same
        obtain rfl := congrArg (·.2.2) way
        exact ⟨owed, before, _, after, owes, queue, source, destination, others, fun reset inside _ its =>
          passes owed before _ owes queue others reset inside _ (List.mem_singleton.mpr rfl) (way_of_pair its)⟩
      · cases step
    · cases step
  · exact ⟨owed, owes, last owes⟩
  · trivial

end StackAccept
