import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.QuietStep

/-! # An arrival TCP leaves alone

TCP takes a packet, or leaves it alone when it has no room to queue the answer. A packet left
alone is therefore one its rules read only as control, at a host that owes something: the log
before it is not finished. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- With a control reply queued the log is not finished: the reply is one it still owes. -/
theorem not_finished_of_queued (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (queued : 0 < s.owed_len.val) : ¬ (tcpForm config key cookieKey deviceMtu).Finished log := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨owed, state, count, -⟩ := base.toRel.host_queue.owed_match
  rintro ⟨⟨⟨-, empty, -⟩, -⟩, -⟩
  obtain rfl := Option.some.inj (state.symm.trans empty)
  exact absurd count (Nat.ne_of_lt queued)

/-- **Every arrival is taken or left alone, and it is left alone only by a host that owes a
reply.** The two arms are those of `MeetsRfc.arrive`; the second also says that the log before the
call is not finished. -/
theorem taken_or_left_alone (now : U64) (b : Bl)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (evidence : tcpArrivalEvidence deviceMtu b) :
    let m := tcpTakes mem
    let r := tcpForm config key cookieKey deviceMtu
    let Rel := TcpRel mem laws config key cookieKey deviceMtu
    ∃ s', m.arrive s now b = ok (.Done, s') ∧
      ((∃ es, Rel s' (log ++ es) (h ++ [.below b]) ∧
          r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now)) ∨
        ((OwesPrepare m s now ∨ HeldBack m s now) ∧
          r.controlOnly log (tcpReadingWithSettle.below (downs h) (.record b)) ∧ ¬ r.Finished log ∧
          ∃ es, Rel s' (log ++ es) (h ++ [.offered b]) ∧
            r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now))) := by
  intro m r Rel
  by_cases queued : 0 < s.owed_len.val
  · obtain ⟨a, s', run, -, steps⟩ := tcp_meets_open_resolution_with_settle.arrive now b rel evidence
    obtain rfl := TcpEffect.takes_arrive_answer_done mem run
    refine ⟨s', run, steps.imp ?_ ?_⟩
    · rintro ⟨es, after, timed, onTime, -, -⟩
      exact ⟨es, after nofun, timed, onTime⟩
    · rintro ⟨-, owes, control, rest⟩
      exact ⟨owes, control, not_finished_of_queued rel queued, rest⟩
  · obtain ⟨kept, hBase, base⟩ := rel
    obtain ⟨a, s', run, -, ⟨es, after, timed, onTime, -, -⟩ | ⟨-, ⟨pos, -⟩, -⟩⟩ :=
      TcpLayerTopAssemblyDischarges.arrive_taken_or_owes_reply now b base.1 evidence
    · obtain rfl := TcpEffect.takes_arrive_answer_done mem run
      have none_ : ∀ a ∈ tookAbove tcpReading hBase [.below b], a = .call 0 .abort := by
        simp [tookAbove]
      have rows := (RowsKept.refl s).of_arrive (laws := laws) run
      have named := base.named.of_quiet (·.toRel) (lasting_settledBefore log) after none_ rows.holders timed
      have next := base.of_rowsKept (crossed := [.below b]) named rfl rows
        ((TcpLayerNoHangs.keeps_fixed s).arrive ⟨_, _, base.1⟩ (.refl _) run).runs
      have clock := settle_clock_eq (config := config) (key := key) (cookieKey := cookieKey)
        (deviceMtu := deviceMtu) kept.allowed.2 now
      have open_ : (openResolutionForm config deviceMtu key cookieKey (SettledBefore log)).clock (project log) now =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (project log) now :=
        (resolution_clock _ now).trans (strict_clock _ now)
      refine ⟨s', run, .inl ⟨es.map TcpSettleEv.base, step_base kept base next, ?_, ?_⟩⟩
      · dsimp only [r]
        rw [clock]
        exact settle_at_map_base (settled := SettledBefore log) (open_ ▸ timed)
      · dsimp only [r]
        rw [clock]
        exact settle_onTime_of_base kept.allowed.2
          (open_ ▸ next.onTime (onTime_strict named.2.refused onTime))
    · exact (queued pos).elim

#print axioms not_finished_of_queued
#print axioms taken_or_left_alone

end TcpTop
