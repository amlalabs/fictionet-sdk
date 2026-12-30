import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.QuietStep

/-! # An arrival TCP leaves alone

TCP takes a packet, or leaves it alone when it has no room to queue the answer, or a SYN when the resets that go before its
answer have none. Its timers may have made resets first, so what TCP owes is read after them. -/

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

/-- What the log is when TCP leaves `b` alone: not finished, and `b` may owe a reset, or it is a SYN and the resets that go
before its answer do not all fit in the places for them. -/
def LeftBusy (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (log : List TcpSettleEv) (b : CallsBelow Msg) : Prop :=
  ¬ (tcpForm config key cookieKey deviceMtu).Finished log ∧
    (MayOweReset (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey)
        (project log) b ∨
      ∃ st first, SynBehindResets (project log) b st first ∧ config.resets.val < st.replies.length + first.length)

theorem leftBusy_of_left {origin t : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {hBase : List LayerEv} {now : U64}
    {b : Bl} (rel : TcpRel mem laws config key cookieKey deviceMtu t log h) (same : project log = l ++ es)
    (left : TcpLayerAnswers.LeftAt mem laws config key cookieKey deviceMtu origin t l es hBase now b) :
    LeftBusy config key cookieKey deviceMtu log (tcpReadingWithSettle.below (downs h) (.record b)) := by
  rcases left.busy with ⟨queued, control⟩ | ⟨st, first, behind, over⟩
  · exact ⟨not_finished_of_queued rel queued, .inl (same ▸ control)⟩
  · refine ⟨?_, .inr ⟨st, first, same ▸ behind, Nat.lt_of_le_of_lt left.rel.clock_inv.owed_room over⟩⟩
    rintro ⟨⟨⟨-, empty, -⟩, -⟩, -⟩
    cases (same ▸ empty).symm.trans behind.1
    exact behind.2.1 (List.sublist_nil.mp behind.2.2.1)

/-- **Every arrival is taken or left alone, and it is left alone only by a host that owes something.** The two arms are those
of `MeetsRfc.arrive`; the second also says what the log was when TCP left the packet (`LeftBusy`). -/
theorem taken_or_left_alone (now : U64) (b : Bl)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (evidence : tcpArrivalEvidence deviceMtu b) :
    let m := tcpTakes mem
    let r := tcpForm config key cookieKey deviceMtu
    let Rel := TcpRel mem laws config key cookieKey deviceMtu
    let read := tcpReadingWithSettle.below (downs h) (.record b)
    ∃ s' es ev, m.arrive s now b = ok (.Done, s') ∧ Rel s' (log ++ es) (h ++ [ev]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) ∧
      (ev = .below b ∨ ev = .offered b ∧ HeldBack m s now ∧ r.controlOnly log read ∧
        ∃ t before after, es = before ++ after ∧ Rel t (log ++ before) h ∧ r.controlOnly (log ++ before) read ∧
          LeftBusy config key cookieKey deviceMtu (log ++ before) read) := by
  intro m r Rel read
  obtain ⟨kept, hBase, base⟩ := rel
  obtain ⟨s', es, ev, run, ⟨after, retired⟩, timed, onTime, how⟩ :=
    TcpLayerTopAssemblyDischarges.arrive_taken_or_left now b base.1 evidence
  have clock := (settle_clock_eq (config := config) (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu)
    kept.allowed.2 now).trans ((resolution_clock _ now).trans (strict_clock _ now))
  -- A step of the call that brings no name and no resolution keeps the relation.
  have next {t es xs}
      (now_ : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu t (project log ++ es)
        (hBase ++ xs))
      (rows : RowsKept mem s t) (places : TcpLayerSackInv.tablePlaces mem t.rows = TcpLayerSackInv.tablePlaces mem s.rows)
      (retired : RetiresWaits mem s t es)
      (timed : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (project log) now) es)
      (plain : xs = [] ∨ xs = [.below b] ∨ xs = [.offered b]) :
      OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore log) t (project log ++ es) (hBase ++ xs) := by
    have none_ : ∀ a ∈ tookAbove tcpReading hBase xs, a = .call 0 .abort := by
      rcases plain with rfl | rfl | rfl <;> simp [tookAbove]
    refine base.of_retired (base.named.of_quiet (·.toRel) (lasting_settledBefore log) now_ none_ rows.holders timed)
      ?_ rows retired places ?_ ?_
    all_goals rcases plain with rfl | rfl | rfl <;> simp [crossedResolution, downs]
  have rows := (RowsKept.refl s).of_arrive (laws := laws) run
  have last := next after rows (TcpLayerNoHangs.arrive_kept (scope := .any) laws trivial run (Nat.zero_le _) (.refl _)).table.runs
    retired timed
    (by rcases how with rfl | ⟨rfl, -⟩ <;> simp)
  refine ⟨s', es.map .base, liftEv ev, run, step_base kept base last, ?_, ?_, ?_⟩
  · rw [clock]
    exact settle_at_map_base (settled := SettledBefore log) timed
  · rw [clock]
    exact settle_onTime_of_base kept.allowed.2 (last.onTime (onTime_strict last.2.1.refused onTime))
  rcases how with rfl | ⟨rfl, held, control, t, before, later, rfl, left⟩
  · exact .inl rfl
  refine .inr ⟨rfl, held, control, t, before.map .base, later.map .base, List.map_append, ?_⟩
  have ⟨rows, places⟩ : RowsKept mem s t ∧ TcpLayerSackInv.tablePlaces mem t.rows = TcpLayerSackInv.tablePlaces mem s.rows := by
    rcases left.reached with rfl | ⟨_, _, _, ran⟩
    · exact ⟨.refl _, rfl⟩
    · exact ⟨TransportSteps.resets_before_answer laws (ArriveSteps.holders (key := s.key) (micros := s.micros)).toTransportSteps
        (RowsKept.refl s) ran,
        (TcpLayerNoHangs.resets_before_answer_kept (scope := .any) laws ran (.refl _)).table.runs⟩
  have mid := step_base kept base (xs := [])
    (next ((List.append_nil hBase).symm ▸ left.rel) rows places left.retired left.at_ (.inl rfl))
  rw [List.map_nil, List.append_nil] at mid
  have same : project (log ++ before.map .base) = project log ++ before := by rw [project_append, project_map_base]
  have busy := leftBusy_of_left mid same left
  exact ⟨mid, busy.2.imp_right fun ⟨st, first, behind, _⟩ => ⟨st, first, behind⟩, busy⟩

#print axioms not_finished_of_queued
#print axioms taken_or_left_alone

end TcpTop
