import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.QuietStep

/-! # An arrival TCP leaves alone

TCP takes a packet, or leaves it alone when it has no room to queue the answer, or the resets that go before the packet opens
a connection. Its timers may have made resets first, so what TCP owes is read after them. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- What the log is when TCP leaves `b` alone: not finished, and `b` may owe a reset, or it is a SYN and the resets that go
before its answer do not all fit in the places for them. -/
def LeftBusy (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (log : List TcpSettleEv) (b : CallsBelow Msg) : Prop :=
  ¬ (tcpForm config key cookieKey deviceMtu).Finished log ∧
    (MayOweReset (tcpNamedConfigOf (config.after log).receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey)
        (project log) b ∨
      ∃ st first, SynBehindResets (project log) b st first ∧ config.resets.val < st.replies.length + first.length)

theorem leftBusy_of_left {origin t : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {hBase : List LayerEv} {now : U64}
    {b : Bl} (same : project log = l ++ es)
    (left : TcpLayerAnswers.LeftAt mem laws (config.after log) key cookieKey deviceMtu origin t l es hBase now b) :
    LeftBusy config key cookieKey deviceMtu log (tcpReadingWithSettle.below (downs h) (.record b)) := by
  rcases left.busy with ⟨owes, control⟩ | ⟨st, first, behind, over⟩
  · exact ⟨fun ⟨⟨⟨_, empty, _⟩, _⟩, _⟩ => owes (same ▸ empty), .inl (same ▸ control)⟩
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
    TcpLayerTopAssemblyDischarges.arrive_taken_or_left now b base.1 evidence base.2.1.released base.leads.free
  have clock := settle_clock_host (config := config) (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu)
    kept.allowed.2 now
  -- A step of the call that brings no name and no resolution keeps the relation.
  have next {t es xs}
      (now_ : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws (config.after log) key cookieKey deviceMtu t (project log ++ es)
        (hBase ++ xs))
      (rows : RowsKept mem s t fun _ => True) (free : TcpLayerTopRowsInvPlus.PairsFree mem t)
      (waits : OpeningWaits mem t (project log ++ es)) (known : HandshakesKnown mem t (project log ++ es))
      (retired : RetiresWaits mem s t es)
      (timed : (tcpHostForm (config.after log).receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm (config.after log).receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (project log) now) es)
      (plain : xs = [] ∨ xs = [.below b] ∨ xs = [.offered b]) :
      OpenResolutionRelOf mem laws (config.after log) key cookieKey deviceMtu (SettledBefore log) t (project log ++ es) (hBase ++ xs) := by
    have none_ : ∀ a ∈ tookAbove tcpReading hBase xs, a = .call 0 .abort := by
      rcases plain with rfl | rfl | rfl <;> simp [tookAbove]
    refine base.of_silent now_
      (base.named.of_quiet (·.toRel) (lasting_settledBefore log) now_ none_ rows.holders free timed).2.1 ?_ rows free waits known
        retired ?_ ?_
    all_goals rcases plain with rfl | rfl | rfl <;> simp [crossedResolution, downs]
  have rows := (RowsKept.refl s).of_arrive (laws := laws) run
  have last := next after rows
    (base.leads.free.of_arrive base.1 TcpLayerTopAssemblyDischarges.tickDeferredReceiptPlus base.2.1.released run)
    (base.leads.waits.of_arrive base.leads.known TcpLayerTopAssemblyDischarges.tickDeferredReceiptPlus base.1 after
      (how.imp_right And.left) timed run)
    (base.leads.known.of_arrive TcpLayerTopAssemblyDischarges.tickDeferredReceiptPlus base.1 after (how.imp_right And.left) run)
    retired timed (by rcases how with rfl | ⟨rfl, -⟩ <;> simp)
  refine ⟨s', es.map .base, liftEv ev, run, step_base kept base last, ?_, ?_, ?_⟩
  · rw [clock]
    exact settle_at_map_base (config' := config.after log) (settled := SettledBefore log) timed
  · rw [clock]
    exact settle_onTime_of_base kept.allowed.2 (last.onTime (onTime_strict last.2.1.refused onTime))
  rcases how with rfl | ⟨rfl, held, control, t, before, later, rfl, left⟩
  · exact .inl rfl
  refine .inr ⟨rfl, held, control, t, before.map .base, later.map .base, List.map_append, ?_⟩
  have rows : RowsKept mem s t := by
    rcases left.reached with rfl | ⟨_, _, _, ran⟩
    · exact .refl _
    · exact ArriveSteps.kept.resets_before_answer laws (RowsKept.refl s) ran
  have host : TcpLayerNoHangs.HostKept mem .still s t := by
    rcases left.reached with rfl | ⟨_, _, _, ran⟩
    · exact .refl _
    · exact TcpLayerNoHangs.resets_before_answer_kept laws ran (.refl _)
  have mid := step_base kept base (xs := [])
    (next ((List.append_nil hBase).symm ▸ left.rel)
    (rows.mono fun _ _ _ same => same.mono fun _ => False.elim) (base.leads.free.of_rows base.pairsOnce rows.pairs)
    (base.leads.waits.quiet (xs := []) base.1 ((List.append_nil hBase).symm ▸ left.rel) (List.forall_mem_nil _)
      (host.stays id) rows.connections)
    (base.leads.known.kept (xs := []) base.1 ((List.append_nil hBase).symm ▸ left.rel) (NumbersKept.of_kept host).settled nofun)
    left.retired left.at_ (.inl rfl))
  rw [List.map_nil, List.append_nil] at mid
  have same : project (log ++ before.map .base) = project log ++ before := by rw [project_append, project_map_base]
  have busy := leftBusy_of_left (h := h) same (by rwa [after_append_base])
  exact ⟨mid, busy.2.imp_right fun ⟨st, first, behind, _⟩ => ⟨st, first, behind⟩, busy⟩

#print axioms taken_or_left_alone

end TcpTop
