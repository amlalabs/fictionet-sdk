import UdpLayer.Lemmas.Sim.SendQueues
import UdpLayer.Top.Carried
import UdpLayer.Top.Form.RetainedLaws
import UdpLayer.Top.Form.Sizes
import UdpLayer.Top.Refit.Grown
import UdpLayer.Top.Refit.Ledger
import UdpLayer.Top.Refit.Tied

/-! # The layer over runs in which sockets get other queues

`RefitRel` relates the layer to a log of `udpConfiguredForm` with `Udp::refit` and new sockets in it. UDP's own steps
keep it (`RefitRel.carries`), and so do `Udp::refit` (`RefitRel.calls`) and new sockets (`RefitRel.grown`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines.Storage (RowsGrown)
open Machines Machines.Calls Udp.Host
open scoped UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The layer `s` stands for the run of `log`, whose settings are those of the start and which has as many sockets as
the table; `history` crossed in it. -/
def RefitRel (c₀ c : Cfg) (facts : Facts) (s : Udp X M P R AD) (log : List UdpConfiguredEvent)
    (history : RefitHistory M P) : Prop :=
  (∀ event ∈ log, KeepsSettings event) ∧
    ∃ (n : Usize) (own : UdpHistory) (projects : Projects refitProject own history) (q : _) (tagged : _),
      (octetsNow facts.sockets (log.map .configured)).length = n.val ∧ q.ReportSlotSound ∧
      ResolutionCallRel mem c₀ (.refits mem facts c (log := log) projects) n s [] own q tagged

variable {mem} {c₀ c : Cfg} {facts : Facts} {s : Udp X M P R AD} {log : List UdpConfiguredEvent}
  {history : RefitHistory M P} {n : Usize} {own : UdpHistory} {q : RunWithResolution} {tagged}

theorem RefitRel.of (settings : ∀ event ∈ log, KeepsSettings event)
    (length : (octetsNow facts.sockets (log.map .configured)).length = n.val)
    (projects : Projects refitProject own history)
    (run : Rfc.Runs (udpConfiguredInit facts) (UdpConfiguredEvent.step facts c) log { res := q })
    (kept : Kept (udpConfiguredForm facts c) (udpRefitReading mem) log history) (sound : q.ReportSlotSound)
    (related : ∀ ledger : Ledger facts, ledger.Holds [] own q → ResolutionCallRel mem c₀ ledger n s [] own q tagged) :
    RefitRel mem c₀ c facts s log history :=
  ⟨settings, n, own, projects, q, tagged, length, sound, related _ ⟨[], by simpa using ⟨run, kept⟩⟩⟩

/-- The run and what crossed in it. -/
private theorem holds {projects : Projects refitProject own history}
    (related : ResolutionCallRel mem c₀ (.refits mem facts c (log := log) projects) n s [] own q tagged) :
    Rfc.Runs (udpConfiguredInit facts) (UdpConfiguredEvent.step facts c) log { res := q } ∧
      Kept (udpConfiguredForm facts c) (udpRefitReading mem) log history := by
  obtain ⟨xs, same_, held⟩ := related.held
  obtain rfl := List.self_eq_append_right.mp same_
  simpa using held

theorem RefitRel.new (related : ResolutionCallRel mem c₀ (.new facts) n s [] [] q tagged) (sound : q.ReportSlotSound)
    (length : facts.sockets.length = n.val) : RefitRel mem c₀ c facts s [] [] := by
  obtain ⟨run, _⟩ := related.held
  have run : Rfc.Runs (udpConfiguredInit facts) (UdpConfiguredEvent.step facts c) [] { res := q } := by
    generalize same_ : ([] : List (ResolutionEvent Msg)) = none_ at run
    cases run with
    | nil start => exact .nil ⟨start.1, by rw [start.2]⟩
    | snoc => simp at same_
  exact .of (by simp) (by simpa [octetsNow] using length) ⟨rfl, rfl⟩ run ⟨⟨_, run⟩, rfl, rfl, .nil, .nil⟩ sound
    fun _ held => { related with held }

/-- UDP's own events change no size. -/
private theorem octets_own (es : List (ResolutionEvent Msg)) :
    octetsNow facts.sockets ((log ++ es.map ownEvent).map .configured) = octetsNow facts.sockets (log.map .configured) := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih => simpa [octetsNow, octetsAfter] using ih

theorem RefitRel.carries : Carries mem c₀ facts (udpConfiguredForm facts c) (udpRefitReading mem) ownEvent Sum.inl Sum.inl
    (RefitRel mem c₀ c facts) where
  kept := fun ⟨_, _, _, _, _, _, _, _, related⟩ => (holds related).2
  steps := fun {_ log history} ⟨settings, n, own, projects, q, tagged, length, sound, related⟩ => by
    refine ⟨_, n, [], own, q, tagged, ⟨related, sound⟩, fun {_ es xs _ _} after sound => ?_, fun es q' run empty errors =>
      ⟨_, runs_append (holds related).1 (runs_own run), empty, errors⟩⟩
    obtain ⟨xs', same_, run, kept⟩ := after.held
    obtain rfl := List.append_cancel_left same_
    exact .of (by simpa [or_imp, forall_and, KeepsSettings] using settings) (by rwa [octets_own])
      (projects.append (udpRefitReading_reads (mem := mem)) xs) run kept sound fun _ held => { after with held }
  own alone := ⟨alone.1, (udpConfiguredForm_has.above _).trans (by rw [alone.2]; rfl)⟩
  untimed _ := rfl
  notDue _ _ due := due
  notDefers _ defers := defers

/-- Each call is one of UDP's user, or `Udp::refit`, which is an event of the run. -/
theorem RefitRel.calls (metas : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (now : U64) (call : RefitCall M P)
    (admits : (refitApi mem).admits s call) (rel : RefitRel mem c₀ c facts s log history) :
    (∃ asked : Qy, call = .inl asked ∧ (refitApi mem).call s now call = do
      let (x, next, out) ← Udp.call mem s now asked.1 asked.2
      ok (.inl (x, out), next)) ∨
    ∃ x next es, (refitApi mem).call s now call = ok (x, next) ∧
      RefitRel mem c₀ c facts next (log ++ es) (history ++ [.above (.call call), .up (.answer x)]) := by
  rcases call with asked | ⟨slot, queues⟩
  · exact .inl ⟨asked, rfl, rfl⟩
  · obtain ⟨settings, n, own, projects, q, tagged, length, sound, related⟩ := rel
    obtain ⟨o, reads⟩ := ReadAs.of_lawful metas payloads queues.rx queues.tx
    obtain ⟨done, next, ran, does⟩ := refit_returns rows s slot reads
    obtain ⟨sockets, refits, after⟩ := related.refit rows reads (admits slot queues rfl) does
    obtain ⟨run, kept⟩ := holds related
    have step : UdpConfiguredEvent.step facts c { res := q } (.refit slot.val ⟨o.rxm.length, o.rxp.length⟩ done)
      { res := withSockets q sockets } := ⟨sockets, refits, rfl⟩
    have run' := run.snoc step
    refine .inr ⟨.inr done, next, [.refit slot.val ⟨o.rxm.length, o.rxp.length⟩ done], by simp [refitApi, ran], ?_⟩
    refine .of (by simpa [or_imp, forall_and, KeepsSettings] using settings) ?_ ?_ run'
      (extend_kept kept ⟨_, run'⟩ rfl ?_ (.cons rfl .nil) .nil) sound fun _ held => after held
    · rw [← length, List.map_append, octetsNow, List.foldl_append, ← octetsNow]
      cases done <;> simp [octetsAfter]
    · constructor
      · rw [ups_append, List.filterMap_append, ← projects.ups]
        exact (List.append_nil _).symm
      · rw [downs_append, ← projects.downs]
        exact (List.append_nil _).symm
    · simp [tookAbove, udpRefitReading, queueSizeOf_eq reads, udpConfiguredForm, Rfc.ofSteps]

/-- New sockets, one after the other. -/
private theorem runs_grow (more : Nat) : Rfc.Runs (· = { res := q }) (UdpConfiguredEvent.step facts c) (.replicate more .grow)
    { res := withSockets q (q.udp.sockets ++ .replicate more { datagrams := 0, octets := 0 }) } := by
  induction more with
  | zero => exact .nil (by simp)
  | succ more before =>
    rw [List.replicate_succ']
    exact .snoc before (by simp [UdpConfiguredEvent.step, RunWithConfig.withSockets, Sockets.grow, List.replicate_succ'])

private theorem grown_length (start : Sockets) (run : List RetainedUdpEvent) (more : Nat) :
    (octetsNow start (run ++ .replicate more (.configured .grow))).length = (octetsNow start run).length + more := by
  induction more with
  | zero => simp
  | succ more before =>
    rw [List.replicate_succ', ← List.append_assoc, octetsNow, List.foldl_append, ← octetsNow]
    simp [octetsAfter, before, Nat.add_assoc]

/-- New sockets are events of the run that cross nothing. -/
theorem RefitRel.grown (rel : RefitRel mem c₀ c facts s log history)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {t : R} {added : List (Socket M P)}
    (grown : RowsGrown mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows t added)
    (bare : ∀ row ∈ added, UnboundRow mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst ⟨0#usize, 0#usize⟩ row) :
    RefitRel mem c₀ c facts { s with rows := t } (log ++ .replicate added.length .grow) history := by
  obtain ⟨settings, n, own, projects, q, tagged, length, sound, related⟩ := rel
  obtain ⟨run, kept⟩ := holds related
  have sizes := congrArg List.length (octets_of_run (runs_retained run))
  rw [List.length_map, length] at sizes
  obtain ⟨n', more, after⟩ := related.grown grown rows bare sizes
  have run' := runs_append run (runs_grow added.length)
  have kept' := extend_kept (xs := []) (es := .replicate added.length .grow) kept ⟨_, run'⟩
    (by simp [udpConfiguredForm, Rfc.ofSteps, tookBelow]) (by simp [udpConfiguredForm, Rfc.ofSteps, tookAbove])
    (by simp [udpConfiguredForm, Rfc.ofSteps, ups]) (by simp [udpConfiguredForm, Rfc.ofSteps, downs])
  rw [List.append_nil] at kept'
  refine .of ?_ ?_ projects run' kept' sound fun _ held => after held
  · simp only [List.mem_append, List.mem_replicate]
    rintro event (old | ⟨_, rfl⟩)
    exacts [settings event old, trivial]
  · simpa [more, ← length] using grown_length ..

/-- What a related state says of the run. -/
theorem RefitRel.told (rel : RefitRel mem c₀ c facts s log history)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) :
    (∀ event ∈ log, KeepsSettings event) ∧
      ∃ q, Rfc.Runs (udpConfiguredInit facts) (UdpConfiguredEvent.step facts c) log q ∧ Tied mem s.rows q.res.udp ∧
        q.res.udp.sockets.map (·.octets) = octetsNow facts.sockets (log.map .configured) ∧
        ∀ slot socket, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows slot = ok (some socket) →
          txInv mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst socket.tx := by
  obtain ⟨settings, _, _, _, _, _, _, _, related⟩ := rel
  have run := (holds related).1
  exact ⟨settings, _, run, related.tied rows, octets_of_run (runs_retained run),
    fun _ _ => related.sim.send_queues rows⟩

end UdpLayerTop
