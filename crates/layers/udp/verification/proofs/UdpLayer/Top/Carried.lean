import UdpLayer.Effect.Refused
import UdpLayer.Inv.Carries
import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Step.Wake
import UdpLayer.Top.ResolutionArrive
import UdpLayer.Top.ResolutionBind
import UdpLayer.Top.ResolutionClose
import UdpLayer.Top.ResolutionEmit
import UdpLayer.Top.ResolutionProgress
import UdpLayer.Top.ResolutionPull
import UdpLayer.Top.ResolutionSend

/-! # The UDP layer in every form that carries it

`udp_meets_rfc_carried`: in a form that has UDP's own steps (`Carries`), the layer meets `rfc/udp` in the call form.
What the form's calls do beside those of UDP's user is a premise. `udp_meets_rfc` and `udp_meets_rfc_refits` are its
uses. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim UdpQueue
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts}

local notation "UdpTakes" => Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple mem

section Steps

variable {ledger : Ledger facts} {n : Usize} {s : Udp X M P R AD} {l h q tagged}

/-- A call of UDP's user keeps the relation. -/
theorem ResolutionCallRel.called (rel : ResolutionCallRel mem c ledger n s l h q tagged) (stable : q.ReportSlotSound)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (cfg : CfgOk c) (rules : LayerFactsOf c facts)
    (now : U64) (cmd : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8)) (out : Slice U8) :
    ∃ x next out' after es tagged', Udp.call mem s now cmd out = ok (x, next, out') ∧
      ResolutionCallRel mem c ledger n next (l ++ es) (h ++ [.above (.call (cmd, out)), .up (.answer (x, out'))])
        after tagged' ∧ after.ReportSlotSound := by
  cases cmd with
  | Bind req =>
    obtain ⟨x, next, after, es, run, kept, sound⟩ := rel.bind metaLaw rows cfg rules now req out
    exact ⟨x, next, out, after, es, tagged, run, kept, sound stable⟩
  | Close handle =>
    obtain ⟨x, next, after, es, run, kept, sound⟩ := rel.close rows now handle out
    exact ⟨x, next, out, after, es, tagged, run, kept, sound stable⟩
  | Send req =>
    obtain ⟨x, next, after, es, tagged', run, kept, sound⟩ := rel.send metaLaw payload rows cfg rules now req out
    exact ⟨x, next, out, after, es, tagged', run, kept, sound stable⟩
  | Receive handle =>
    obtain ⟨x, next, out', after, es, run, kept, sound⟩ := rel.receive rows now handle out
    exact ⟨x, next, out', after, es, tagged, run, kept, sound stable⟩
  | Query req =>
    obtain ⟨x, next, after, es, run, kept, sound⟩ := rel.query rows cfg rules.host now req out
    exact ⟨x, next, out, after, es, tagged, run, kept, sound stable⟩
  | PermitBootstrap handle =>
    obtain ⟨x, next, after, es, tagged', run, kept, sound⟩ := rel.permit_bootstrap metaLaw rows now handle out
    exact ⟨x, next, out, after, es, tagged', run, kept, sound stable⟩
  | EndBootstrap handle =>
    obtain ⟨x, next, after, es, run, kept, sound⟩ := rel.end_bootstrap rows now handle out
    exact ⟨x, next, out, after, es, tagged, run, kept, sound stable⟩

/-- `pull` keeps the relation. -/
theorem ResolutionCallRel.pulled (rel : ResolutionCallRel mem c ledger n s l h q tagged) (stable : q.ReportSlotSound)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sendFacts : facts.sendFacts = sendFactsOf c)
    (now : U64) :
    ∃ p next es after tagged', (UdpTakes).pull s now = ok (p, next) ∧
      ResolutionCallRel mem c ledger n next (l ++ es) (h ++ Calls.pulled p) after tagged' ∧ after.ReportSlotSound := by
  cases slot : s.send_error with
  | some report =>
    obtain ⟨next, es, after, tagged', native, kept, _, noDebt⟩ :=
      rel.pull_pending_ip_refusal metaLaw payload rows slot now
    refine ⟨_, next, _, after, tagged', native, kept, fun empty => noDebt ?_⟩
    cases occupied : next.send_error with
    | none => rfl
    | some reason => rw [kept.sim.errs, occupied] at empty; cases empty
  | none =>
    obtain ⟨p, next, native⟩ := pull_sim mem metaLaw payload rows rel.sim now facts sendFacts
    cases p with
    | Nothing =>
      exact ⟨.Nothing, next, [], q, tagged, native.returns, by
        simpa only [List.append_nil, Calls.pulled] using rel.pull_nothing metaLaw payload rows sendFacts now native.returns,
        stable⟩
    | Taken =>
      obtain ⟨_, _, proof⟩ := native.after
      exact (proof.not_taken rfl).elim
    | Up x =>
      have noDebt := stable (by rw [rel.sim.errs, slot])
      obtain ⟨es, after, tagged', kept, sound⟩ := rel.pull_unfit metaLaw payload rows sendFacts now slot noDebt native.returns
      exact ⟨.Up x, next, es, after, tagged', native.returns, kept, sound stable⟩

end Steps

variable {E B U W Q A : Type} {r : Rfc E B U W ToIp}
  {rd : Reading B U W ToIp (Took Bl Nr) (Told Ab A Nr) (Asked fictionet_core.layer.NoUnit Ur Q) (Item Rd Rf)}
  {event : ResolutionEvent Msg → E} {ask : Qy → Q} {told : An → A}
  {Rel : Udp X M P R AD → List E → List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Q A Nr) → Prop}

/-- The log of a related state can be finished at any time. -/
theorem Carries.recoverable (carries : Carries mem c facts r rd event ask told Rel)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sendFacts : facts.sendFacts = sendFactsOf c)
    {s log history} (related : Rel s log history) (t : Nat) : r.Recoverable log t := by
  obtain ⟨_, _, _, _, _, _, ⟨rel, _⟩, _, finished⟩ := carries.steps related
  obtain ⟨es, _, own, run, empty, errors⟩ := rel.settles rows sendFacts
  exact ⟨es.map event, List.forall_mem_map.2 fun e is => carries.own (own e is),
    fun e _ _ timed => (nomatch (carries.untimed e).symm.trans timed), finished es _ run empty errors⟩

/-- The layer meets `rfc/udp` in a form that carries it, when each call admitted is one of UDP's user or leads to a
related state. -/
theorem udp_meets_rfc_carried (carries : Carries mem c facts r rd event ask told Rel) {api : Api (Udp X M P R AD) Q A}
    (calls : ∀ {s log history} (now : U64) (q : Q), api.admits s q → Rel s log history →
      (∃ asked : Qy, q = ask asked ∧ api.call s now q = do
        let (x, next, out) ← Udp.call mem s now asked.1 asked.2
        ok (told (x, out), next)) ∨
      ∃ x next es, api.call s now q = ok (x, next) ∧
        Rel next (log ++ es) (history ++ [.above (.call q), .up (.answer x)]))
    (hM' : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP' : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows' : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (hcfg : CfgOk c) (hlf : LayerFactsOf c facts) :
    MeetsRfc UdpTakes api r rd Udp.maxLength udpBack (fun _ _ => True) Rel
      (arrivalEvidence := some udpArrivalEvidence) := by
  have hf_send := hlf.send_facts
  have timely (t : Nat) (es : List E) : r.At t es := fun e _ _ timed => nomatch (carries.untimed e).symm.trans timed
  have onTime {s log es history t t'} (after : Rel s (log ++ es) history) : OnTime r log es t t' :=
    fun _ => carries.recoverable hRows' hf_send after _
  refine
  { kept := carries.kept
    arrive := ?_
    call := ?_
    pull := ?_
    header := fun rq _ => nomatch rq
    want := fun _ rq _ => nomatch rq
    prepare := ?_
    unblocked := fun related => by
      obtain ⟨_, _, _, _, _, _, ⟨rel, stable⟩, goes, _⟩ := carries.steps related
      obtain ⟨s', run, kept⟩ := rel.unblocked hRows'
      exact ⟨s', run, by simpa using goes (es := []) (xs := []) (by simpa using kept) stable⟩
    wake := ?_
    progress := ?_ }
  · intro s l h now b related received
    obtain ⟨_, _, _, _, _, _, ⟨rel, stable⟩, goes, _⟩ := carries.steps related
    obtain ⟨a, next, after, es, native, notHeld, hands, arrived, sound⟩ :=
      rel.arrive hM' hP' hRows' hcfg hlf now b received
    have crossed : (answer a).map (crossedAs ask told) = answer a := by cases a <;> rfl
    have taken := goes arrived (sound stable)
    rw [List.map_cons, crossed] at taken
    have refused (why) := goes (by simpa only [List.append_assoc] using arrived.upper_refusal hRows' why) (sound stable)
    simp only [List.map_append, List.map_cons, crossed, List.map_nil, ← List.append_assoc] at refused
    exact ⟨a, next, native, hands, .inl ⟨es.map event, fun _ => taken, timely _ _, onTime taken,
      fun held => (notHeld held).elim, fun x _ why _ => ⟨next, _, UdpEffect.refused_eq mem next now why, refused why,
        timely _ _, onTime (refused why)⟩⟩⟩
  · intro s l h now q admitted related
    rcases calls now q admitted related with ⟨asked, rfl, call⟩ | ⟨x, next, es, call, after⟩
    · obtain ⟨_, _, _, _, _, _, ⟨rel, stable⟩, goes, _⟩ := carries.steps related
      obtain ⟨x, next, out, _, es, _, run, kept, sound⟩ := rel.called stable hM' hP' hRows' hcfg hlf now asked.1 asked.2
      have after := goes kept sound
      exact ⟨_, next, es.map event, by rw [call, run, bind_ok]; rfl, after, timely _ _, onTime after⟩
    · exact ⟨x, next, es, call, after, timely _ _, onTime after⟩
  · intro s l h now related
    obtain ⟨_, _, _, _, _, _, ⟨rel, stable⟩, goes, _⟩ := carries.steps related
    obtain ⟨p, next, es, _, _, native, kept, sound⟩ := rel.pulled stable hM' hP' hRows' hf_send now
    have crossed : (Calls.pulled p).map (crossedAs ask told) = Calls.pulled p := by cases p <;> rfl
    have after := goes kept sound
    rw [crossed] at after
    refine ⟨p, next, es.map event, native, after, timely _ _, onTime after, ?_⟩
    rintro x rfl why _
    have refused := goes (by simpa only [List.append_assoc] using kept.upper_refusal hRows' why) sound
    rw [List.map_append, ← List.append_assoc] at refused
    exact ⟨next, _, UdpEffect.refused_eq mem next now why, refused, timely _ _, onTime refused⟩
  · intro s l h now related
    obtain ⟨_, _, _, _, q, tagged, ⟨rel, stable⟩, goes, finished⟩ := carries.steps related
    obtain ⟨o, next, prepared, kept⟩ := rel.prepare hM' hP' hRows' now
    have ready := goes (es := []) (xs := []) (by simpa only [List.append_nil] using kept) stable
    simp only [List.map_nil, List.append_nil] at ready
    refine ⟨o, next, [], prepared.prepare, by rwa [List.append_nil], timely _ _, ?_, ?_⟩
    · intro header selected
      obtain ⟨length, chosen⟩ := prepared.ready header selected
      have noDebt := stable (by rw [kept.sim.errs, chosen.1])
      rw [List.append_nil]
      refine ⟨length, trivial, onTime (by rwa [List.append_nil]), ?_, ?_, ?_⟩
      · intro out capacity
        obtain ⟨next, written, _, es, _, run, count, committed, sound⟩ :=
          kept.emit hM' hP' hRows' chosen noDebt now out capacity hf_send
        have after := goes committed (sound stable)
        exact ⟨next, written, es.map event, run, count, after, timely _ _, onTime after⟩
      · intro reason
        obtain ⟨next, _, es, _, run, committed, sound⟩ := kept.unsent hM' hP' hRows' chosen noDebt now reason hf_send
        have after := goes committed (sound stable)
        exact ⟨next, es.map event, run, after, timely _ _, onTime after⟩
      · obtain ⟨next, run, deferred⟩ := kept.deferred hRows' now
        have after := goes (es := []) (by simpa only [List.append_nil] using deferred) stable
        exact ⟨next, [], run, DeferredThen.plain carries.notDefers after, timely _ _, onTime after⟩
    · intro nothing
      refine ⟨onTime (by rwa [List.append_nil]), ?_⟩
      rintro ⟨s', quiet⟩
      refine ⟨fun _ _ _ => carries.notDue _ _, ?_⟩
      intro w read maxWake _
      obtain ⟨_, errors, _⟩ := prepared.idle nothing s' quiet
      obtain ⟨actual, wake⟩ := wake_sim mem hRows' kept.sim
      have readWake := Library.ok_inj (wake.call.symm.trans read)
      have top : w = core.num.U64.MAX := UScalar.eq_of_val_eq (by
        rw [maxWake]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax])
      have empty : q.pending = [] :=
        List.map_eq_nil_iff.mp (kept.agrees.trans (wake.idle.2 (readWake.trans top)))
      exact finished [] q (.nil rfl) empty errors
  · intro s l h related
    obtain ⟨_, _, _, _, _, _, ⟨rel, _⟩, _⟩ := carries.steps related
    obtain ⟨w, wake⟩ := wake_sim mem hRows' rel.sim
    exact ⟨w, wake.call, fun _ t missing => (missing (carries.recoverable hRows' hf_send related t)).elim⟩
  · -- progress
    let burst (s : Udp X M P R AD) :=
      UdpLayerNoHangs.burst mem (readOr (mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows) 0#usize) s
    have hburst_eq : ∀ {s q ups n}, Sim mem c s q ups n → burst s = q.sending.length := fun hs => by
      simp only [burst, readOr_ok _ hs.count]
      exact UdpLayerNoHangs.burst_eq mem hRows' hs
    refine ⟨fun _ => 0, burst, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- pull = .Taken is impossible for UDP
      intro s l h now s' related hpull
      obtain ⟨_, _, _, _, _, _, ⟨rel, _⟩, _⟩ := carries.steps related
      obtain ⟨p, _, hres⟩ := pull_sim mem hM' hP' hRows' rel.sim now facts hf_send
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (hres.returns.symm.trans hpull))
      obtain ⟨_, _, hev⟩ := hres.after
      exact (hev.not_taken rfl).elim
    · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
    · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
    · -- prepare = none ∧ pull = Nothing ∧ wake ≠ U64.max ⇒ none waits any more at w = U64.max - 1
      intro s l h now s' s'' w related hprep hpull hwake hne hclk
      obtain ⟨_, n, _, _, q, _, ⟨rel, _⟩, -⟩ := carries.steps related
      obtain ⟨o, s1, first⟩ := prepare_sim mem hM' hP' hRows' rel.sim now
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hprep.symm.trans first.prepare))
      obtain ⟨free, -, all⟩ := first.idle rfl s'' hpull
      obtain ⟨w', woken⟩ := wake_sim mem hRows' first.sim
      obtain rfl := Library.ok_inj (hwake.symm.trans woken.call)
      have hwne : w ≠ core.num.U64.MAX := fun e => by
        apply hne; rw [e]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
      have late := woken.deferred all hwne
      have hwval := late.at_deferral
      have stamp : s'.deferred_at = now :=
        (first.deferred_at (first.send_error.symm.trans free)).resolve_left late.deferred
      have hlatest0 : ∀ xs, r.latest xs = 0 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons _ _ ih => simp [Rfc.latest, carries.untimed, ih]
      have hclk_eq : r.clock l now = now.val := by
        have h0 := hclk
        unfold Machines.Rfc.clock Machines.callTime at h0 ⊢
        rw [hlatest0 l] at h0 ⊢
        have hm : 2 ≤ U64.max := by simp [U64.max_eq]
        omega
      have hnow_lt : now.val < w.val := by
        rw [hclk_eq] at hclk
        have hm : 2 ≤ U64.max := by simp [U64.max_eq]
        omega
      refine ⟨by rw [hclk_eq]; exact hnow_lt, ?_⟩
      obtain ⟨o, s3, again⟩ := prepare_sim mem hM' hP' hRows' first.sim w
      refine ⟨o, s3, again.prepare, ?_⟩
      cases o with
      | some _ => exact Or.inl rfl
      | none =>
        obtain ⟨p, s4, second⟩ := pull_sim mem hM' hP' hRows' again.sim w facts hf_send
        cases p with
        | Up x => exact Or.inr (Or.inl ⟨x, s4, second.returns⟩)
        | Taken =>
          obtain ⟨_, _, step⟩ := second.after
          exact (step.not_taken rfl).elim
        | Nothing =>
          obtain ⟨-, -, all⟩ := again.idle rfl s4 second.returns
          have cleared : s3.deferred_at = core.num.U64.MAX := by
            have either := again.deferred_at free
            obtain ⟨mid, retried, is⟩ := again.kept
            rw [is] at either ⊢
            cases retried with
            | cleared => rfl
            | kept => exact either.resolve_right fun is => hnow_lt.ne (congrArg (·.val) (stamp.symm.trans is))
          exact (hwne (woken.idle.1 ((again.sim.none_queued hRows').2
            (again.sim.none_queued_of_all_wait cleared all)))).elim
    · -- emit strictly decreases burst
      intro s l h now hd s' out s'' out' related hprep hout hemit
      obtain ⟨_, _, _, _, _, _, ⟨rel, _⟩, _⟩ := carries.steps related
      obtain ⟨_, _, first⟩ := prepare_sim mem hM' hP' hRows' rel.sim now
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (first.prepare.symm.trans hprep))
      obtain ⟨_, _, sent⟩ := emit_sim mem hM' hP' hRows' first.sim (first.ready hd rfl).2 now out hout facts hf_send
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj (sent.returns.symm.trans hemit))
      obtain ⟨_, _, after⟩ := sent.after
      rw [hburst_eq after.sim, hburst_eq rel.sim]
      exact after.shrinks
    · -- unsent strictly decreases burst
      intro s l h now hd s' f s'' related hprep hunsent
      obtain ⟨_, _, _, _, _, _, ⟨rel, _⟩, _⟩ := carries.steps related
      obtain ⟨_, _, first⟩ := prepare_sim mem hM' hP' hRows' rel.sim now
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (first.prepare.symm.trans hprep))
      obtain ⟨_, refused⟩ := unsent_sim mem hM' hP' hRows' first.sim (first.ready hd rfl).2 now f facts hf_send
      obtain rfl := Library.ok_inj (refused.returns.symm.trans hunsent)
      obtain ⟨_, _, after⟩ := refused.after
      rw [hburst_eq after.sim, hburst_eq rel.sim]
      exact after.shrinks

end UdpLayerTop
