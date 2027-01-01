import IpLayer.Step.PathReport
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.Settings.CallsAt

/-! # A router on the path says what size it takes (`Ip::path_too_big`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerId4 IpLayerAcceptance.Runs IpLayerPathReport
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st : IpEvolvedState}

/-- **The path MTUs age, and the report is taken** (RFC 1191, RFC 8201). Nothing is owed for it. -/
theorem CallsAt.path_too_big (here : CallsAt mem c₀ limits h k s st) (now : U64) (told : fictionet_interface_datagrams.TooBig) :
    ∃ s' keep4 keep6 q i', let st' := { st with q }
      Ip.path_too_big mem s now told = ok s' ∧
      ReasonedRun c₀ st k.ids [.evolved (.normal (.age (st.clock now) keep4 keep6)),
        .evolved (.normal (.pathTooBig (st.clock now) (RfcFormIpReading.ipReportOf told)))] st' i' ∧
      CallsAt mem c₀ limits h { k with ids := i', offered := none } s' st' ∧
      q.aged = st.clock now ∧ q.paths.routes = st.q.paths.routes ∧ q.six = st.q.six ∧ q.reasm = st.q.reasm ∧
      q.owed = st.q.owed := by
  obtain ⟨eff, _, tick⟩ := host_tick_val mem s.host now
  obtain ⟨ticked, rfl, value⟩ := here.at_.ticked tick.run
  obtain ⟨keep4, keep6, q1, aging, old, same⟩ := ticked.age ticked.inv.agedLe le_rfl
  obtain ⟨s', q, run, reported, learned⟩ := path_reported (t := told) tick.run rfl old.inv (by rw [same])
  have rules : q = { st.q with pmtu4 := q.pmtu4, paths := { st.q.paths with paths := q.paths.paths }, aged := eff.val } :=
    learned.rules.trans (by rw [same])
  have aged : q.aged = eff.val := congrArg (·.aged) rules
  have clock : st.clock now = eff.val := by rw [IpEvolvedState.clock, here.aged, value]
  have tells : s'.host.now = eff := congrArg (·.host.now) learned.native
  have counters : s'.host.ident4 = s.host.ident4 := congrArg (·.host.ident4) learned.native
  have later : s.host.now.val ≤ s'.host.now.val := by rw [tells, value]; exact Nat.le_max_right ..
  have waits : waitOf s' = k.wait := (congrArg waitOf learned.native).trans here.wait.symm
  have fit := IpEffect.path_too_big_fit (mem := mem) run
  have read := fit.settled.groupsRead
  have moved := here.moved (learned.at_ old) (due := st.due) (redirect := k.redirect)
    (by rw [show s'.host.reports = s.host.reports from congrArg (·.2.2.2.2.2) read]; exact fit) (here.reports.kept read)
    (congrArg (·.six) rules) (aged.trans (congrArg UScalar.val tells.symm))
    (aged ▸ ticked.inv.agedLe)
    ((congrArg (redirOf ·.host) learned.native).trans here.redirect)
  refine ⟨s', keep4, keep6, q, _, run, ?_, waits ▸ moved, aged.trans clock.symm,
    congrArg (·.paths.routes) rules, congrArg (·.six) rules, congrArg (·.reasm) rules, congrArg (·.owed) rules⟩
  have ages : ReasonedRun c₀ st (hostIds s.host) [.evolved (.normal (.age eff.val keep4 keep6))] { st with q := q1 }
      (hostIds s.host) :=
    .one ⟨⟨IpEvolvedStep.normal (by not_sets_host) q1 id aging, IpEvolvedEv.noEnd4 rfl⟩, trivial,
      .of_no_more (by rw [same])⟩ (.still rfl)
  have takes : Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1
      (.pathTooBig eff.val (RfcFormIpReading.ipReportOf told)) q := by rw [old.host]; exact reported
  rw [clock, ← here.ids]
  exact (ages.snoc (ev := .evolved (.normal (.pathTooBig eff.val (RfcFormIpReading.ipReportOf told)))) (st' := { st with q })
    ⟨⟨IpEvolvedStep.normal (by not_sets_host) q id takes, IpEvolvedEv.noEnd4 rfl⟩, trivial,
      .of_no_more (by rw [show q.owed = q1.owed from congrArg (·.owed) learned.rules])⟩ (.still rfl)).idle
    (hostIds_idle counters later)

end IpLayerTop
