import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.EcnHeldOfHold
import StackProofs.Top.Accept.StoppedLate
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.SynLastFrame
import TcpLayer.Top.Calls.SynRetry
import TcpLayer.Top.Calls.UnheardOver

/-! # Retransmission at rest after a SYN went -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {clock last : Int} {d : Dial}

/-- The last recorded SYN has not been withheld. -/
def LastSynSent (s : Settings) (r : Records) (d : Dial) : Prop :=
  ConnectionNow codeOffsets s r d.nm fun _ log =>
    ∃ x, (recordedSyns log).getLast? = some x ∧ ¬ Withheld (tcpNameId d.nm) d.toFlow.pair x r.tcpLog

/-- TCP's offered retry remains put off by the lower layer and is recorded at TCP's current clock. -/
def SynRetryDeferred (state : p.State) (m : PublicModel p) (r : Records) (d : Dial) : Prop :=
  TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId d.nm) ∧
    CallsEv.deferred state.sockets.tcp.host.clock.val (tcpNameId d.nm) ∈ project r.tcpLog

open Classical in
private theorem last_syn_fits (stood : Stood codeOffsets s n state m g r)
    (went : (synTimes s r g d).max? = some last) : last ≤ 9223372036854775807 := by
  obtain ⟨now, _, known⟩ := stood.with_.program.now
  have most : g.now ≤ 9223372036854775807 := known ▸ by scalar_tac
  rcases List.mem_append.mp (List.max?_eq_some_iff.mp went).1 with framed | inside
  · obtain ⟨frame, among, rfl⟩ := List.mem_map.mp framed
    exact (stood.frameClocks.before frame (List.mem_of_mem_drop (List.mem_filter.mp among).1)).trans most
  · obtain ⟨ms, among, rfl⟩ := List.mem_map.mp inside
    simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_singleton, List.mem_filterMap,
        List.mem_filter] at among
    obtain ⟨ms, ⟨event, ⟨among, -⟩, time⟩, rfl⟩ := among
    have old := (IpLayerTop.le_latest_of_mem (ipRules s) ms r.ipLog ⟨event, among, time⟩).trans stood.with_.ipTimes.latest
    unfold msOf at old
    omega

/-- The last sent SYN is still timed, unless R2 stopped the dial or TCP has a deferral. -/
theorem again_due_sent (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (dialled : d ∈ g.dials) (quiet : g.got.length = d.got) (outside : Outside s r d) (runs : ¬ Over codeOffsets s r d.nm)
    (went : (synTimes s r g d).max? = some last) (sent : LastSynSent s r d) :
    BackedOff codeOffsets s r clock (max last 0) d ∨
      NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d ∨
      SynRetryDeferred state m r d := by
  obtain ⟨cs, c, log, named, reads, now, took, x, last_, notHeld⟩ := sent
  have current {P : Inc fictionet_interface_datagrams.IcmpMessage →
      List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage) → Prop} (holds : P c log) :
      ConnectionNow codeOffsets s r d.nm P := ⟨cs, c, log, named, reads, now, took, holds⟩
  have live := Bool.eq_false_iff.mpr (fun ended => runs (current ended))
  obtain ⟨_, le, ms⟩ := last_recorded_syn stood dialled went (current last_) notHeld
  have byWire : x.t ≤ msOf last := ms ▸ msOf_mono le
  have unheard : ∀ e ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Heard e.ev := by
    have few := stood.with_.heard d dialled outside
    simpa using List.countP_eq_zero.mp (show (recordOf r (tcpNameId d.nm)).countP (TcpTop.Heard ·.ev) = 0 by omega)
  have ⟨named', reads', now'⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
  have count := List.mem_filter.mp (List.mem_of_getLast? last_)
  have someSyn : ourSyns (proj (entries log)) ≠ [] := List.ne_nil_of_mem
    (List.mem_filter.mpr ⟨List.mem_map_of_mem count.1, count.2⟩ : x.seg ∈ ourSyns (proj (entries log)))
  have ⟨member, same⟩ := TcpTop.open_now reads named now
  obtain ⟨_, at_⟩ := List.mem_iff_getElem?.mp member
  have noInput := TcpTop.proto_unheard reads named unheard at_
  have young : (sndState c.agreed (proj (entries log))).synAcked = false := by
    rw [same]
    exact (TcpTop.window_of_unheard (a := c.agreed) noInput).2.2.1
  have silent : ∀ y info, .received y info ∉ entries log := by
    intro y info inside
    rw [same] at inside
    obtain ⟨e, here, is⟩ := TcpTop.entry_of_unheard reads named unheard at_ inside
    exact unheard e here (is ▸ trivial)
  have dated : ∀ e ∈ entries log, TcpTop.StartsWait e → msOf d.now ≤ e.time := by
    intro e inside begins
    rw [same] at inside
    obtain ⟨event, here, is⟩ := TcpTop.entry_of_unheard reads named unheard at_ inside
    exact stood.timed d dialled event here e is begins
  obtain ⟨w, run, later⟩ := rest.tcp_wake_past stood.with_.reached stood.with_.table.ready
  rcases TcpTop.syn_retry_before_wake stood.with_.reached.tcp.1 run
      (stood.tcp_form_clock rest).1 later reads' named' now' live young someSyn
      (option := codeOffsets.option) (fun _ _ => rfl) (fun y ys got => (took y ys got).2) with
    ⟨front, tx, more, tail, split, syn, lastTx, quiet, early, _, elapsed⟩ | ⟨put, deferred⟩ | ⟨y, _, first, stopped⟩
  · have shape : ShapeOk (entries log) := by
      rw [same]
      obtain ⟨_, _, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 c member
      exact trace.1
    have tailShape : ShapeOk tail := by
      intro e inside
      apply shape
      rw [split]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ inside)
    have sameTx := Option.some.inj ((recordedSyns_last split syn tailShape lastTx).symm.trans last_)
    subst x
    have elapsed := elapsed (msOf d.now) dated silent
    have byWire : (tx.t : Rat) ≤ (msOf last : Rat) := by exact_mod_cast byWire
    have earlyMs : (msOf clock : Rat) + msOf d.now < 2 * (msOf last : Rat) + 1000 := by linarith
    have earlyNat : msOf clock + msOf d.now < 2 * msOf last + 1000 := by exact_mod_cast earlyMs
    have length : 0 < tx.seg.segLen := by
      simp [Segment.segLen, show tx.seg.header.flags.syn = true by simpa [Segment.isSyn] using syn]
    refine .inl ⟨syn_elapsed_micros (last_syn_fits stood went) earlyNat, current ⟨tx, more, ?_,
      front, tail, split, length, quiet, ?_⟩⟩
    · simpa [Segment.isSyn] using syn
    · rw [wholeRto_eq]; linarith
  · refine .inr (.inr ⟨put, ?_⟩)
    simpa only [TcpTop.latest_eq_host_clock stood.with_.reached.tcp.1, stood.with_.records.tcpLog] using deferred
  · exact .inr (.inl (.stopped ⟨stopped_late stood dialled (current ⟨y, stopped⟩),
      current ⟨y, first, stopped⟩⟩))

#print axioms again_due_sent

end StackAccept
