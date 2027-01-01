import TcpLayer.Top.Calls.PutOffOnlyKept
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Calls.SynGoesDown
import TcpLayer.Top.Join.MovedApart

/-! # What a SYN passes in the queue of replies was put off by the layers below

One step prepares a segment and writes it (`prepare_emits`). If that is a SYN of a connection, all the replies between its two
sockets that are in the queue then, and if it is a queued reply, all that was queued before those on its way, were
put off when the step began (`PutOffFrom`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopRowsInvPlus TcpLayerNoHangs

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {start prepared : Tcp M Bf Rn Rw Ow} {now : U64}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}

/-- What holds of each thing that `start` put off holds of a reset on the way of `reply`. -/
def PutOffFrom (mem : memory.Memory M Bf Rn Rw Ow) (start : Tcp M Bf Rn Rw Ow) (reply : QueuedReply) : Prop :=
  ∀ ⦃Q : Nat → Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop⦄, (∀ t, PutOffOnly mem t (Q t) start) →
    ∃ t first, Q t (some first) first.ends.network first.tos ∧
      reply.way.1 = TcpLayerTop.localAddrOf first.ends.network ∧ reply.way.2.1 = TcpLayerTop.remoteAddrOf first.ends.network ∧
      first.tos.val = 4 * reply.way.2.2

/-- Each SYN and each reply in `es` passes only what `start` put off. -/
def SynsPass (mem : memory.Memory M Bf Rn Rw Ow) (start : Tcp M Bf Rn Rw Ow) (log es : List TcpSettleEv) : Prop :=
  ∀ done e later, es = done ++ .base e :: later → SynPasses (PutOffFrom mem start) (project (log ++ done)) e

/-- Calls that hand nothing down keep it. -/
theorem SynsPass.quiet {mid s : Tcp M Bf Rn Rw Ow} {log es es' : List TcpSettleEv} {h xs : List LayerEvSettle}
    (passes : SynsPass mem start log es) (before : TcpRel mem laws config key cookieKey deviceMtu mid (log ++ es) h)
    (after : TcpRel mem laws config key cookieKey deviceMtu s (log ++ es ++ es') (h ++ xs)) (none_ : NoneDown xs) :
    SynsPass mem start log (es ++ es') := by
  have down := no_down_of_quiet_call before.1 after.1 none_
  obtain ⟨-, _, base, -⟩ := after
  obtain ⟨_, reads, -⟩ := base.witness
  rw [project_append] at reads
  have silent {W done e} (there : .base e ∈ es') : SynPasses W done e := by
    obtain ⟨_, _, split⟩ := List.append_of_mem (List.mem_flatMap.mpr ⟨_, there, List.mem_singleton_self e⟩ : e ∈ project es')
    exact SynPasses.of_noSyn (log := fun _ => done) (noSyn_of_down reads down) _ _ _ split
  intro done e later split
  obtain ⟨past, rfl, new⟩ | ⟨rest, was, new⟩ := List.append_eq_append_iff.mp split
  · exact silent (new ▸ List.mem_append_right _ List.mem_cons_self)
  · cases rest with
    | nil => exact silent ((show _ = es' from new) ▸ List.mem_cons_self)
    | cons => cases new; exact passes _ _ _ was

/-- A reset before the chosen one was put off, or waits behind one on its path that was. -/
private theorem put_off_on_path {s : Tcp M Bf Rn Rw Ow} {k : Nat} {owed : Owed} (early : k < (TcpEffect.chosenOwed s).val)
    (at_ : OwedNth mem s k owed) : ∃ first, PutOffReset mem s first ∧ pathOf first = pathOf owed := by
  induction k using Nat.strong_induction_on generalizing owed with
  | _ k before =>
    by_cases alone : ∀ earlier < k, ∀ other, OwedNth mem s earlier other → pathOf other ≠ pathOf owed
    · exact ⟨owed, ⟨k, early, at_, alone⟩, rfl⟩
    · push Not at alone
      obtain ⟨earlier, lt, other, there, same⟩ := alone
      exact (before earlier lt (lt.trans early) there).imp fun _ => And.imp_right (·.trans same)

/-- What `prepare` left before the chosen reply was put off when it began. -/
private theorem put_off_of_waits {settled settled' : Nat → Nat → Prop} {log log' : List (CallsEv Msg)} {h h' : List LayerEv}
    (rel : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled start log h)
    (after : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled' prepared log' h')
    (run : (tcpTakes mem).LayerInst.prepare start now = ok (some hd, prepared)) {reply : QueuedReply}
    (waits : WaitsBefore mem prepared reply) : PutOffFrom mem start reply := by
  intro Q put
  obtain ⟨places, read, k, early, -, _, at_, same⟩ := waits
  have on := TcpEffect.owed_bit_of_chosen (Nat.zero_lt_of_lt early)
  have next := (put prepared.deferred_at.val).prepare laws run
  obtain ⟨_, _, _, offers, -⟩ := prepare_offers rel.1.toRel after.1.toRel next.plain run
  have fresh := (offers.fresh (mask_of_owed on)).2
  obtain ⟨first, waited, path⟩ := put_off_on_path early ⟨places, read, at_⟩
  have holds := (next.reset on ⟨mask_of_owed on, rfl, fresh ▸ le_rfl⟩).2 first waited
  obtain ⟨network, tos⟩ := Prod.mk.inj path
  exact ⟨_, first, holds, network ▸ tos ▸ same.way⟩

/-- When `prepare` offers a connection's segment, each reply in the queue between its two sockets was put off. -/
private theorem pairWaits_of_prepare {settled : Nat → Nat → Prop} {log : List (CallsEv Msg)} {h : List LayerEv}
    (rel : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled start log h)
    (run : (tcpTakes mem).LayerInst.prepare start now = ok (some hd, prepared)) : PairWaits mem prepared := by
  intro _ _ _ _ _ offers slot four read inside at_ same
  cases Library.ok_inj (((owedLaw laws).as_ref _).symm.trans read)
  obtain ⟨_, -, rows, -⟩ := rel.1.witness
  exact waits_of_pair (laws := laws) ⟨rows.1.count_ok.imp fun _ => And.left, rel.1.clock_inv.owed_ring,
    rel.1.clock_inv.owed_cap_ok, rel.leads.free, rel.pairsOnce, fun _ _ _ _ late inside => absurd inside (not_lt.mpr late)⟩
    run offers inside at_ slot four same

private theorem SynsPass.of_base {log : List TcpSettleEv} {es : List (CallsEv Msg)}
    (each : EachAt (fun done => SynPasses (PutOffFrom mem start) (project log ++ done)) es) :
    SynsPass mem start log (es.map .base) := by
  intro _ _ _ split
  obtain ⟨done, _, rfl, rfl, last⟩ := List.map_eq_append_iff.mp split
  obtain ⟨_, _, rfl, same, -⟩ := List.map_eq_cons_iff.mp last
  cases same
  rw [project_append, project_map_base]
  exact each _ _ _ rfl

/-- A step of the base relation at `now`, on the clock. -/
private theorem step_timed {s s' : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {es : List (CallsEv Msg)}
    {h : List LayerEvSettle} {hBase xs : List LayerEv} (kept : Kept (tcpForm config key cookieKey deviceMtu)
        tcpReadingWithSettle log h)
    (before : OpenResolutionRelOf mem laws (config.after log) key cookieKey deviceMtu (SettledBefore log) s (project log) hBase)
    (after : OpenResolutionRelOf mem laws (config.after log) key cookieKey deviceMtu (SettledBefore log) s'
      (project log ++ es) (hBase ++ xs))
    (atTime : let form := openResolutionForm (config.after log) deviceMtu key cookieKey (SettledBefore log)
      form.At (form.clock (project log) now) es)
    (onTime : let form := openResolutionForm (config.after log) deviceMtu key cookieKey (SettledBefore log)
      OnTime form (project log) es (form.clock (project log) now) (form.clock (project log) now)) :
    let form := tcpForm config key cookieKey deviceMtu
    TcpRel mem laws config key cookieKey deviceMtu s' (log ++ es.map .base) (h ++ xs.map liftEv) ∧
      form.At (form.clock log now) (es.map .base) ∧ OnTime form log (es.map .base) (form.clock log now) (form.clock log now) := by
  refine ⟨step_base kept before after, ?_, ?_⟩ <;> rw [settle_clock_eq kept.allowed.2]
  · exact settle_at_map_base atTime
  · exact settle_onTime_of_base kept.allowed.2 onTime

/-- **`prepare` and then `emit`**: what the two log, with what a SYN or a reply among it passes in the queue. -/
theorem prepare_emits {log : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : TcpRel mem laws config key cookieKey deviceMtu start log h)
    (run : (tcpTakes mem).LayerInst.prepare start now = ok (some hd, prepared)) :
    let form := tcpForm config key cookieKey deviceMtu
    ∃ es, TcpRel mem laws config key cookieKey deviceMtu prepared (log ++ es) h ∧ form.At (form.clock log now) es ∧
      OnTime form log es (form.clock log now) (form.clock log now) ∧ ∀ out : Slice U8, out.length = hd.len.val →
        ∃ next out' es', (tcpTakes mem).LayerInst.emit prepared now out = ok (next, out') ∧ out'.length = hd.len.val ∧
          TcpRel mem laws config key cookieKey deviceMtu next (log ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
          form.At (form.clock (log ++ es) now) es' ∧
          OnTime form (log ++ es) es' (form.clock (log ++ es) now) (form.clock (log ++ es) now) ∧
          SynsPass mem start log (es ++ es') := by
  intro form
  obtain ⟨kept, hBase, base⟩ := rel
  obtain ⟨_, _, es, read, after, atTime, sends, -⟩ :=
    (tcp_meets_open_resolution (lasting_settledBefore log)).prepare now base
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (read.symm.trans run)
  obtain ⟨-, -, onTime, -⟩ := sends hd rfl
  obtain ⟨rel', atTime, onTime⟩ := step_timed (xs := []) kept base (by simpa only [List.append_nil] using after) atTime onTime
  rw [List.map_nil, List.append_nil] at rel'
  refine ⟨_, rel', atTime, onTime, fun out len => ?_⟩
  obtain ⟨next, out', es', emit, size, last, atTime, onTime, sent⟩ := base.emitted (lasting_settledBefore log) run after out len
  have names := settledBefore_append_base log es
  have logs : project (log ++ es.map .base) = project log ++ es := by rw [project_append, project_map_base]
  obtain ⟨_, reads, -⟩ := after.1.witness
  have passes : EachAt (fun done => SynPasses (PutOffFrom mem start) (project log ++ done)) (es ++ es') := by
    refine .append (.of_noSyn (noSyn_of_down reads (nothing_down base.1 after.1 rfl))) fun done e later split => ?_
    change SynPasses _ (project log ++ (es ++ done)) e
    rw [← List.append_assoc]
    exact (sent.passes (pairWaits_of_prepare base run) done e later split).imp fun _ _ _ _ => put_off_of_waits base after run
  rw [← logs, ← names, ← after_append_base config log es] at after last atTime onTime
  obtain ⟨last, atTime, onTime⟩ := step_timed rel'.1 after last atTime onTime
  exact ⟨next, out', _, emit, size, last, atTime, onTime, List.map_append ▸ .of_base passes⟩

end TcpTop
