import UdpLayer.Effect.Learned
import UdpLayer.Effect.Refit
import UdpLayer.Lemmas.Matched
import UdpLayer.Step.New
import UdpLayer.Top.AddressList
import UdpLayer.Top.Form.Refit
import UdpLayer.Top.Form.Sizes
import UdpLayer.Top.NewWas
import UdpLayer.Top.RowsGrownStands
import UdpLayer.Top.SetSizes
import UdpLayer.Top.SizesKept
import UdpLayer.Top.UnboundRowStands

/-! # The size of every queue, over whatever a stack does to UDP

`Served` is a run of UDP in a stack: the calls of a layer, `Udp::refit`, one more socket, new addresses and sizes of the
host, and what the stack does to a socket it holds, in any order. After each run every queue has the octets its socket
was last given (`sizes_in_force`). `octets_of_run` says that `rfc/udp` judges by the same numbers.

A stack sets the addresses at each bind and when its configuration changed, so between any two openings; the step stands
in the run like the others (`Step.configure`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines.Storage (RowsGrown)
open Machines Machines.Calls UdpEffect UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple

/-- The calls of UDP's user. -/
def userApi : Api (Udp X M P R AD) (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
    (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize fictionet_interface_datagrams.IcmpMessage) ×
      Slice U8) where
  call s now ask := do
    let (answer, s', out') ← Udp.call mem s now ask.1 ask.2
    ok ((answer, out'), s')

/-- What a stack does to a socket it holds: one call of `Socket` or of a queue, octets written into the send queue, or
the mark that no datagram waits. -/
inductive Edited (old : Socket M P) : Socket M P → Prop
  | close {new} (ran : Socket.close mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst old = ok new) : Edited old new
  | push {here there port entry data taken tx} (ran : Queue.push mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst old.tx here there port entry data = ok (taken, tx)) :
      Edited old { old with tx }
  | reserve {here there port entry len place tx} (ran : Queue.reserve mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst old.tx here there port entry len = ok (place, tx)) :
      Edited old { old with tx }
  | pop {rx} (ran : Queue.pop mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst old.rx = ok rx) :
      Edited old { old with rx }
  | write {octets octets' : Slice U8} {back} (ran : mem.coreconvertAsMutSelf_PayloadSliceU8Inst.as_mut old.tx.payload =
      ok (octets, back)) (same_ : octets'.length = octets.length) :
      Edited old { old with tx := { old.tx with payload := back octets' } }
  | settled : Edited old { old with waiting := 0#usize }

/-- One step of UDP in a stack, and its events that set the size of a queue or a setting of the host. -/
inductive Step : Udp X M P R AD → List UdpConfiguredEvent → Udp X M P R AD → Prop
  /-- A call of the layer, by its user or by the layers around it. -/
  | call {s s' now kind}
      (ran : OneCall (UdpTakes mem) (userApi mem) (fun _ _ => True) (fun _ _ => True) now s s' kind) : Step s [] s'
  | take {s s' datagram arrival} (ran : Udp.take mem s datagram = ok (arrival, s')) : Step s [] s'
  | bindAt {s s' slot request outcome} (ran : Udp.bind_at mem s slot request = ok (outcome, s')) : Step s [] s'
  | permit {s s' slot answer} (ran : Udp.permit_bootstrap mem s slot = ok (answer, s')) : Step s [] s'
  | endPermit {s s' slot} (ran : Udp.end_bootstrap mem s slot = ok s') : Step s [] s'
  | failed {s s' now hop}
      (ran : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now hop = ok s') :
      Step s [] s'
  | unblocked {s s'} (ran : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s') :
      Step s [] s'
  | learned {s s' lesson} (ran : Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned mem s = ok (lesson, s')) :
      Step s [] s'
  | socket {s : Udp X M P R AD} {slot old new back}
      (is : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows slot = ok (some old, back))
      (edited : Edited mem old new) : Step s [] { s with rows := back (some new) }
  /-- The addresses and sizes of the host, and then `Udp::check_sources`. -/
  | configure {s s' : Udp X M P R AD} (live : UdpLiveCfg) {addresses : AD}
      (reads : UdpEffect.ReadsAs mem.AddressListInst addresses live.addrs)
      (ran : (do
        let sized ← Udp.set_sizes mem { s with source4 := live.s4, source6 := live.s6, addresses } live.z4 live.z6
        Udp.check_sources mem sized) = ok s') : Step s [.configure live] s'
  /-- What the storage answers a request with: a table that reads the same, or one with new sockets after the others. -/
  | rows {s : Udp X M P R AD} {rows added}
      (more : RowsGrown mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows rows added)
      (bare : ∀ row ∈ added, UnboundRow mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst ⟨0#usize, 0#usize⟩ row) :
      Step s (.replicate added.length .grow) { s with rows }
  | refit {s s' slot queues done} (matched : Matched mem queues) (ran : Udp.refit mem s slot queues = ok (done, s')) :
      Step s [.refit slot.val (octetsOf mem queues) done] s'

/-- No queue has another size after `event`. -/
def KeepsSizes (event : RetainedUdpEvent) : Prop := ∀ octets, octetsAfter octets event = octets

/-- The runs of UDP in a stack from `start`, each with its events. A step may have others beside its own, such as a
datagram taken or sent. -/
inductive Served (start : Udp X M P R AD) : Udp X M P R AD → List RetainedUdpEvent → Prop
  | start : Served start start []
  | step {s s' run events others} (before : Served start s run) (here : Step mem s events s')
      (kept : ∀ other ∈ others, KeepsSizes other) : Served start s' (run ++ events.map .configured ++ others)

/-- Both queues of the socket in each place of `rows` have the octets of the list, and there is no other socket. -/
structure Sized (rows : R) (octets : List Nat) : Prop where
  socket : ∀ {i : Usize} {socket}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some socket) →
    ∀ queue ∈ [socket.rx, socket.tx], ∃ list,
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref queue.payload = ok list ∧ octets[i.val]? = some list.length
  none : ∀ {i : Usize}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok none → octets[i.val]? = none

section Kept

variable {mem} {s s' : Udp X M P R AD} {octets : List Nat}
  (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
  (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
  (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)

include metas payloads in
private theorem Edited.sizes {old new : Socket M P} (edited : Edited mem old new) : SameMemory mem old new := by
  cases edited with
  | close ran => cases Library.ok_inj ((close_eq _ _ _ _ _).symm.trans ran); exact { rx := ⟨.refl _, .refl _⟩ }
  | push ran => exact { tx := push_sizes metas payloads _ ran }
  | reserve ran => exact { tx := reserve_sizes metas payloads _ ran }
  | pop ran => exact { rx := pop_sizes _ ran }
  | write ran same_ => exact { tx := ⟨.refl _, gives_as_mut payloads _ _ ran _ same_⟩ }
  | settled => exact {}

include metas payloads rows in
private theorem one_call_sizes {now kind}
    (ran : OneCall (UdpTakes mem) (userApi mem) (fun _ _ => True) (fun _ _ => True) now s s' kind) :
    SizesKept mem s.rows s'.rows := by
  have prepared {header s'} (ran : (UdpTakes mem).LayerInst.prepare s now = ok (header, s')) : UdpAged mem s s' :=
    (prepare_aged rows ran).1
  cases ran with
  | arrive ran => exact (arrive_aged rows ran).sizes metas payloads
  | refused ran _ refused | pulledRefused ran _ refused =>
    cases Library.ok_inj ((refused_eq mem _ _ _).symm.trans refused)
    first | exact (arrive_aged rows ran).sizes metas payloads | exact (pull_aged rows ran).1.sizes metas payloads
  | release ran released =>
    cases Library.ok_inj ((release_eq mem _ _ _).symm.trans released)
    exact (arrive_aged rows ran).sizes metas payloads
  | heldRefused _ held => cases Library.ok_inj ((held_eq mem _).symm.trans held)
  | call _ ran =>
    obtain ⟨_, called, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact call_sizes metas payloads rows called
  | pull ran => exact (pull_aged rows ran).1.sizes metas payloads
  | @want _ request => cases request
  | prepare ran => exact (prepared ran).sizes metas payloads
  | emit ran _ emitted => exact ((prepared ran).trans (emit_aged (now := now) rows emitted)).sizes metas payloads
  | unsent ran refused => exact ((prepared ran).rows.trans (unsent_rows_aged (now := now) rows refused)).sizes metas payloads
  | deferred ran put => exact ((prepared ran).trans (deferred_aged rows put)).sizes metas payloads
  | @wrap _ _ request => cases request

/-- Both queues of `socket` have `octets`. -/
private def HasMemory (mem : memory.Memory X M P R AD) (socket : Socket M P) (octets : Nat) : Prop :=
  ∀ queue ∈ [socket.rx, socket.tx], HasOctets mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst queue octets

private theorem HasMemory.of_socket {socket : Socket M P} {memory : Udp.Host.SocketMemory}
    (is : SocketIs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst socket memory) :
    HasMemory mem socket memory.octets := by simpa [HasMemory] using ⟨is.rx, is.tx⟩

private theorem HasMemory.kept {old new : Socket M P} {octets : Nat} (same_ : SameMemory mem old new)
    (has : HasMemory mem old octets) : HasMemory mem new octets := by
  simp only [HasMemory, List.forall_mem_cons] at has ⊢
  exact ⟨has.1.same_ same_.rx, has.2.1.same_ same_.tx, has.2.2⟩

/-- There is a socket for each size, whose queues have it. -/
private structure InForce (mem : memory.Memory X M P R AD) (table : R) (octets : List Nat) : Prop where
  rows : RowsAre mem (HasMemory mem) table octets
  count : ∃ n, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count table = ok n ∧ octets.length = n.val

include rows in
private theorem InForce.kept {table after : R} (now_ : InForce mem table octets) (kept : SizesKept mem table after) :
    InForce mem after octets where
  rows := now_.rows.each (rows_ok rows) kept .kept
  count := have ⟨n, count, length⟩ := now_.count; ⟨n, kept.count.trans count, length⟩

private theorem octets_grown (octets : List Nat) (more : Nat) :
    ((List.replicate more UdpConfiguredEvent.grow).map .configured).foldl octetsAfter octets =
      octets ++ .replicate more 0 := by
  induction more generalizing octets with
  | zero => simp
  | succ more ih =>
    rw [List.map_replicate] at ih ⊢
    simp [List.replicate_succ, octetsAfter, ih]

include rows in
private theorem Step.sizes
    (metas : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst) (now_ : InForce mem s.rows octets) {events} (step : Step mem s events s') :
    InForce mem s'.rows ((events.map .configured).foldl octetsAfter octets) := by
  have view := ReadAs.of_lawful metas payloads
  replace metas := Lawful.of_chain metas
  replace payloads := Lawful.of_chain payloads
  cases step with
  | call ran => exact now_.kept rows (one_call_sizes metas payloads rows ran)
  | take ran => exact now_.kept rows ((take_aged rows ((take_effect mem _ _ _).mp ran)).sizes metas payloads)
  | bindAt ran => exact now_.kept rows (bind_at_sizes metas payloads rows ran)
  | permit ran => exact now_.kept rows (permit_bootstrap_sizes metas rows ran)
  | endPermit ran => exact now_.kept rows (end_bootstrap_sizes rows ran)
  | failed ran => exact now_.kept rows ((failed_v6_aged rows ran).sizes metas payloads)
  | unblocked ran => exact now_.kept rows ((unblocked_aged rows ran).sizes metas payloads)
  | learned ran => cases Library.ok_inj ((learned_eq mem _).symm.trans ran); exact now_
  | socket is edited => exact now_.kept rows (.write (rows_ok rows) .refl is (.some (edited.sizes metas payloads)))
  | configure live _ ran =>
    obtain ⟨_, sized, ran⟩ := Library.bind_ok_inv ran
    obtain rfl := Library.ok_inj sized
    have kept := (check_sources_aged rows ran).sizes metas payloads
    exact now_.kept rows kept
  | rows more bare =>
    obtain ⟨n, count, length⟩ := now_.count
    obtain ⟨n', count', size, _⟩ := more n count
    rw [octets_grown]
    exact ⟨now_.rows.grown more count length fun row new => .of_socket (bare row new).socketIs, n', count', by simp [length, size]⟩
  | @refit _ slot queues _ matched ran =>
    obtain ⟨o, reads⟩ := view queues.rx queues.tx
    obtain ⟨_, _, returns, refitted⟩ := refit_returns (rows_ok rows) s slot reads
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (returns.symm.trans ran)
    cases refitted with
    | unfit | absent => exact now_
    | busy _ _ write => exact now_.kept rows (.write (rows_ok rows) .refl write (.some (.refl _)))
    | @done old _ fit read write port =>
      obtain ⟨n, count, length⟩ := now_.count
      have wrote := (rows_ok rows).law.write _ _ _ _ write (UdpLayerSim.refitted old queues)
      refine ⟨?_, n, wrote.count.trans count, by simpa [octetsAfter] using length⟩
      have is := now_.rows.replaced read wrote.rows (change := fun _ => o.rxp.length)
        fun _ => .of_socket (SocketIs.of_fit (sock := UdpLayerSim.refitted old queues) reads.cleared fit port)
      simpa [octetsAfter, octetsOf_eq reads, List.set_eq_modify] using is

end Kept

/-- **After every run the queues of each socket have the octets it was last given**: by the last `Udp::refit` that was
done, or those it came with, which are none for a socket made in the run. -/
theorem sizes_in_force
    (metas : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {config : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {s₀ s : Udp X M P R AD}
    (start : Udp.new mem config host arenas = ok (some s₀)) {run : List RetainedUdpEvent}
    (served : Served mem s₀ s run) : Sized mem s.rows (octetsNow (socketsMade mem arenas.rows) run) := by
  suffices now_ : InForce mem s.rows (octetsNow (socketsMade mem arenas.rows) run) by
    refine ⟨fun read queue among => ?_, now_.rows.none⟩
    obtain ⟨_, at_, has⟩ := now_.rows.socket read
    obtain ⟨_, list, _, octets, rfl, _⟩ := has queue among
    exact ⟨list, octets, at_⟩
  induction served with
  | start =>
    obtain ⟨_, _, _, takes, _⟩ := new_start mem start
    obtain ⟨n, _, sim, _⟩ := new_sim mem (rows_ok rows) config host arenas s₀ takes.mode start
    obtain ⟨_, had, has, _⟩ := udp_new_closes rows start
    refine ⟨⟨fun read => ?_, fun read => ?_⟩, _, has, by simp [octetsNow, socketsMade_length had]⟩
    · obtain ⟨memory, at_, is⟩ := sim.sockets.socket read
      exact ⟨memory.octets, by simp [octetsNow, at_], .of_socket is⟩
    · simp [octetsNow, sim.sockets.none read]
  | @step _ _ run events others _ here kept before =>
    have others_ (octets : List Nat) : others.foldl octetsAfter octets = octets := by
      induction others with
      | nil => rfl
      | cons other others ih => simp_all [KeepsSizes]
    simpa only [octetsNow, List.foldl_append, others_] using here.sizes rows metas payloads before

/-- An opening that makes a place gives it the octets asked for. -/
theorem size_of_new_place {start : Udp.Host.Sockets} {run : List RetainedUdpEvent} {asked : Nat} :
    let slot := (octetsNow start run).length
    (octetsNow start (run ++ [.configured .grow, .configured (.refit slot asked true)]))[slot]? = some asked := by
  simp [octetsNow, octetsAfter]

end UdpLayerTop
