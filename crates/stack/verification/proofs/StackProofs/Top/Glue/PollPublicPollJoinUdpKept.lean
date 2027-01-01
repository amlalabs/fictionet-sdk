import StackProofs.Top.Glue.PollPublicPollJoinSince
import StackProofs.Top.Glue.PollPublicPollJoinState
import StackProofs.Top.Glue.PollPublicPollJoinTurnUnit
import StackProofs.Top.Glue.PollNetTraceBootstrapHolding
import StackProofs.Top.Glue.PollPublicPollJoinUdpPrepare
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressQuiet
import UdpLayer.Top.RowsOk

/-! # What a step keeps of UDP's history

UDP goes on from a model by some history. Here something more is said of the history chosen: of
the ends it added. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- UDP on its history since `m`, where `keep` holds of the ends added. -/
def UdpKept (m : PublicModel p) (u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr)
    (h : List PublicUdpHistoryItem) (keep : List (Nat × UdpOutcome) → Prop) : Prop :=
  ∃ next log accepted ends owing q tagged, PublicUdpAt m u h next log accepted ends owing q tagged ∧ keep ends

theorem kept_of_on {m : PublicModel p} {u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
    {h : List PublicUdpHistoryItem} (on : PublicUdpOn m u h) : UdpKept m u h fun _ => True := by
  obtain ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := on
  exact ⟨next, log, accepted, ends, owing, q, tagged, at_, trivial⟩

theorem UdpKept.imp {m : PublicModel p} {u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
    {h : List PublicUdpHistoryItem} {keep more : List (Nat × UdpOutcome) → Prop}
    (kept : UdpKept m u h keep) (so : ∀ ends, keep ends → more ends) : UdpKept m u h more := by
  obtain ⟨next, log, accepted, ends, owing, q, tagged, at_, holds⟩ := kept
  exact ⟨next, log, accepted, ends, owing, q, tagged, at_, so _ holds⟩

/-- The state of UDP between public calls, in the form a step of a poll reads. -/
theorem PublicReached.udpCarried {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    ∃ owing, UdpCarried p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts m.udpRows
      state.sockets.udp.udp m.udp m.accepted m.ended owing := by
  obtain ⟨owing, ledger, owes, told⟩ := reached.udp.ledger
  exact ⟨owing, ledger, owes, told, reached.udp.carrier.rows.1, reached.udp.aligned⟩

/-- A row that holds the permission after `prepare` held it before. -/
private theorem UdpHolds.before_prepare {UM U P Rows Addr : Type} {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    (storage : StackEffect.StorageSliceVec.UdpStorageLaws mem) {u ready : fictionet_layer_udp.Udp UM U P Rows Addr} {n i : Usize} {port : U16}
    {tick : U64} {answer : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (run : udpPrepare mem u tick = ok (answer, ready)) (holds : UdpHolds mem ready port i) : UdpHolds mem u port i := by
  obtain ⟨row, read, port_, boot⟩ := holds
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨_, after, rows⟩ := udp_prepare_kept laws count run
  obtain ⟨none_, some_⟩ := rows i (laws.inside after read)
  obtain ⟨o, _, was, _⟩ := storage.rows.1 u.rows i
  cases o with
  | none => cases Library.ok_inj ((none_ was).symm.trans read)
  | some old =>
    obtain ⟨_, now⟩ := some_ old was
    obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans read))
    exact ⟨old, was, port_, boot⟩

/-- UDP after the step that sent `asked`: the history that went on has one new end, the number of that
SEND. If it goes from 0.0.0.0, it had its permission when the step started. -/
theorem permitted_kept {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    {asked : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {ready sent : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr} {tick : U64}
    (run : udpPrepare p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp tick = ok (some asked, ready))
    {lent wire : Slice U8} (size : lent.length = asked.len.val)
    (wrote : udpEmit p.udp.fictionet_layer_udpmemoryMemoryInst ready tick lent = ok (sent, wire)) :
    UdpKept m sent [.down (.unit asked.requested wire.val)] fun ends =>
      ∃ id, ends = [(id, .sent wire.val)] ∧
        (asked.requested.initializing = true → UdpGoes p state.sockets m.accepted id) := by
  obtain ⟨_, carried⟩ := at_.udpCarried
  obtain ⟨_, _, st, _⟩ := carried.state
  obtain ⟨_, _, ran, after, answered⟩ := carried.prepare p.storage.udpLayer tick
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  obtain ⟨_, _, id, emitted, _, ⟨next, ordinary, log, accepted, owing, grew, logged, quiet, crosses, read, left,
      kept, noCall⟩, goes⟩ :=
    after.emit p.storage.udpLayer m.base.udpLayer.send_facts (answered _ rfl) tick size
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (emitted.symm.trans wrote)
  obtain ⟨q, tagged, state_, aligned⟩ := left.state
  refine ⟨next, log, accepted, _, owing, q, tagged, ⟨⟨ordinary, grew⟩, logged, quiet,
    crosses (l := []) (List.append_nil _) .nil, left.ledger, left.told, left.owes, read, left.logged, state_, aligned, kept,
      fun item here => noCall item here _⟩,
    id, rfl, fun acquires => ?_⟩
  obtain ⟨entry, t, there, queued, check, i, holds⟩ := goes acquires
  exact ⟨entry, t, there, queued, check, i, holds.before_prepare p.storage.udpLayer st.body.count run⟩

/-- After a `prepare` that answered, `emit` writes the same into every room of that length. -/
theorem PublicPollAt.udp_emits_alike {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    {asked : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {ready left₁ left₂ : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr} {tick : U64}
    (run : udpPrepare p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp tick = ok (some asked, ready))
    {lent₁ lent₂ wire₁ wire₂ : Slice U8} (size₁ : lent₁.length = asked.len.val) (size₂ : lent₂.length = asked.len.val)
    (one : udpEmit p.udp.fictionet_layer_udpmemoryMemoryInst ready tick lent₁ = ok (left₁, wire₁))
    (two : udpEmit p.udp.fictionet_layer_udpmemoryMemoryInst ready tick lent₂ = ok (left₂, wire₂)) : wire₁.val = wire₂.val := by
  obtain ⟨_, carried⟩ := at_.udpCarried
  obtain ⟨_, _, ran, after, answered⟩ := carried.prepare p.storage.udpLayer tick
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  exact after.emit_alike p.storage.udpLayer m.base.udpLayer.send_facts (answered _ rfl) size₁ size₂ one two

#print axioms permitted_kept
#print axioms PublicPollAt.udp_emits_alike

end StackGlue.Poll
