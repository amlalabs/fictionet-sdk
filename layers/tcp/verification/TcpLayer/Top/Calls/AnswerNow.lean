import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Top.Calls.AnswerRow
import TcpLayer.Top.Calls.DialLog

/-! # The log now of a dial whose SYN was answered

`NameAnswered.answers`: while the row of a dial took the answer to its SYN alone, that answer is the one segment on the log of
its connection, in any reading, and the connection has no timestamps. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}

/-- What the answer shows of the handshake. -/
private theorem Answers.shown {a : Agreed} {p : List Event} {iss : UInt32} {window : Nat} (answers : Answers a p iss window) :
    handshakeSeen p = true ∧ crossingSyns p = false ∧ (peerSyns p).length ≤ 1 := by
  obtain ⟨selected, -, opened, -⟩ := answers.reads
  obtain ⟨before, x, later, is, unheard, quiet, -, -, -, -, -, ack, -⟩ := answers
  have came : rxs p = [x] := by
    rw [is, rxs, List.filterMap_append, ← rxs, unheard]; exact congrArg (x :: ·) quiet
  have other : x.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, ack]
  refine ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp opened).1, ?_⟩, by simp [crossingSyns, came, other], ?_⟩
  · cases ours : ourSyns p with
    | nil => cases selected.symm.trans (SendStream.iss_none_of_ourSyns_nil p ours)
    | cons => rfl
  · simp only [peerSyns, came, List.find?_cons, other, Bool.false_and, List.find?_nil, Option.map_none]
    exact List.length_filterMap_le id [_]

/-- Two connections with the same events, one of them without timestamps, both have none, once both SYNs are seen. -/
private theorem same_stamps {v w : IpVersion} {n k : Nat} {a b : Agreed} {p : List Event} (seen : handshakeSeen p = true)
    (single : crossingSyns p = false) (ours : OurSynsAlike (·.tsValues.isEmpty) p) (one : (peerSyns p).length ≤ 1)
    (first : AgreedOk v n p a) (second : AgreedOk w k p b) (none_ : a.tsOk = false) : b.tsOk = false := by
  have fixed := (first.2 seen).2
  have terms := (second.2 seen).2
  simp only [single, Bool.false_eq_true, ↓reduceIte, none_, true_and, false_and, or_false] at fixed terms
  refine terms.elim And.left fun ⟨_, theirs, sent⟩ => ?_
  obtain ⟨x, inside, stamped⟩ := List.any_eq_true.mp theirs
  obtain ⟨y, went, offered⟩ := List.any_eq_true.mp sent
  rcases fixed with bare | bare <;> obtain ⟨z, there, empty⟩ := List.any_eq_true.mp bare
  · obtain ⟨w, is⟩ := List.length_eq_one_iff.mp (Nat.le_antisymm one (List.length_pos_of_mem inside))
    rw [is, List.mem_singleton] at inside there
    simp [inside, there ▸ empty] at stamped
  · simp [ours single y went z there, empty] at offered

/-- **The answer to the SYN of a dial on its log.** -/
theorem NameAnswered.answers (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {pair : Lookup.Pair Address}
    {seq room irs edge window : Nat} (on : DialOn mem s l nm pair 1 seq room)
    (answered : NameAnswered mem s nm irs edge window) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey)) {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log))
    (begun : phase c.agreed c.proto ≠ .start ∨ activeOpen c.log = true) (live : ended c.proto = false)
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TcpLayerLetGo.TookScale option c.agreed c.proto) :
    Answers c.agreed c.proto (UInt32.ofNat seq) window ∧ c.agreed.tsOk = false := by
  obtain ⟨_, _, _, _, opened⟩ := on.opened
  have named := mem_names_of_conn_mem opened
  have logged := dial_log rel opened on.heard reads now begun
  have member := (open_now reads named now).1
  have one := on.ran rel
  obtain ⟨-, _, base, -⟩ := id rel
  obtain ⟨own, reads₀, plus, -⟩ := base.witness
  obtain ⟨at_, row, inc, active, record, four, -, same, -⟩ := TcpLayerLate.row_same_events base.toRel reads₀ plus.rows reads
    named member live (TcpLayerNothingLeft.holds_tcb live begun) first took
  obtain rfl : (⟨at_, row.generation⟩ : TcpName) = nm := tcpNameId_inj record
  have was := (answered row active.1 rfl).resolve_left fun spent => active.2.1 spent.1
  obtain ⟨_, d, _, dialled, -⟩ := dialledRow_of_open rel opened (.of_one one) active.1 rfl active.2.1
  obtain ⟨_, iss, -, selected, -, answers⟩ := was.log dialled one
  obtain ⟨tx, sent, syn, header, -⟩ := on.sent active.1 rfl active.2.1
  have mine := SendStream.syn_seq_iss _ dialled.events tx
    (List.mem_filterMap.mpr ⟨_, dialled.ran ▸ sent, rfl⟩) syn
  rw [dialled.ran, selected, header] at mine
  obtain rfl := Option.some_inj.mp mine
  have answers : Answers c.agreed c.proto (UInt32.ofNat seq) window := by
    rw [show c.proto = ranIn _ _ from congrArg (proj <| entries ·) logged]; exact answers.agreed _
  refine ⟨answers, ?_⟩
  obtain ⟨seen, single, few⟩ := answers.shown
  obtain ⟨net, on₀, -, trace₀⟩ := (reads₀.1 _ named).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? active.2.2.1)
  obtain ⟨net', on', -, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 c member
  have plain : inc.agreed.tsOk = false := by
    rw [(active.2.2.2.agreed_sync four (four_of_synchronized was.past).2).2.2.2.1,
      show row.agreed.stamps = _ from (Prod.mk.inj was.least.1).2.symm]
  exact same_stamps seen single (same ▸ active.2.2.2.our_syns_ws.2.2.1) few
    ((congrArg (AgreedOk _ _ · inc.agreed) same).mp (TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed trace₀.valid_trace))
    (TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed trace.valid_trace) plain

#print axioms NameAnswered.answers

end TcpTop
