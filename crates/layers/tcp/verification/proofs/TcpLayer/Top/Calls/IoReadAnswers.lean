import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Recv.ReceiveUnchanged
import TcpLayer.Lemmas.Data.User.Helpers.LiveLast
import TcpLayer.Top.Answers.Receive
import TcpLayer.Top.Calls.ReceiveAnswers
import TcpLayer.Top.Calls.RowAsLogClosed
import TcpLayer.Top.Calls.UnnamedRow

/-! # What TCP's receive reads and calls say against its RFC log

Boundary facts for `Tcp::readable`, `read_refusal`, `row_ready`, `row_may_recv`, and
`read_recv_at`, stated purely over `TcpRel` and RFC log predicates so stack proofs never inspect
internal row or ring fields. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance TcpLayerRowAsLog
open TcpLayerTopDataRfc TcpLayerTopDataKept TcpLayerTopDataUserHelpers TcpLayerTopHandshakeArriveDispatch
open fictionet_interface_streams.tcp (TcpName TcpError TcpState TcpHostAnswer)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- `Tcp::readable` always succeeds on a reachable TCP host. -/
theorem readable_ok (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (nm : TcpName) :
    ∃ first second, stream.Tcp.readable mem s nm = ok (first, second) := by
  obtain ⟨first, second, run, -⟩ :=
    TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r owned => (row_wf_of_rel rel r owned.2).2.1
  exact ⟨first, second, run⟩

/-- Octets are ready only on a row the name owns. -/
private theorem runs_owned (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : TcpName}
    {first second : Slice U8} (runs : stream.Tcp.readable mem s nm = ok (first, second))
    (some_ : first.val ++ second.val ≠ []) :
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) ∧
      TcpEffect.ownsName row nm.generation := by
  obtain ⟨_, _, again, missing, holds⟩ :=
    TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r owned => (row_wf_of_rel rel r owned.2).2.1
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (runs.symm.trans again)
  obtain ⟨found, _, read, _⟩ := laws.rows.1 s.rows nm.row
  cases found with
  | none => exact absurd (missing read) some_
  | some row => exact ⟨row, read, by_contra fun no => some_ ((holds row read).2 no)⟩

/-- No octet is ready on a row that holds none unread. -/
private theorem no_runs (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : TcpName}
    {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) (nothing : row.recv_buffer.len = 0#usize) (first second : Slice U8)
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) : first.val = [] ∧ second.val = [] :=
  List.append_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero
    ((owned_runs rel read owned runs).2.trans (by rw [nothing]; rfl)))

/-- Any non-empty prefix of `Tcp::readable`'s two runs is allowed as the next RECEIVE answer. -/
theorem readable_receivable (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second))
    {octets : List U8} (pref : octets <+: first.val ++ second.val) (some_ : octets ≠ []) :
    ∃ count : Usize, count.val = octets.length ∧
      ∃ steps data out, out.take octets.length = octets ∧
        Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ steps)
          (h ++ [.above (.call (.inl (.ReceiveRead nm count, data))),
                 .up (.answer (.inl (.Received count, out)))]) := by
  obtain ⟨row, read, owned⟩ := runs_owned rel runs fun none_ => some_ (List.prefix_nil.mp (none_ ▸ pref))
  obtain ⟨unread, length⟩ := owned_runs rel read owned runs
  have fits : octets.length ≤ row.recv_buffer.len.val := length ▸ pref.length_le
  let count := Usize.ofNatCore octets.length (Nat.lt_of_le_of_lt fits row.recv_buffer.len.hBounds)
  have size : count.val = octets.length := by simp [count]
  obtain ⟨out, _, es, -, taken, -, after⟩ :=
    receive_takes_unread rel read owned (size ▸ List.length_pos_of_ne_nil some_) (size ▸ fits) 0#u64
      (Slice.from [] (by simp))
  refine ⟨count, size, es, _, out, ?_, after.1⟩
  rw [← size, taken, unread, size]
  exact (List.prefix_iff_eq_take.mp pref).symm

/-- When `Tcp::readable` returns an empty first run, its second run is also empty. -/
theorem readable_second_nil_of_first_nil (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) (empty : first.val = []) :
    second.val = [] := by
  by_contra some_
  obtain ⟨row, read, owned⟩ := runs_owned rel runs fun none_ => some_ (List.append_eq_nil_iff.mp none_).2
  have length := (owned_runs rel read owned runs).2
  obtain ⟨_, _, ready, -, front⟩ := ready_runs (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) (bufLaw laws) (row_wf_of_rel rel read owned.2).2.1
    (length ▸ List.length_pos_of_ne_nil fun none_ => some_ (List.append_eq_nil_iff.mp none_).2)
  have live := (TcpEffect.readable_effect mem s nm _).mpr
    (.live ((TcpEffect.named_effect mem s nm (some row)).mpr (.live read owned)) ready)
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (runs.symm.trans live)
  exact absurd empty (List.ne_nil_of_length_pos front)

/-- An octet to read from `Tcp::readable` witnesses that the row owns the name. -/
theorem readable_nonempty_owns (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) (octets : first.val ++ second.val ≠ []) :
    RowOwnsName mem s nm := by
  obtain ⟨row, read, owned⟩ := runs_owned rel runs octets
  refine ⟨fun zero => octets ?_, row, read, owned⟩
  exact List.append_eq_nil_iff.mpr
    (no_runs rel read owned (unnamed_row rel read (owned.1.trans zero)).2.1 first second runs)

/-- A `ReceiveRead` host call for a positive count within what `Tcp::readable` reads answers
`Received count`. -/
theorem host_receive_answer_of_readable (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {first second : Slice U8} {count : Usize} {now : U64}
    {ans : TcpHostAnswer} {host' : Tcp M Bf Rn Rw Ow}
    (runs : stream.Tcp.readable mem s nm = ok (first, second))
    (some_ : 0 < count.val) (fits : count.val ≤ first.val.length + second.val.length)
    (called : Tcp.host_call mem s now (.ReceiveRead nm count) = ok (ans, host')) :
    ans = .Received count := by
  obtain ⟨-, row, read, owned⟩ := readable_nonempty_owns rel runs
    (List.ne_nil_of_length_pos (by rw [List.length_append]; omega))
  have length := (owned_runs rel read owned runs).2
  rw [List.length_append] at length
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, rows, -⟩ := base.witness
  rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair] at called
  obtain ⟨n, rfl, size⟩ := ((TcpLayerAnswers.receive_answer rows.rows (by rw [TcpLayerStepClock.stepped_eq])
    (slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read) called).2 owned).2 (by
      unfold TcpEffect.receiveRefusal
      exact ite_eq_left (show 0 < row.recv_buffer.len.val by omega))
  exact congrArg TcpHostAnswer.Received (UScalar.eq_of_val_eq (by omega))

/-- Any RECEIVE answer allowed by the rules next on a live owned row is a prefix of `Tcp::readable`'s
two runs. -/
theorem readable_prefix_of_kept (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm) {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second))
    {steps : List TcpSettleEv} {data : Slice U8} {count : Usize} {out : List U8}
    (after : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ steps)
      (h ++ [.above (.call (.inl (.ReceiveRead nm count, data))),
             .up (.answer (.inl (.Received count, out)))])) :
    out.take count.val <+: first.val ++ second.val := by
  obtain ⟨-, row, read, owned⟩ := owns
  rw [← (owned_runs rel read owned runs).1]
  exact received_gives_unread rel read owned after

/-- When `Tcp::read_refusal` returns `some e`, TCP's rules allow RECEIVE to answer `Refused e`. -/
theorem read_refusal_answers (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {e : TcpError} (refusal : stream.Tcp.read_refusal mem s nm = ok (some e)) :
    ∃ steps data out,
      Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ steps)
        (h ++ [.above (.call (.inl (.ReceiveRead nm 1#usize, data))),
               .up (.answer (.inl (.Refused e, out)))]) := by
  obtain ⟨x, s', es, ran, after, -⟩ := (tcp_meets_open_resolution_with_settle (memoryOf := fun _ => none)
    (laws := laws)).call 0#u64 (.inl (.ReceiveRead nm 1#usize, Slice.from [] (by simp))) trivial rel
  obtain ⟨⟨⟨answer, out⟩, s₁⟩, call, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  suffices answer = .Refused e by subst this; exact ⟨es, _, out, after.1⟩
  have host := TcpLayerAnswers.in_place_call call
  dsimp only at host
  have same : (TcpLayerStepClock.stepped s 0#u64).rows = s.rows := by rw [TcpLayerStepClock.stepped_eq]
  obtain ⟨found, _, read, _⟩ := laws.rows.1 s.rows nm.row
  rw [read_refusal_eq read] at refusal
  have refusal := Library.ok_inj refusal
  cases found with
  | none =>
    obtain rfl := Option.some.inj refusal
    obtain ⟨_, _, ran, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, missing, -⟩ :=
      TcpLayerTopDataUser.tcp_host_receive_spec mem laws (TcpLayerStepClock.stepped s 0#u64) _ nm 1#usize
        fun _ here => by rw [same, read] at here; cases Library.ok_inj here
    exact (Library.ok_pair_inj (host.symm.trans ran)).1.trans (missing (same ▸ read)).1
  | some row =>
    obtain ⟨-, _, base, -⟩ := rel
    obtain ⟨_, _, rows, -⟩ := base.witness
    obtain ⟨stale, answered⟩ := TcpLayerAnswers.receive_answer rows.rows same
      (slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read) host
    dsimp only at refusal
    split at refusal
    · rename_i owned
      split at refusal
      · cases refusal
      · rename_i nothing
        obtain ⟨why, ends, rfl⟩ := Option.map_eq_some_iff.mp refusal
        obtain ⟨told, says_, rfl⟩ := (answered owned).1 why (by
          unfold TcpEffect.receiveRefusal; rw [ite_eq_right nothing, ends])
        rw [TcpEffect.tcp_error_of_eq] at says_
        cases why <;> exact congrArg TcpHostAnswer.Refused (Library.ok_inj says_).symm
    · rename_i other
      obtain rfl := Option.some.inj refusal
      exact stale other

/-- `Tcp::read_refusal` never says that memory is short: no RECEIVE waits in a queue that could be full. -/
theorem read_refusal_not_memory (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : TcpName}
    {e : TcpError} (refusal : stream.Tcp.read_refusal mem s nm = ok (some e)) : e ≠ .InsufficientResources := by
  rintro rfl
  obtain ⟨found, _, read, _⟩ := laws.rows.1 s.rows nm.row
  rw [read_refusal_eq read] at refusal
  have refusal := Library.ok_inj refusal
  cases found with
  | none => cases refusal
  | some row =>
    dsimp only at refusal
    split at refusal
    · rename_i owned
      split at refusal
      · cases refusal
      obtain ⟨why, ends, told⟩ := Option.map_eq_some_iff.mp refusal
      obtain rfl : why = .InsufficientResources := by cases why <;> cases told; rfl
      unfold TcpEffect.receiveEnd at ends
      split at ends
      · cases ends
      split at ends <;> try cases ends
      rename_i closed
      have never := ended_not_memory rel read owned closed
      cases is : row.incarnation.ended <;> rw [is] at ends never <;> cases ends
      exact never rfl
    · cases refusal

/-- When `Tcp::read_refusal` returns `none` with nothing ready, the row owns `nm` and the RFC log
is live with no peer FIN received yet. -/
theorem read_refusal_none_log (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) (empty : first.val = [])
    (noRefusal : stream.Tcp.read_refusal mem s nm = ok none) :
    RowOwnsName mem s nm ∧ StillGoing config key cookieKey deviceMtu l nm ∧
    ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      ended (proj (entries log)) = false ∧ peerFinSeq c.agreed (proj (entries log)) = none := by
  obtain ⟨found, _, read, _⟩ := laws.rows.1 s.rows nm.row
  rw [read_refusal_eq read] at noRefusal
  have noRefusal := Library.ok_inj noRefusal
  cases found with
  | none => cases noRefusal
  | some row =>
    dsimp only at noRefusal
    split at noRefusal
    · rename_i owned
      have length := (owned_runs rel read owned runs).2
      rw [empty, readable_second_nil_of_first_nil rel runs empty] at length
      rw [ite_eq_right (show ¬ row.recv_buffer.len > 0#usize from
        Nat.not_lt.mpr (Nat.le_of_eq length.symm))] at noRefusal
      have goesOn := Option.map_eq_none_iff.mp noRefusal
      unfold TcpEffect.receiveEnd at goesOn
      split at goesOn
      · cases goesOn
      · rename_i noFin
        have open_ : row.incarnation.state ≠ .Closed := fun closed => by rw [closed] at goesOn; cases goesOn
        refine ⟨⟨fun zero => open_ (unnamed_row rel read (owned.1.trans zero)).1, row, read, owned⟩,
          open_row_going rel read owned.1 open_, open_connectionLog rel read owned.1 open_
            fun _ _ _ _ _ going _ peerFin _ _ _ => ⟨going, Option.not_isSome_iff_eq_none.mp (peerFin ▸ noFin)⟩⟩
    · cases noRefusal

/-- A row says it has octets ready exactly when some are readable. -/
theorem row_ready_readable (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm) {ready : Bool}
    (told : stream.Tcp.row_ready mem s nm.row = ok ready) {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) : ready = true ↔ first.val ++ second.val ≠ [] := by
  obtain ⟨-, row, read, owned⟩ := owns
  rw [row_ready_some read, ← (owned_runs rel read owned runs).2] at told
  rw [← Library.ok_inj told, decide_eq_true_eq, List.length_pos_iff]

/-- What `read_recv_at` answered on an owned row against `Tcp::readable` and `Tcp::read_refusal`. It may
have run before the host was given its device MTU, which it does not read. -/
theorem read_recv_at_outcome_top (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm) {t : Tcp M Bf Rn Rw Ow}
    (set : Tcp.set_device_mtu mem t deviceMtu = ok s) {now : U64} {out filled : Slice U8}
    {answer : core.result.Result (Usize × Bool) TcpError} {next : Tcp M Bf Rn Rw Ow}
    (ran : stream.Tcp.read_recv_at mem t now nm.row out = ok (answer, next, filled)) :
    (∀ e, answer = .Err e →
      stream.Tcp.read_refusal mem s nm = ok (some e) ∧
      ∀ first second, stream.Tcp.readable mem s nm = ok (first, second) → first.val = [] ∧ second.val = []) ∧
    (∀ owes, answer = .Ok (0#usize, owes) → 0 < out.length →
      stream.Tcp.read_refusal mem s nm = ok none ∧
      ∀ first second, stream.Tcp.readable mem s nm = ok (first, second) → first.val = [] ∧ second.val = []) ∧
    (∀ count owes, answer = .Ok (count, owes) → 0 < count.val →
      count.val ≤ out.length ∧
      ∀ first second, stream.Tcp.readable mem s nm = ok (first, second) →
        filled.val.take count.val = (first.val ++ second.val).take count.val ∧
        count.val ≤ (first.val ++ second.val).length) := by
  cases Library.ok_inj set
  obtain ⟨-, row, read, owned⟩ := owns
  obtain ⟨found, back, again, place⟩ := laws.rows.1 t.rows nm.row
  obtain rfl : found = some row := Library.ok_inj (again.symm.trans read)
  rcases Nat.eq_zero_or_pos row.recv_buffer.len.val with zero | unread
  · have nothing : row.recv_buffer.len = 0#usize := UScalar.eq_of_val_eq zero
    have refusal := read_refusal_nothing read owned.1 owned.2 nothing
    obtain ⟨is, -⟩ := Library.ok_pair_inj (ran.symm.trans (read_recv_at_nothing place owned.2 nothing out))
    rw [refusal]
    cases ends : readEnd row <;> rw [ends] at is <;> cases is
    · exact ⟨nofun, fun _ _ _ => ⟨rfl, no_runs rel read owned nothing⟩,
        fun _ _ same some_ => by cases same; exact absurd some_ (by decide)⟩
    · exact ⟨fun _ same => by cases same; exact ⟨rfl, no_runs rel read owned nothing⟩, nofun, nofun⟩
  rcases Nat.eq_zero_or_pos out.length with full | room
  · obtain ⟨rfl, -⟩ := Library.ok_pair_inj (ran.symm.trans (read_recv_at_no_room place owned.2 unread full))
    exact ⟨nofun, fun _ _ some_ => by omega, fun _ _ same some_ => by cases same; exact absurd some_ (by decide)⟩
  obtain ⟨front, back_, count, written, ready, size, holds, took⟩ :=
    read_recv_at_ready (bufLaw laws) place owned.2 (row_wf_of_rel rel read owned.2).2.1 unread room
  rw [took] at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rest⟩ := Library.ok_pair_inj ran
  obtain ⟨-, rfl⟩ := Prod.mk.inj rest
  refine ⟨nofun, fun _ same _ => by cases same; change 0 = _ at size; omega, fun _ _ same _ => ?_⟩
  cases same
  refine ⟨by omega, fun first second runs => ?_⟩
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (runs.symm.trans ((TcpEffect.readable_effect mem _ nm _).mpr
    (.live ((TcpEffect.named_effect mem _ nm (some row)).mpr (.live read owned)) ready)))
  have length := (owned_runs rel read owned runs).2
  refine ⟨?_, by omega⟩
  rw [holds, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]

end TcpTop
