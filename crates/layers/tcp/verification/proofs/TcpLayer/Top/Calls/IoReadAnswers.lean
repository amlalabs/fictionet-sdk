import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Recv.ReceiveUnchanged
import TcpLayer.Lemmas.Data.User.Helpers.LiveLast
import TcpLayer.Top.Answers.Receive
import TcpLayer.Top.Calls.ReceiveAnswers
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
    TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel rel r).2.1
  exact ⟨first, second, run⟩

/-- Octets are ready only on a row the name owns. -/
private theorem runs_owned (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : TcpName}
    {first second : Slice U8} (runs : stream.Tcp.readable mem s nm = ok (first, second))
    (some_ : first.val ++ second.val ≠ []) :
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) ∧
      TcpEffect.ownsName row nm.generation := by
  obtain ⟨_, _, again, missing, holds⟩ :=
    TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel rel r).2.1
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
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) (bufLaw laws) (row_wf_of_rel rel read).2.1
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
  obtain ⟨x, s', es, ran, after, -⟩ := (tcp_meets_open_resolution_with_settle (laws := laws)).call 0#u64
    (.inl (.ReceiveRead nm 1#usize, Slice.from [] (by simp))) trivial rel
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
    obtain ⟨_, _, ran, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, missing, -⟩ :=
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

/-- A RECEIVE on a connection in LISTEN may be refused for want of resources: the refusal joins its trace. -/
private theorem listen_refusal_allowed {log : List (CallsEv Msg)} {before : List LayerEv} {nm : TcpName}
    {row : conn.Conn Bf Rn} (related : TcpTopRel mem laws config key cookieKey deviceMtu s log before)
    (slot : SlotSome mem s nm.row row) (owned : TcpEffect.ownsName row nm.generation) (listens : row.state = .Listen) :
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    form.Allowed (log ++ [.host (.conn (tcpNameId nm) ⟨none, none,
      .entry (.refused (form.clock log 0#u64) (.receive []) .insufficientResources)⟩)]) := by
  intro form
  obtain ⟨cs, reads, rows, -⟩ := related.witness
  obtain ⟨-, ⟨_, owed⟩, ⟨_, reports⟩, ordered, unmatched, -, sizes⟩ := related.kept.allowed
  obtain ⟨init, last, split, matched, -, trace, time⟩ :=
    live_last 0#u64 related reads rows slot owned (by rw [listens]; nofun)
  obtain ⟨-, listening_, silent, -⟩ := matched.listen_sync listens
  have user : IsDataUserEntry (.refused (form.clock log 0#u64) (.receive []) .insufficientResources : Entry Msg) :=
    .inr (.inr (.inr ⟨_, [], _, rfl⟩))
  let last' : Inc Msg := { last with own := last.own ++
    [.entry (.refused (form.clock log 0#u64) (.receive []) .insufficientResources)] }
  have goesOn : last'.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog log) cs (tcpNameId nm) last)
        (hostHandedOff (toHostLog log) cs (tcpNameId nm) last) := by
    obtain ⟨net, known, shape, -⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 last (by rw [split]; simp)
    refine ⟨net, known, fun e member => ?_, ?_⟩
    · rcases List.mem_append.mp member with old | new
      · exact shape e old
      · obtain rfl := List.mem_singleton.mp new; trivial
    · dsimp only [Conn.log, last']
      rw [← List.append_assoc, entries_snoc_entry]
      exact (endpointTraceUntimed_snoc_dataUser user (trace net known) matched.no_pending_obl time trivial trivial
        trivial ⟨connectionLive_of_listening listening_, by
          change (peerFinSeq last.agreed last.proto).isNone = true; rw [silent]; rfl⟩).cookie_eq
        (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
  have past {e : HostEv Msg} (member : e ∈ toHostLog log) (t : Nat) (at_ : e.time = some t) :
      t ≤ form.clock log 0#u64 :=
    Nat.le_trans (related.clock_inv.host_time_le e member t at_)
      (related.clock_inv.clock_eq ▸ latest_le_clock log 0#u64)
  refine ⟨⟨fun n => if n = tcpNameId nm then init ++ [last'] else cs n, by
      rw [toHostLog_append]
      exact hostReads_snoc_conn_dataUser user reads matched.in_names split (fun e member => past member)
        (fun over => by rw [matched.not_ended] at over; cases over) goesOn rows.handOffs_complete,
      (rows.timers_kept.last (inc' := last') split (ite_eq_left rfl)
        (TcpLayerTopRecoverable.subLog_length_last reads matched.in_names split) rfl rfl (fun _ _ => rfl)
        fun _ other _ => ite_eq_right other).append⟩,
    ⟨_, owedState_snoc_host owed rfl⟩, ⟨_, pendingReports_snoc_host reports⟩,
    nonDecreasing_snoc ordered (fun e member t at_ => time_le_clock_of_mem 0#u64 member at_)
      (fun _ at_ => (Option.some.inj at_).symm),
    unmatchedIcmpOk_append unmatched (by simp),
    TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
    pathAndReceiveOk_append sizes (by simp [CallsEv.sizeQuiet])⟩

/-- In LISTEN on a live owned row, nothing is readable and TCP's rules allow RECEIVE to answer
`Refused .InsufficientResources` (RFC 9293 3.10.3). -/
theorem listen_refusal_answers (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm)
    (listens : stream.Tcp.row_state mem s nm.row = ok (some .Listen)) :
    (∀ first second, stream.Tcp.readable mem s nm = ok (first, second) → first.val = [] ∧ second.val = []) ∧
    ∃ steps data out,
      Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ steps)
        (h ++ [.above (.call (.inl (.ReceiveRead nm 1#usize, data))),
               .up (.answer (.inl (.Refused .InsufficientResources, out)))]) := by
  obtain ⟨-, row, read, owned⟩ := owns
  have at_ : row.incarnation.state = .Listen := by
    rw [row_state_some read] at listens
    cases is : row.incarnation.state <;> rw [is] at listens <;> cases Library.ok_inj listens
  have before := rel
  obtain ⟨kept, _, base⟩ := before
  have opened := open_resolution_kept base
  obtain ⟨invariant, names, waits, trace, -, -, -, -, skips, -⟩ := base
  obtain ⟨_, -, rows, -⟩ := invariant.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  refine ⟨no_runs rel read owned ((rows.rows.pre_sync_clean nm.row row slot).2.1 at_).2.2.1, ?_⟩
  have allowed := listen_refusal_allowed invariant.toRel slot owned at_
  have after := kept_strict (kept_snoc_call_refused invariant.kept _ (.ReceiveRead nm 1#usize, Slice.from [] (by simp))
    _ (.receive []) .InsufficientResources .insufficientResources [] trivial rfl allowed).1
    (hostReceiveRefusedOk_append names.refused (by simp [CallsEv.receiveQuiet]))
  exact ⟨[.base _], _, [], kept_append_base kept opened (es := [_])
    ⟨⟨after.allowed, ⟨waits, by
        rw [resolutions_append]; exact (List.append_nil _).symm ▸ trace⟩, skips.append invariant rfl⟩,
      after.below, after.above, after.up, after.down⟩⟩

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

/-- On an owned row with nothing ready and `row_may_recv = true`, nothing is readable and the RFC
log is live with no peer FIN yet. -/
theorem row_may_recv_none_yet (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm)
    (notReady : stream.Tcp.row_ready mem s nm.row = ok false)
    (may : stream.Tcp.row_may_recv mem s nm.row = ok true) :
    (∀ first second, stream.Tcp.readable mem s nm = ok (first, second) → first.val = [] ∧ second.val = []) ∧
    StillGoing config key cookieKey deviceMtu l nm ∧
    ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      ended (proj (entries log)) = false ∧ peerFinSeq c.agreed (proj (entries log)) = none := by
  obtain ⟨-, row, read, owned⟩ := owns
  rw [row_ready_some read] at notReady
  have nothing := of_decide_eq_false (Library.ok_inj notReady)
  rw [row_may_recv_some read, decide_eq_false nothing, Bool.or_false] at may
  have receives := Library.ok_inj may
  have open_ : row.incarnation.state ≠ .Closed := fun closed => by rw [closed] at receives; cases receives
  refine ⟨no_runs rel read owned (UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos nothing)),
    open_row_going rel read owned.1 open_,
    open_connectionLog rel read owned.1 open_ fun _ _ _ _ _ going state _ _ _ _ => ⟨going, ?_⟩⟩
  unfold StateReads at state
  refine Option.not_isSome_iff_eq_none.mp (Bool.eq_false_iff.mp ?_)
  cases at_ : row.incarnation.state <;> rw [at_] at receives state <;>
    first | exact state.2.2 | exact state.2.2.2 | cases receives

/-- What `read_recv_at` answered on an owned row against `Tcp::readable` and `Tcp::read_refusal`. The host it ran on
may have another device MTU, which the call does not read. -/
theorem read_recv_at_outcome_top (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm) {mtu : U32} {now : U64} {out filled : Slice U8}
    {answer : core.result.Result (Usize × Bool) TcpError} {next : Tcp M Bf Rn Rw Ow}
    (ran : stream.Tcp.read_recv_at mem { s with device_mtu := mtu } now nm.row out = ok (answer, next, filled)) :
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
  obtain ⟨-, row, read, owned⟩ := owns
  obtain ⟨found, back, again, place⟩ := laws.rows.1 s.rows nm.row
  obtain rfl : found = some row := Library.ok_inj (again.symm.trans read)
  rcases Nat.eq_zero_or_pos row.recv_buffer.len.val with zero | unread
  · have nothing : row.recv_buffer.len = 0#usize := UScalar.eq_of_val_eq zero
    have refusal := read_refusal_nothing read owned.1 owned.2 nothing
    obtain ⟨is, -⟩ := Library.ok_pair_inj (ran.symm.trans
      (read_recv_at_nothing (s := { s with device_mtu := mtu }) place owned.2 nothing out))
    rw [refusal]
    cases ends : readEnd row <;> rw [ends] at is <;> cases is
    · exact ⟨nofun, fun _ _ _ => ⟨rfl, no_runs rel read owned nothing⟩,
        fun _ _ same some_ => by cases same; exact absurd some_ (by decide)⟩
    · exact ⟨fun _ same => by cases same; exact ⟨rfl, no_runs rel read owned nothing⟩, nofun, nofun⟩
  rcases Nat.eq_zero_or_pos out.length with full | room
  · obtain ⟨rfl, -⟩ := Library.ok_pair_inj (ran.symm.trans
      (read_recv_at_no_room (s := { s with device_mtu := mtu }) place owned.2 unread full))
    exact ⟨nofun, fun _ _ some_ => by omega, fun _ _ same some_ => by cases same; exact absurd some_ (by decide)⟩
  obtain ⟨front, back_, count, written, ready, size, holds, took⟩ := read_recv_at_ready
    (s := { s with device_mtu := mtu }) (bufLaw laws) place owned.2 (row_wf_of_rel rel read).2.1 unread room
  rw [took] at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rest⟩ := Library.ok_pair_inj ran
  obtain ⟨-, rfl⟩ := Prod.mk.inj rest
  refine ⟨nofun, fun _ same _ => by cases same; change 0 = _ at size; omega, fun _ _ same _ => ?_⟩
  cases same
  refine ⟨by omega, fun first second runs => ?_⟩
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (runs.symm.trans ((TcpEffect.readable_effect mem s nm _).mpr
    (.live ((TcpEffect.named_effect mem s nm (some row)).mpr (.live read owned)) ready)))
  have length := (owned_runs rel read owned runs).2
  refine ⟨?_, by omega⟩
  rw [holds, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]

end TcpTop
