import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Recv.ReceiveUnchanged
import TcpLayer.Top.Answers.Receive
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.Reads
import TcpLayer.Top.Calls.ReceiveAnswers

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

section ReadFacts

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- `Tcp::readable` always succeeds on a reachable TCP host. -/
theorem readable_ok (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (nm : TcpName) :
    ∃ first second, stream.Tcp.readable mem s nm = ok (first, second) := by
  obtain ⟨first, second, run', -, -⟩ :=
    TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel rel r).2.1
  exact ⟨first, second, run'⟩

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
  obtain ⟨a, b, run', hNone, hSome⟩ :=
    TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel rel r).2.1
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run'.symm.trans runs)
  obtain ⟨found, _, read, _⟩ := laws.rows.1 s.rows nm.row
  cases found with
  | none =>
    rw [hNone read] at pref
    exact (some_ (List.prefix_nil.mp pref)).elim
  | some row =>
    by_cases owned : TcpEffect.ownsName row nm.generation
    · have bytesEq : first.val ++ second.val = TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer :=
        (hSome row read).1 owned
      have ringLen : (TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer).length =
          row.recv_buffer.len.val :=
        TcpLayerTopDataRecv.ringBytes_length (bufLaw laws) row.recv_buffer (row_wf_of_rel rel read).2.1
      have leLen : octets.length ≤ row.recv_buffer.len.val := by
        have := pref.length_le; rw [bytesEq, ringLen] at this; exact this
      have posLen : 0 < octets.length := List.length_pos_of_ne_nil some_
      let count : Usize := Usize.ofNatCore octets.length (by
        have := row.recv_buffer.len.hBounds
        have : octets.length ≤ Usize.max := by omega
        scalar_tac)
      have countVal : count.val = octets.length := by simp [count]
      obtain ⟨out, _, es, -, taken, -, after⟩ :=
        receive_takes_unread rel read owned (by rw [countVal]; exact posLen) (by rw [countVal]; exact leLen)
          0#u64 (Slice.from [] (by decide))
      refine ⟨count, countVal, es, Slice.from [] (by decide), out, ?_, after.1⟩
      rw [← countVal, taken, ← bytesEq, countVal]
      exact (List.prefix_iff_eq_take.mp pref).symm
    · rw [(hSome row read).2 owned] at pref
      exact (some_ (List.prefix_nil.mp pref)).elim

/-- When `Tcp::readable` returns an empty first run, its second run is also empty. -/
theorem readable_second_nil_of_first_nil (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) (empty : first.val = []) :
    second.val = [] := by
  cases (TcpEffect.readable_effect mem s nm (first, second)).mp runs with
  | missing => rfl
  | live hNamed hReady =>
    rw [TcpEffect.ready_of_eq] at hReady
    cases (TcpEffect.named_effect mem s nm _).mp hNamed with
    | live hRead _ =>
      have wf := (row_wf_of_rel rel hRead).2.1
      cases (TcpEffect.front_effect _ _ _ _ _).mp hReady with
      | empty => rfl
      | whole => rfl
      | split view _ _ _ toEnd _ _ =>
        obtain rfl := Library.ok_inj (((bufLaw laws).as_ref _).symm.trans view)
        have cap : 0 < ((bufLaw laws).view _).length := by have := wf.2.1; omega
        have start := wf.2.2.1 cap
        obtain ⟨tail, cut, _, size⟩ := Library.ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
            ({ start := _ } : core.ops.range.RangeFrom Usize)
            ((bufLaw laws).view _) (Nat.le_of_lt start))
        rw [Library.ok_inj ((show _ = ok _ from toEnd).symm.trans cut)] at empty
        have : tail.val.length = ((bufLaw laws).view _).length - _ := size
        rw [empty] at this; omega

/-- A non-empty first run from `Tcp::readable` witnesses that the row owns the name. -/
theorem readable_nonempty_owns (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) (some_ : first.val ≠ []) :
    RowOwnsName mem s nm := by
  obtain ⟨a, b, run', hNone, hSome⟩ :=
    TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel rel r).2.1
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run'.symm.trans runs)
  obtain ⟨found, _, read, _⟩ := laws.rows.1 s.rows nm.row
  cases found with
  | none =>
    have := hNone read
    exact (some_ (List.append_eq_nil_iff.mp this).1).elim
  | some row =>
    by_cases owned : TcpEffect.ownsName row nm.generation
    · have hNum : nm.generation ≠ 0#u64 := by
        intro h0
        obtain ⟨-, _, base, -⟩ := rel
        obtain ⟨_, _, rows, -⟩ := base.witness
        have sl := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
        have hGen0 : row.generation = 0#u64 := owned.1.trans h0
        have hClosed : row.state = .Closed := by
          by_contra live
          obtain ⟨_, _, hpos⟩ := active_of_open rows.rows sl live
          rw [hGen0] at hpos; exact absurd hpos (by decide)
        have hEmpty := ((rows.2.ends nm.row row sl).fresh hClosed hGen0).1
        have hLen : (first.val ++ second.val).length = 0 := by
          rw [(hSome row read).1 owned, TcpLayerTopDataRecv.ringBytes_length _ _ (row_wf_of_rel rel read).2.1, hEmpty]
          rfl
        exact some_ (List.append_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hLen)).1
      exact ⟨hNum, row, read, owned.1, owned.2⟩
    · have := (hSome row read).2 owned
      exact (some_ (List.append_eq_nil_iff.mp this).1).elim

/-- A `ReceiveRead` host call for a positive count within the first run of `Tcp::readable` answers
`Received count`. -/
theorem host_receive_answer_of_readable (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {first second : Slice U8} {count : Usize} {now : U64}
    {ans : TcpHostAnswer} {host' : Tcp M Bf Rn Rw Ow}
    (runs : stream.Tcp.readable mem s nm = ok (first, second))
    (some_ : 0 < count.val) (fits : count.val ≤ first.val.length)
    (called : Tcp.host_call mem s now (.ReceiveRead nm count) = ok (ans, host')) :
    ans = .Received count := by
  have hNe : first.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨-, row, read, named, held⟩ := readable_nonempty_owns rel runs hNe
  obtain ⟨a, b, run', -, hSome⟩ :=
    TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel rel r).2.1
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run'.symm.trans runs)
  have hTot : (first.val ++ second.val).length = row.recv_buffer.len.val := by
    rw [(hSome row read).1 ⟨named, held⟩, TcpLayerTopDataRecv.ringBytes_length _ _ (row_wf_of_rel rel read).2.1]
  have hLe : count.val ≤ row.recv_buffer.len.val := by rw [← hTot, List.length_append]; omega
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  obtain ⟨-, answered⟩ := TcpLayerAnswers.receive_answer rows.rows (t := TcpLayerStepClock.stepped s now)
    (by rw [TcpLayerStepClock.stepped_eq]) slot called
  obtain ⟨n, hAns, hSize⟩ := (answered ⟨named, held⟩).2 (by
    unfold TcpEffect.receiveRefusal
    exact ite_eq_left (show 0 < row.recv_buffer.len.val by omega))
  rw [hAns]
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
  obtain ⟨-, row, read, named, held⟩ := owns
  obtain ⟨a, b, run', -, hSome⟩ :=
    TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel rel r).2.1
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run'.symm.trans runs)
  rw [(hSome row read).1 ⟨named, held⟩]
  exact received_gives_unread rel read ⟨named, held⟩ after

/-- When `Tcp::read_refusal` returns `some e`, TCP's rules allow RECEIVE to answer `Refused e`. -/
theorem read_refusal_answers (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {e : TcpError} (refusal : stream.Tcp.read_refusal mem s nm = ok (some e)) :
    ∃ steps data out,
      Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ steps)
        (h ++ [.above (.call (.inl (.ReceiveRead nm 1#usize, data))),
               .up (.answer (.inl (.Refused e, out)))]) := by
  have emptyData : Slice U8 := Slice.from [] (by decide)
  obtain ⟨x, s', es, ran, after, -⟩ :=
    (tcp_meets_open_resolution_with_settle (laws := laws)).call 0#u64
      (.inl (.ReceiveRead nm 1#usize, emptyData)) trivial rel
  obtain ⟨⟨⟨answer, out⟩, s₁⟩, call, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  have host := TcpLayerAnswers.in_place_call call
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, rows, -⟩ := base.witness
  obtain ⟨found, _, read, _⟩ := laws.rows.1 s.rows nm.row
  rw [read_refusal_eq read] at refusal
  have refVal := Library.ok_inj refusal
  have ansEq : answer = .Refused e := by
    cases found with
    | none =>
      obtain ⟨rfl⟩ := Option.some.inj refVal
      have none_ : Tcp.host_call mem s 0#u64 (.ReceiveRead nm 1#usize) =
          ok (.Refused .ConnectionDoesNotExist, TcpLayerStepClock.stepped s 0#u64) := by
        rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair]
        dsimp only [Tcp.host_receive]
        obtain ⟨f', back, read', place⟩ := laws.rows.1 (TcpLayerStepClock.stepped s 0#u64).rows nm.row
        have sameRows : (TcpLayerStepClock.stepped s 0#u64).rows = s.rows := by rw [TcpLayerStepClock.stepped_eq]
        rw [sameRows] at read'
        obtain rfl : f' = none := Library.ok_inj (read'.symm.trans read)
        rw [place, Std.bind_ok, Std.uncurry_apply_pair]
        dsimp only
        rfl
      exact (Library.ok_pair_inj (host.symm.trans none_)).1
    | some row =>
      have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
      obtain ⟨-, answered⟩ := TcpLayerAnswers.receive_answer rows.rows (t := TcpLayerStepClock.stepped s 0#u64)
        (by rw [TcpLayerStepClock.stepped_eq]) slot host
      by_cases owns : row.generation = nm.generation ∧ row.orphaned = false
      · rw [ite_eq_left owns] at refVal
        by_cases pos : row.recv_buffer.len > 0#usize
        · rw [ite_eq_left pos] at refVal; cases refVal
        · rw [ite_eq_right pos] at refVal
          unfold readEnd at refVal
          cases hEnd : TcpEffect.receiveEnd row with
          | none => rw [hEnd] at refVal; cases refVal
          | some err =>
            rw [hEnd] at refVal
            obtain rfl := Option.some.inj refVal
            have hRef : TcpEffect.receiveRefusal row = some err := by
              unfold TcpEffect.receiveRefusal; rw [ite_eq_right pos, hEnd]
            have isRef := (answered owns).1 err hRef
            have errEq : TcpEffect.tcpErrorOf err = toldAs err := by cases err <;> rfl
            rw [isRef, errEq]
      · rw [ite_eq_right owns] at refVal
        obtain rfl := Option.some.inj refVal
        have stale : ∃ s', Tcp.host_call mem s 0#u64 (.ReceiveRead nm 1#usize) =
            ok (.Refused .ConnectionDoesNotExist, s') := by
          rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair]
          dsimp only [Tcp.host_receive]
          obtain ⟨f', back, read', place⟩ := laws.rows.1 (TcpLayerStepClock.stepped s 0#u64).rows nm.row
          have sameRows : (TcpLayerStepClock.stepped s 0#u64).rows = s.rows := by rw [TcpLayerStepClock.stepped_eq]
          rw [sameRows] at read'
          obtain rfl : f' = some row := Library.ok_inj (read'.symm.trans read)
          rw [place, Std.bind_ok, Std.uncurry_apply_pair]
          dsimp only
          have noMatch : conn.Conn.matches_name mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row nm.generation = ok false := by
            rw [conn.Conn.matches_name_eq]
            simp only [ok.injEq, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not]
            by_cases hG : row.generation = nm.generation
            · left; cases hO : row.orphaned
              · exact (owns ⟨hG, hO⟩).elim
              · rfl
            · right; exact hG
          rw [noMatch, Std.bind_ok, ite_eq_right (by decide)]
          exact ⟨_, rfl⟩
        obtain ⟨_, stale⟩ := stale
        exact (Library.ok_pair_inj (host.symm.trans stale)).1
  rw [ansEq] at after
  exact ⟨es, emptyData, out, after.1⟩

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
  obtain ⟨-, row, read, named, held⟩ := owns
  have stateEq : row.incarnation.state = .Listen := by
    rw [row_state_some read] at listens
    have hVal := Library.ok_inj listens
    cases st : row.incarnation.state <;> simp [st, stateTold] at hVal
    rfl
  obtain ⟨keptW, hBase, base⟩ := rel
  have hBaseKept := open_resolution_kept base
  obtain ⟨invPlus, namesOk, waits, trace, _, _, _⟩ := base
  obtain ⟨cs, reads, rows, nb, due⟩ := invPlus.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have emptyBuf : row.recv_buffer.len = 0#usize := ((rows.rows.pre_sync_clean nm.row row slot).2.1 stateEq).2.2.1
  constructor
  · intro first second runs
    obtain ⟨a, b, run', -, hSome⟩ :=
      TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel ⟨keptW, hBase, base⟩ r).2.1
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run'.symm.trans runs)
    have bytesEq := (hSome row read).1 ⟨named, held⟩
    have len0 : (first.val ++ second.val).length = 0 := by
      rw [bytesEq, TcpLayerTopDataRecv.ringBytes_length _ _ (row_wf_of_rel ⟨keptW, hBase, base⟩ read).2.1, emptyBuf]
      rfl
    exact List.append_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero len0)
  · obtain ⟨inc, active, -⟩ := active_of_open rows.rows slot (by rw [stateEq]; nofun)
    have hrec_id : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [named]
    have hmem : tcpNameId nm ∈ HostForm.names (toHostLog (project l)) := hrec_id ▸ active.in_names
    have hlast : (cs (tcpNameId nm)).getLast? = some inc := hrec_id ▸ active.2.2.1
    have hne : cs (tcpNameId nm) ≠ [] := fun h0 => by rw [h0] at hlast; cases hlast
    let init := (cs (tcpNameId nm)).dropLast
    have hcs_nm : cs (tcpNameId nm) = init ++ [inc] := by
      have := List.dropLast_append_getLast hne
      have hget : (cs (tcpNameId nm)).getLast hne = inc := by
        have := List.getLast?_eq_some_getLast hne
        exact Option.some.inj (this.symm.trans hlast)
      rwa [hget] at this
    let t : Nat := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (project l) 0#u64
    let ent : Entry Msg := .refused t (.receive []) .insufficientResources
    let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)
    have hent_du : IsDataUserEntry ent := .inr (.inr (.inr ⟨t, [], .insufficientResources, rfl⟩))
    have htime_calls : ∀ e ∈ project l, ∀ te, e.time = some te → te ≤ t := by
      intro e he te hte
      exact TcpLayerTopDataUserHelpers.clock_ge_all_of_clock_inv invPlus.clock_inv 0#u64 e he te hte
    have htime_host : ∀ x ∈ toHostLog (project l), ∀ te, x.time = some te → te ≤ ent.time := by
      intro x hx te hte
      exact TcpLayerTopDataUserHelpers.toHostLog_time_le_of_calls htime_calls x hx te hte
    have hinc_mem : inc ∈ cs (tcpNameId nm) := by rw [hcs_nm]; simp
    have hrec := reads.1 (tcpNameId nm) hmem
    have hinc_ok := hrec.2.2.2.2.2.2.2.2 inc hinc_mem
    have hinc_time : ∀ x ∈ entries inc.log, x.time ≤ ent.time := by
      intro x hx
      exact TcpLayerTopDataUserHelpers.entry_time_le_of_hostTime reads hmem hinc_mem htime_host x hx
    have hlisten := active.2.2.2.listen_sync stateEq
    have htr_ok : (extendLast inc (.entry ent)).Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
        tcpEndpointConfig (hostStaleOffer (toHostLog (project l)) cs (tcpNameId nm) inc)
        (hostHandedOff (toHostLog (project l)) cs (tcpNameId nm) inc) := by
      refine ⟨hinc_ok.1, hinc_ok.2.1, hinc_ok.2.2.1, ?_⟩
      intro net hnet
      have hbase_tr := hinc_ok.2.2.2 net hnet
      unfold extendLast Conn.log
      rw [← List.append_assoc, entries_snoc_entry]
      refine endpointTraceUntimed_snoc_dataUser hent_du hbase_tr active.2.2.2.no_pending_obl hinc_time
        trivial trivial trivial ?_
      have hlive : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true := by
        unfold connectionLive
        have hopen : (entries inc.log).any Entry.openCall = true := by
          have hl := hlisten.2.1
          unfold listens lastCall at hl
          obtain ⟨e, mem, is⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? (eq_of_beq hl))
          refine List.any_eq_true.mpr ⟨e, List.mem_reverse.mp mem, ?_⟩
          cases e with
          | user _ c => cases c <;> first | rfl | cases is
          | _ => cases is
        rw [hopen, Bool.true_or, Bool.true_and]
        show (!ended inc.proto) = true
        rw [hlisten.2.2.1]; rfl
      refine ⟨hlive, ?_⟩
      show (peerFinSeq inc.agreed inc.proto).isNone = true
      rw [hlisten.2.2.1]; rfl
    have hnot_tl : ended inc.proto = true → nextStart inc.toConn ≠ .listen := fun he => by
      rw [hlisten.2.2.1] at he; cases he
    have hreads' := hostReads_snoc_conn_dataUser hent_du reads hmem hcs_nm htime_host hnot_tl htr_ok
      invPlus.only_logged.handOffsComplete
    have hbase_allowed : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Allowed
        (project l ++ [ev]) := by
      refine ⟨⟨_, by rw [toHostLog_append]; exact hreads'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨st, hst⟩ := invPlus.kept.allowed.2.1
        exact ⟨st, by rw [owedState_append, hst]; rfl⟩
      · obtain ⟨prs, hprs⟩ := invPlus.kept.allowed.2.2.1
        exact ⟨prs, by rw [pendingReports_append, hprs]; rfl⟩
      · exact TcpLayerTopDataUserHelpers.nonDecreasing_snoc invPlus.kept.allowed.2.2.2.1 htime_calls
      · exact TcpLayerTopDataUserHelpers.unmatchedIcmpOk_snoc_dataUser invPlus.kept.allowed.2.2.2.2.1
          hmem hcs_nm hent_du
      · exact TcpLayerTopDataUserHelpers.hostChallengeThrottleOk_snoc_dataUser
          invPlus.kept.allowed.2.2.2.2.2.1 hmem hcs_nm hent_du
      · exact TcpLayerTopDataUserHelpers.pathLimitOk_snoc_quiet invPlus.kept.allowed.2.2.2.2.2.2.1 rfl
      · exact hostReceiveRefusedOk_append invPlus.kept.allowed.2.2.2.2.2.2.2 (fun x hx => by
          obtain rfl := List.mem_singleton.mp hx; exact nofun)
    have hstrict_refused : HostReceiveRefusedOk (project l ++ [ev]) (SettledBefore l) :=
      hostReceiveRefusedOk_append namesOk.refused (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx; exact nofun)
    have emptyData : Slice U8 := Slice.from [] (by decide)
    have hkept_host := (kept_snoc_call_refused invPlus.kept t (.ReceiveRead nm 1#usize, emptyData)
      (tcpNameId nm) (.receive []) .InsufficientResources .insufficientResources [] trivial rfl hbase_allowed).1
    have hkept_strict := kept_strict hkept_host hstrict_refused
    have hkept_open : Kept (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)) tcpReading
        (project l ++ [ev])
        (hBase ++ [.above (.call (.ReceiveRead nm 1#usize, emptyData)),
                   .up (.answer (.Refused .InsufficientResources, []))]) := by
      refine ⟨⟨hkept_strict.allowed, waits, ?_⟩, hkept_strict.below, hkept_strict.above,
        hkept_strict.up, hkept_strict.down⟩
      simpa only [resolutions_append, resolutions, List.append_nil] using trace
    exact ⟨[.base ev], emptyData, [], by
      simpa only [List.map_cons, List.map_nil, liftEv, liftAsked, liftTold] using
        kept_append_base keptW hBaseKept hkept_open⟩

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
  have refVal := Library.ok_inj noRefusal
  cases found with
  | none => cases refVal
  | some row =>
    by_cases owns : row.generation = nm.generation ∧ row.orphaned = false
    · rw [ite_eq_left owns] at refVal
      obtain ⟨a, b, run', -, hSome⟩ :=
        TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel rel r).2.1
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run'.symm.trans runs)
      have len0 : row.recv_buffer.len.val = 0 := by
        by_contra pos
        have wf := (row_wf_of_rel rel read).2.1
        have cap : 0 < ((bufLaw laws).view row.recv_buffer.storage).length := by have := wf.2.1; omega
        have htot : (first.val ++ second.val).length = row.recv_buffer.len.val := by
          rw [(hSome row read).1 owns, TcpLayerTopDataRecv.ringBytes_length _ _ wf]
        have hRun := (TcpEffect.readable_effect mem s nm (first, second)).mp run'
        cases hRun with
        | missing hNamed =>
          have live := (TcpEffect.named_effect mem s nm (some row)).mpr (.live read owns)
          cases Library.ok_inj (hNamed.symm.trans live)
        | live hNamed hReady =>
          have live := (TcpEffect.named_effect mem s nm (some row)).mpr (.live read owns)
          obtain rfl := Option.some.inj (Library.ok_inj (hNamed.symm.trans live))
          rw [TcpEffect.ready_of_eq] at hReady
          cases (TcpEffect.front_effect _ _ _ _ _).mp hReady with
          | empty _ hz => exact pos (by rw [hz]; rfl)
          | whole _ _ _ _ _ =>
            have hsec : second.val.length = 0 := rfl
            rw [List.length_append, hsec, Nat.add_zero, empty] at htot
            exact pos htot.symm
          | split view _ _ _ toEnd _ _ =>
            obtain rfl := Library.ok_inj (((bufLaw laws).as_ref row.recv_buffer.storage).symm.trans view)
            have start := wf.2.2.1 cap
            obtain ⟨tail, cut, _, size⟩ := Library.ok_of_spec
              (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
                ({ start := row.recv_buffer.start } : core.ops.range.RangeFrom Usize)
                ((bufLaw laws).view row.recv_buffer.storage) (Nat.le_of_lt start))
            rw [Library.ok_inj ((show _ = ok _ from toEnd).symm.trans cut)] at empty
            have : tail.val.length = ((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.start.val := size
            rw [empty] at this; omega
      have notPos : ¬ row.recv_buffer.len > 0#usize := by intro h; exact Nat.ne_of_gt h len0
      rw [ite_eq_right notPos] at refVal
      unfold readEnd TcpEffect.receiveEnd at refVal
      have hFinFalse : row.incarnation.recv.fin = false := by
        cases hf : row.incarnation.recv.fin
        · rfl
        · simp [hf] at refVal
      have hNotClosed : row.incarnation.state ≠ .Closed := by
        intro hc
        simp [hFinFalse, hc] at refVal
        cases row.incarnation.ended <;> simp at refVal
      have hNum : nm.generation ≠ 0#u64 := by
        obtain ⟨-, _, base, -⟩ := rel
        obtain ⟨_, _, rows, -⟩ := base.witness
        have sl := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
        obtain ⟨_, _, hpos⟩ := active_of_open rows.rows sl hNotClosed
        rw [owns.1] at hpos
        intro h0; rw [h0] at hpos; exact absurd hpos (by decide)
      refine ⟨⟨hNum, row, read, owns.1, owns.2⟩, open_row_going rel read owns.1 hNotClosed,
        open_connectionLog rel read owns.1 hNotClosed fun _ _ _ _ _ going _ peerFin _ _ _ => ?_⟩
      refine ⟨going, Option.not_isSome_iff_eq_none.mp ?_⟩
      rw [← peerFin, hFinFalse]; decide
    · rw [ite_eq_right owns] at refVal; cases refVal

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
  obtain ⟨-, row, read, named, held⟩ := owns
  rw [row_ready_some read] at notReady
  have len0 : row.recv_buffer.len.val = 0 := by
    have hVal := Library.ok_inj notReady
    by_contra pos
    have : row.recv_buffer.len > 0#usize := Nat.pos_of_ne_zero pos
    simp [this] at hVal
  rw [row_may_recv_some read] at may
  have mayVal := Library.ok_inj may
  have notPos : ¬ row.recv_buffer.len > 0#usize := by intro h; exact Nat.ne_of_gt h len0
  simp only [notPos, decide_false, Bool.or_false] at mayVal
  have hOpen : row.incarnation.state ≠ .Closed := by
    cases st : row.incarnation.state <;> rw [st] at mayVal <;> simp at mayVal ⊢
  refine ⟨?_, open_row_going rel read named hOpen, ?_⟩
  · intro first second runs
    obtain ⟨a, b, run', -, hSome⟩ :=
      TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel rel r).2.1
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run'.symm.trans runs)
    have lenAll : (first.val ++ second.val).length = 0 := by
      rw [(hSome row read).1 ⟨named, held⟩, TcpLayerTopDataRecv.ringBytes_length _ _ (row_wf_of_rel rel read).2.1, len0]
    exact List.append_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero lenAll)
  · refine open_connectionLog rel read named hOpen fun _ c log _ _ going state _ _ _ _ => ⟨going, ?_⟩
    unfold StateReads at state
    cases st : row.incarnation.state <;> rw [st] at mayVal state <;> try cases mayVal
    · exact Option.not_isSome_iff_eq_none.mp (by rw [state.2.2]; decide)
    · exact Option.not_isSome_iff_eq_none.mp (by rw [state.2.2.2]; decide)
    · exact Option.not_isSome_iff_eq_none.mp (by rw [state.2.2.2]; decide)

/-- What `read_recv_at` answered on an owned row against `Tcp::readable` and `Tcp::read_refusal`. -/
theorem read_recv_at_outcome_top (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm) {out filled : Slice U8}
    {answer : core.result.Result (Usize × Bool) TcpError} {next : Tcp M Bf Rn Rw Ow}
    (ran : stream.Tcp.read_recv_at mem s nm.row out = ok (answer, next, filled)) :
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
  obtain ⟨-, row, read, named, held⟩ := owns
  obtain ⟨found, back, read', place⟩ := laws.rows.1 s.rows nm.row
  obtain rfl : found = some row := Library.ok_inj (read'.symm.trans read)
  have wf := (row_wf_of_rel rel read).2.1
  rcases Nat.eq_zero_or_pos row.recv_buffer.len.val with zero | unread
  · have hZero : row.recv_buffer.len = 0#usize := UScalar.eq_of_val_eq zero
    have hRun := read_recv_at_nothing place held hZero out
    obtain ⟨hAns, -⟩ := Library.ok_pair_inj (hRun.symm.trans ran)
    have hEmptyRuns : ∀ first second, stream.Tcp.readable mem s nm = ok (first, second) →
        first.val = [] ∧ second.val = [] := by
      intro first second runs
      obtain ⟨a, b, run', -, hSome⟩ :=
        TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel rel r).2.1
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run'.symm.trans runs)
      have lenAll : (first.val ++ second.val).length = 0 := by
        rw [(hSome row read).1 ⟨named, held⟩, TcpLayerTopDataRecv.ringBytes_length _ _ wf, zero]
      exact List.append_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero lenAll)
    refine ⟨fun e he => ?_, fun owes ho _ => ?_, fun count owes ho hpos => ?_⟩
    · rw [he] at hAns
      cases hEnd : readEnd row with
      | none => rw [hEnd] at hAns; cases hAns
      | some e' =>
        rw [hEnd] at hAns; obtain rfl := core.result.Result.Err.inj hAns
        exact ⟨by rw [read_refusal_nothing read named held hZero, hEnd], hEmptyRuns⟩
    · rw [ho] at hAns
      cases hEnd : readEnd row with
      | none => exact ⟨by rw [read_refusal_nothing read named held hZero, hEnd], hEmptyRuns⟩
      | some e' => rw [hEnd] at hAns; cases hAns
    · rw [ho] at hAns
      cases hEnd : readEnd row with
      | none =>
        rw [hEnd] at hAns
        obtain ⟨h0, -⟩ := Prod.mk.inj (core.result.Result.Ok.inj hAns)
        rw [← h0] at hpos; exact absurd hpos (by decide)
      | some e' => rw [hEnd] at hAns; cases hAns
  · rcases Nat.eq_zero_or_pos out.length with out0 | room
    · have hRun := read_recv_at_no_room place held unread out0
      obtain ⟨hAns, -⟩ := Library.ok_pair_inj (hRun.symm.trans ran)
      refine ⟨fun e he => by rw [he] at hAns; cases hAns, fun _ _ hpos => by omega,
        fun count owes ho hpos => ?_⟩
      rw [ho] at hAns
      obtain ⟨h0, -⟩ := Prod.mk.inj (core.result.Result.Ok.inj hAns)
      rw [← h0] at hpos; exact absurd hpos (by decide)
    · obtain ⟨f, s2, count0, written0, hReady, hCount, hWritten, hRun⟩ :=
        read_recv_at_ready (bufLaw laws) place held wf unread room
      rw [hRun] at ran
      obtain ⟨row1, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨hAns, hRest⟩ := Library.ok_pair_inj ran
      obtain ⟨-, hFilled⟩ := Prod.mk.inj hRest
      refine ⟨fun e he => by rw [he] at hAns; cases hAns,
        fun owes ho _ => ?_, fun count owes ho hpos => ?_⟩
      · rw [ho] at hAns
        obtain ⟨h0, -⟩ := Prod.mk.inj (core.result.Result.Ok.inj hAns)
        have : count0.val = 0 := by rw [h0]; rfl
        omega
      · rw [ho] at hAns
        obtain ⟨rfl, -⟩ := Prod.mk.inj (core.result.Result.Ok.inj hAns)
        subst hFilled
        refine ⟨by omega, fun first second runs => ?_⟩
        have hLive := (TcpEffect.readable_effect mem s nm (f, s2)).mpr
          (.live ((TcpEffect.named_effect mem s nm (some row)).mpr (.live read ⟨named, held⟩)) hReady)
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hLive.symm.trans runs)
        obtain ⟨a, b, run', -, hSome⟩ :=
          TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel rel r).2.1
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run'.symm.trans runs)
        have hTot : (first.val ++ second.val).length = row.recv_buffer.len.val := by
          rw [(hSome row read).1 ⟨named, held⟩, TcpLayerTopDataRecv.ringBytes_length _ _ wf]
        refine ⟨?_, by omega⟩
        rw [hWritten, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]

/-- On an unowned slot (absent, orphaned, or fresh closed row), `read_recv_at` only refuses with
`ConnectionDoesNotExist`. -/
theorem read_recv_at_unowned_err (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {slot : Usize} (unowned : RowUnowned mem s slot) {out filled : Slice U8} {err : TcpError}
    {next : Tcp M Bf Rn Rw Ow}
    (ran : stream.Tcp.read_recv_at mem s slot out = ok (.Err err, next, filled)) :
    err = .ConnectionDoesNotExist := by
  obtain ⟨found, back, read, place⟩ := laws.rows.1 s.rows slot
  cases found with
  | none =>
    have hAbs := read_recv_at_absent place (fun _ h => nomatch h) out
    exact (core.result.Result.Err.inj (Library.ok_pair_inj (hAbs.symm.trans ran)).1).symm
  | some row =>
    rcases unowned row read with hOrph | ⟨hClosed, hGen0⟩
    · have hAbs := read_recv_at_absent place (fun _ h => by cases h; exact hOrph) out
      exact (core.result.Result.Err.inj (Library.ok_pair_inj (hAbs.symm.trans ran)).1).symm
    · cases hOrph : row.orphaned with
      | true =>
        have hAbs := read_recv_at_absent place (fun _ h => by cases h; exact hOrph) out
        exact (core.result.Result.Err.inj (Library.ok_pair_inj (hAbs.symm.trans ran)).1).symm
      | false =>
        obtain ⟨-, _, base, -⟩ := rel
        obtain ⟨_, _, rows, -⟩ := base.witness
        have sl := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
        obtain ⟨hZero, hFinFalse, hEndNone⟩ := (rows.2.ends slot row sl).fresh hClosed hGen0
        have hRun := read_recv_at_nothing place hOrph hZero out
        have hReadEnd : readEnd row = some .ConnectionDoesNotExist := by
          unfold readEnd TcpEffect.receiveEnd
          rw [hFinFalse, hClosed, hEndNone]
          rfl
        rw [hReadEnd] at hRun
        exact (core.result.Result.Err.inj (Library.ok_pair_inj (hRun.symm.trans ran)).1).symm

end ReadFacts

end TcpTop
