import RfcFormTcpReading
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Recv.LiveReceive
import TcpLayer.Lemmas.Data.Rfc.EndpointTraceUntimedSnocDataUser
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.User.Helpers.DataUserPreservesSync
import TcpLayer.Lemmas.Data.User.Helpers.LiveDataUserStepInvs
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Data.User.Kept
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.Recv.ClosedAnswer
import TcpLayer.Lemmas.Data.Recv.ClosedConsume
import TcpLayer.Lemmas.Data.User.Closed.Step
import TcpLayer.Inv.TopInv.RowDefs.RowEnd

/-! # RECEIVE on a CLOSED row

`closed_receive`: the host answers a RECEIVE on a connection that has ended from its row, the
answer is logged on the record, and the invariant holds after. The unread octets come first;
then the FIN, or how the connection ended, the same every time (`closed_row_answer`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataRfc TcpLayerTopDataKept
open TcpLayerTopDataRelOnTime TcpLayerTopDataUserHelpers
open TcpLayerTopDataUserClosed

set_option autoImplicit false

namespace TcpLayerTopDataRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
variable {M Bf Rn Rw Ow : Type}

/-- The host after a call that wrote row `at_` and moved the host clock to `clock`. -/
structure WroteRow (mem : memory.Memory M Bf Rn Rw Ow) (s s' : Tcp M Bf Rn Rw Ow) (clock : U64)
    (at_ : Usize) : Prop where
  clock : s'.clock = clock
  owed : s'.owed = s.owed
  start : s'.owed_start = s.owed_start
  len : s'.owed_len = s.owed_len
  key : s'.key = s.key
  turn : s'.turn = s.turn
  reports : s'.reports_owed = s.reports_owed
  advice : s'.advice_owed = s.advice_owed
  mask : s'.deferred_mask = s.deferred_mask
  deferred : s'.deferred_at = s.deferred_at
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  other : ∀ i, i ≠ at_ →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i
  generation : s'.generation = s.generation
  cookies : s'.cookies = s.cookies
  cookieMtu : s'.cookie_ack_mtu = s.cookie_ack_mtu
  deviceMtu : s'.device_mtu = s.device_mtu

/-- The octets of the ring, one at a time, as the log has them. -/
theorem tcpOcts_take_getD {B : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B)
    (wf : RingWf lw r) {n i : Nat} (inside : n ≤ r.len.val) (lt : i < n) :
    (tcpOcts ((ringBytes lw r).take n)).getD i 0 = ringByteAt lw r i := by
  have stored : 0 < (lw.view r.storage).length := by have := wf.2.1; omega
  have length : (ringBytes lw r).length = r.len.val := ringSlice_length _ _ _ stored
  have at_ := (ringByteAt_eq_of_ringBytes_getElem? lw r wf (by omega : i < r.len.val)).2
  rw [← at_, tcpOcts_getD _ _ (by rw [List.length_take, length]; omega),
    tcpOcts_getD _ _ (by rw [length]; omega), List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt lt]

theorem ringBytes_length {B : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B)
    (wf : RingWf lw r) : (ringBytes lw r).length = r.len.val := by
  by_cases stored : 0 < (lw.view r.storage).length
  · exact ringSlice_length _ _ _ stored
  · have zero := (wf.2.2.2 (by omega)).2
    show (ringSlice _ _ r.len.val).length = _
    rw [zero, ringSlice_zero, List.length_nil]

/-- The unread octets after the first `n` were given. -/
theorem ringByteAt_dropped {B : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} (lw : PoolProofs.Lawful bR bM) {old new : ring.Ring B}
    (wf : RingWf lw old) (wf' : RingWf lw new) {n k : Nat}
    (bytes : ringBytes lw new = (ringBytes lw old).drop n)
    (len : new.len.val = old.len.val - n) (lt : k < new.len.val) :
    ringByteAt lw new k = ringByteAt lw old (n + k) := by
  rw [← (ringByteAt_eq_of_ringBytes_getElem? lw new wf' lt).2,
    ← (ringByteAt_eq_of_ringBytes_getElem? lw old wf (by omega : n + k < old.len.val)).2, bytes]
  unfold tcpOcts
  rw [List.map_drop, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A CLOSED row that answers a RECEIVE with an end answers with the one it records. -/
theorem told_of_refusal {Bf Rn : Type} {row : conn.Conn Bf Rn} {e : user.CallError}
    {te : fictionet_interface_streams.tcp.TcpError} {why : CallError}
    (closed : row.state = .Closed) (refusal : TcpEffect.receiveRefusal row = some e)
    (converted : tcp_error_of e = ok te) (matches_ : tcpErrorMatches te why)
    (isEnd : why.isEnd = true) : row.incarnation.ended.bind endError = some why := by
  unfold TcpEffect.receiveRefusal TcpEffect.receiveEnd at refusal
  rw [show row.incarnation.state = .Closed from closed] at refusal
  rw [TcpEffect.tcp_error_of_eq] at converted
  cases e <;> obtain rfl := Library.ok_inj converted <;>
    cases why <;> first
      | exact matches_.elim
      | (split at refusal
         · cases refusal
         · split at refusal
           · cases refusal
           · cases reason : row.incarnation.ended with
             | none => rw [reason] at refusal; cases refusal
             | some e' => rw [reason] at refusal; cases refusal; rfl)
      | cases isEnd

/-- The entry a RECEIVE on an ended connection logs fits its log. -/
theorem closed_entry_ok {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Msg)}
    {reopened : Bool} {offer : Nat → List (Option Bool)} {handed cookie : Bool} {t : Nat}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (pending : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (time : ∀ x ∈ tr, x.time ≤ t) (over : ended (proj tr) = true)
    {e : user.CallError} (answer : ClosedAnswerOk a tr (some e)) :
    ∃ why, (∀ te, tcp_error_of e = ok te → tcpErrorMatches te why) ∧
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.refused t (.receive []) why])
        reopened offer handed cookie := by
  have notLive : ¬ connectionLive a tr reopened = true := by
    unfold connectionLive
    rw [over, Bool.not_true, Bool.and_false]
    exact Bool.false_ne_true
  have entry (why : CallError) : IsDataUserEntry (.refused t (.receive []) why : Entry Msg) :=
    .inr (.inr (.inr ⟨t, [], why, rfl⟩))
  have named (te) (e' : user.CallError) (run : tcp_error_of e' = ok te) := run
  cases e with
  | ConnectionClosing =>
    refine ⟨.connectionClosing, ?_, endpointTraceUntimed_snoc_dataUser (entry _) trace pending time
      trivial trivial trivial ⟨.inr answer.1, answer.2⟩⟩
    intro te run
    rw [TcpEffect.tcp_error_of_eq] at run
    cases Library.ok_inj run
    trivial
  | ConnectionDoesNotExist =>
    refine ⟨.connectionDoesNotExist, ?_, endpointTraceUntimed_snoc_dataUser (entry _) trace pending
      time trivial trivial trivial ⟨notLive, answer⟩⟩
    intro te run
    rw [TcpEffect.tcp_error_of_eq] at run
    cases Library.ok_inj run
    trivial
  | ConnectionReset | ConnectionRefused | ConnectionTimedOut =>
    obtain ⟨why, is, report⟩ := answer
    cases is
    first
      | refine ⟨.connectionReset, ?_, endpointTraceUntimed_snoc_dataUser (entry _) trace pending time
          trivial trivial trivial report⟩
      | refine ⟨.connectionRefused, ?_, endpointTraceUntimed_snoc_dataUser (entry _) trace pending
          time trivial trivial trivial report⟩
      | refine ⟨.connectionTimedOut, ?_, endpointTraceUntimed_snoc_dataUser (entry _) trace pending
          time trivial trivial trivial report⟩
    intro te run
    rw [TcpEffect.tcp_error_of_eq] at run
    cases Library.ok_inj run
    trivial
  | _ =>
    obtain ⟨_, is, _⟩ := answer
    cases is

/-- A row that refuses a RECEIVE has nothing unread. -/
theorem ringBytes_of_refusal {Bf Rn : Type} {bR : core.convert.AsRef Bf (Slice U8)}
    {bM : core.convert.AsMut Bf (Slice U8)} {lw : PoolProofs.Lawful bR bM} {row : conn.Conn Bf Rn}
    (refusal : TcpEffect.receiveRefusal row ≠ none) : ringBytes lw row.recv_buffer = [] := by
  have zero : row.recv_buffer.len.val = 0 := by
    by_contra some_
    have positive : row.recv_buffer.len > 0#usize := Nat.pos_of_ne_zero some_
    exact refusal (by unfold TcpEffect.receiveRefusal; rw [ite_eq_left positive])
  show ringSlice _ _ row.recv_buffer.len.val = []
  rw [zero, ringSlice_zero]

/-- `out` is what the call hands back: its first `count` octets are the unread ones. The host's own call
consumes even no octets; a read in place that gives none leaves the row. -/
theorem closed_receive
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s2 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now now1 rowNow : U64} {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize}
    {data : Slice U8} {cs : Nat → List (Inc Msg)} {row : conn.Conn Bf Rn}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer} {out : List U8}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hnow1 : now1.val = max (callTime now) s.clock.val)
    (hslot : SlotSome mem s nm.row row) (owned : TcpEffect.ownsName row nm.generation)
    (closed : row.state = .Closed) (named : tcpNameId nm ∈ names (toHostLog l))
    (ends : RowEnd (bufLaw laws) row (cs (tcpNameId nm)))
    (wrote : WroteRow mem s s2 now1 nm.row)
    (later : row.now.val ≤ rowNow.val) (inClock : rowNow.val ≤ now1.val)
    (refused : ∀ e, TcpEffect.receiveRefusal row = some e →
      (∃ te, tcp_error_of e = ok te ∧ ans = .Refused te) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows nm.row =
        ok (some { row with now := rowNow }))
    (taken : TcpEffect.receiveRefusal row = none →
      ∃ n row', ans = .Received n ∧ n.val = min count.val row.recv_buffer.len.val ∧
        (n.val = 0 ∧ row' = { row with now := rowNow } ∨ user.Conn.consume mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := rowNow } n = ok row') ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows nm.row = ok (some row'))
    (given : out.take count.val = (ringBytes (bufLaw laws) row.recv_buffer).take count.val)
    (ended : TcpEffect.receiveRefusal row ≠ none → out = []) :
    ReceiveStep mem laws config key cookieKey deviceMtu s cs l h now nm
      (.ReceiveRead nm count, data) (ans, out) s2 := by
  set t : Nat := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  set q : HostQ := ((.ReceiveRead nm count, data) : HostQ)
  have recordId : slotRecordId nm.row row = tcpNameId nm := by
    unfold slotRecordId tcpNameId; rw [owned.1]
  have numbered : row.generation ≠ 0#u64 := fun zero => by
    have positive := (hrows.gen_mono nm.row nm.generation named).1
    rw [← owned.1, zero] at positive
    exact absurd positive (by decide)
  have slotWf := hrows.slot_wf nm.row row hslot
  have record := hreads.1 (tcpNameId nm) named
  have nonempty : cs (tcpNameId nm) ≠ [] := by
    obtain ⟨⟨c, rest, is, _⟩, _⟩ := record
    rw [is]
    exact List.cons_ne_nil _ _
  obtain ⟨init, last, split⟩ := (List.eq_nil_or_concat (cs (tcpNameId nm))).resolve_left nonempty
  rw [List.concat_eq_append] at split
  have member : last ∈ cs (tcpNameId nm) := by rw [split]; simp
  have endOk : RowEndOk (bufLaw laws) row last := ends.against closed numbered last (by rw [split]; simp)
  have notOwned : ¬ ActiveRowOwns deviceMtu mem laws s l (tcpNameId nm) last := by
    rintro ⟨i, r0, hs, live, id0, _⟩
    have same : i = nm.row := congrArg fictionet_interface_streams.tcp.TcpName.row
      (tcpNameId_inj (a := { row := i, generation := r0.generation }) id0)
    subst same
    obtain ⟨_, _, _, h1⟩ := hs; obtain ⟨_, _, _, h2⟩ := hslot
    obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj (h1.symm.trans h2))
    exact live closed
  obtain ⟨over, ⟨_, _, _, _, _, pending, _⟩, _⟩ := hrows.closed_inc_ended _ named last member notOwned
  have trace : ∀ net, network last.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (tcpNameId nm)) deviceMtu) key net 0 tcpEndpointConfig
        last.agreed (entries last.log) last.start.isReopened
        (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
        (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (last.own.any Ev.isRebuilt) := by
    intro net known
    obtain ⟨net0, known0, _, trace0⟩ := record.2.2.2.2.2.2.2.2 last member
    rw [known] at known0
    obtain rfl := Option.some.inj known0
    exact trace0
  have time : ∀ x ∈ entries last.log, x.time ≤ t := by
    intro x listed
    have bound := inc_entries_time_le_of_host_le hreads hrel.clock_inv.host_time_le named last member x listed
    rw [hrel.clock_inv.clock_eq] at bound
    exact Nat.le_trans bound (latest_le_clock l now)
  have answer := closed_row_answer closed owned.2 endOk.closed
  have window := (hrows.pre_sync_clean nm.row row hslot).1 closed
  have hask : tcpReading.above (ups h) (.call q) = .call (tcpNameId nm) .receive := rfl
  have finish (ent : Entry Msg)
      (steps : [.host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)] =
        TcpLayerTopRowsInvPlus.receiveSteps mem s nm q t (ans, out)) (entry : IsDataUserEntry ent) (at_ : ent.time = t)
      (row' : conn.Conn Bf Rn) (buffer : ring.Ring Bf) (cold : conn.RecvCold) (mask : U8)
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows nm.row = ok (some row'))
      (shape : row' = closedRead row rowNow buffer cold mask) (sound : ColdMaskSound row')
      (deferred : mask.val &&& conn.COLD_DEFERRED.val = row.cold_mask.val &&& conn.COLD_DEFERRED.val)
      (storage : buffer.storage = row.recv_buffer.storage) (ring : RingWf (bufLaw laws) buffer)
      (shorter : buffer.len.val ≤ row.recv_buffer.len.val)
      (after : RowEnd (bufLaw laws) row' (init ++ [withEntry last ent]))
      (traced : ∀ net, network last.pair = some net →
        EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (tcpNameId nm)) deviceMtu) key net 0 tcpEndpointConfig
          last.agreed (entries last.log ++ [ent]) last.start.isReopened
          (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
          (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (last.own.any Ev.isRebuilt))
      (kept : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Allowed
          (l ++ [.host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)]) →
        Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
          (l ++ [.host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)])
          (h ++ [.above (.call q), .up (.answer (ans, out))]) ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t
          [.host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)]) :
      ReceiveStep mem laws config key cookieKey deviceMtu s cs l h now nm q
        (ans, out) s2 := by
    obtain ⟨allowed, clock', queue', reads', rows', notBefore', due', onTime⟩ :=
      closed_dataUser_step hrel.clock_inv hrel.host_queue hrel.kept.allowed.2.2.2.2.1
        hrel.kept.allowed.2.2.2.2.2.2 hreads hrows hnb hdue now now1 nm row row' init last ent
        entry hnow1 at_ hslot owned.1 closed split named endOk.not_back wrote.clock
        wrote.owed wrote.start wrote.len wrote.key wrote.turn wrote.reports wrote.advice wrote.mask
        wrote.deferred wrote.count wrote.other read shape later inClock sound deferred storage ring
        (by
          rw [storage]
          have runs := slotWf.early_runs
          exact ⟨runs.len_le, runs.apart, fun x listed =>
            ⟨(runs.within x listed).1, Nat.le_trans (runs.within x listed).2 (by omega)⟩⟩)
        traced wrote.generation wrote.cookies wrote.cookieMtu wrote.deviceMtu
    obtain ⟨keeps, timed⟩ := kept allowed
    refine ⟨_, steps,
      ⟨keeps, clock', queue', ⟨_, reads', rows', notBefore', due'⟩, ?_, ?_⟩, timed, onTime,
      ⟨_, reads', rows', notBefore', due', fun records => ?_⟩,
      fun e listed loud => on_record e listed loud⟩
    · exact hrel.only_logged.appendCalls (OnlyLogged.entry (by
        rcases entry with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl))
    · exact hrel.opened.appendCalls (NoOpenOrTimer.conn (by
        intro _ _ _ _ bad
        rcases entry with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          simp at bad)
        (by rcases entry with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl))
    · exact TcpLayerTopRowsInvPlus.recordsInv_gone records wrote.count wrote.other hslot read
        (by rw [shape]; show ¬ HasFourTuple row.state; rw [closed]; exact id)
        (fun n other => ite_eq_right (by rw [← recordId]; exact other))
        (fun _ => by
          rw [show slotRecordId nm.row row' = tcpNameId nm by rw [shape]; exact recordId,
            ite_eq_left rfl]
          exact after)
  cases refusal : TcpEffect.receiveRefusal row with
  | some e =>
    rw [refusal] at answer
    obtain ⟨⟨te, converted, rfl⟩, read⟩ := refused e refusal
    obtain ⟨net0, known0, _⟩ := record.2.2.2.2.2.2.2.2 last member
    obtain ⟨why, reason, _⟩ := closed_entry_ok (t := t) (trace net0 known0) pending time over answer
    refine finish (.refused t (.receive []) why) (.symm (TcpLayerTopRowsInvPlus.receiveSteps_refused
      (let ⟨_, _, _, read⟩ := hslot; read) owned numbered (reason te converted))) (.inr (.inr (.inr ⟨t, [], why, rfl⟩))) rfl
      { row with now := rowNow } row.recv_buffer row.incarnation.recv_cold row.incarnation.cold_mask
      read rfl ((hrows.cold_mask_sound nm.row row hslot)) rfl rfl slotWf.recv_ring (Nat.le_refl _)
      (.of_closed_refused (inc := last) (init := init) (split ▸ ends) closed numbered rfl rfl rfl rfl rfl rfl (withEntry_entries last _)
        (fun _ _ isEnd => told_of_refusal closed refusal converted (reason te converted) isEnd) rfl)
      ?_ ?_
    · intro net known
      obtain ⟨why', reason', traced⟩ :=
        closed_entry_ok (t := t) (trace net known) pending time over answer
      have same : why' = why := by
        have m := reason te converted
        have m' := reason' te converted
        cases te <;> cases why <;> first | exact m.elim | (cases why' <;> first | rfl | exact m'.elim)
      rwa [same] at traced
    · intro allowed
      rw [ended (by rw [refusal]; nofun)]
      exact kept_snoc_call_refused hrel.kept t q (tcpNameId nm) (.receive []) te why []
        (reason te converted) hask allowed
  | none =>
    rw [refusal] at answer
    obtain ⟨n, row', rfl, length, left, read⟩ := taken refusal
    have inside : n.val ≤ row.recv_buffer.len.val := by rw [length]; exact Nat.min_le_right _ _
    have keeps := endOk.closed.held answer.1 owned.2
    have octets : rcvdData last.agreed (proj (entries last.log)) =
      (receivedStream (entries last.log)).length + row.recv_buffer.len.val := keeps.octets
    have first : out.take n.val = (ringBytes (bufLaw laws) row.recv_buffer).take n.val := by
      have least : min n.val count.val = n.val := Nat.min_eq_left (by rw [length]; exact Nat.min_le_left _ _)
      rw [← least, ← List.take_take, given, List.take_take]
    rcases left with ⟨zero, rfl⟩ | consumed
    · refine finish (.user t (.receive (tcpOcts (out.take n.val)))) rfl (.inr (.inl ⟨t, _, rfl⟩)) rfl
        { row with now := rowNow } row.recv_buffer row.incarnation.recv_cold row.incarnation.cold_mask read rfl
        (hrows.cold_mask_sound nm.row row hslot) rfl rfl slotWf.recv_ring (Nat.le_refl _)
        (.of_closed_read (inc := last) (init := init) (split ▸ ends) closed numbered
          (by rw [zero, List.take_zero]; exact Nat.zero_add _)
          (fun k _ => by rw [zero, List.take_zero]; exact congrArg _ (Nat.zero_add k).symm)
          rfl rfl rfl rfl rfl (withEntry_entries last _)) (fun net known => ?_)
        fun allowed => kept_snoc_call_receive hrel.kept t nm count data out n allowed
      rw [zero, List.take_zero]
      exact endpointTraceUntimed_snoc_dataUser (.inr (.inl ⟨t, _, rfl⟩)) (trace net known) pending time (.inr answer)
        trivial ⟨by rw [octets]; exact Nat.le_add_right _ _, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩ trivial
    obtain ⟨buffer, cold, mask, run, ring, storage, len, dropped, deferred⟩ :=
      consume_closed mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) { row with now := rowNow } n closed
        slotWf.recv_ring window
    rw [run] at consumed
    obtain rfl := Library.ok_inj consumed
    have sound := (TcpLayerTopDataUser.user_consume_urgent_and_cold _ _ (bufLaw laws)
      { row with now := rowNow } _ n slotWf.recv_ring run (hrows.cold_mask_sound nm.row row hslot)).1
    have given : (tcpOcts ((ringBytes (bufLaw laws) row.recv_buffer).take n.val)).length = n.val := by
      rw [tcpOcts_length, List.length_take, ringBytes_length _ _ slotWf.recv_ring]
      exact Nat.min_eq_left inside
    refine finish (.user t (.receive (tcpOcts ((ringBytes (bufLaw laws) row.recv_buffer).take n.val))))
      (by rw [← first]; rfl) (.inr (.inl ⟨t, _, rfl⟩)) rfl _ buffer cold mask read rfl sound deferred storage ring
      (by rw [len]; exact Nat.sub_le _ _)
      (.of_closed_read (inc := last) (init := init) (split ▸ ends) closed numbered
        (by
          rw [given]
          change n.val + buffer.len.val = _
          rw [len]
          change n.val + (row.recv_buffer.len.val - min n.val row.recv_buffer.len.val) = _
          omega)
        (fun k lt => by
          rw [given]
          refine (ringByteAt_dropped (bufLaw laws) slotWf.recv_ring ring dropped len lt).trans ?_
          change ringByteAt _ _ (min n.val row.recv_buffer.len.val + k) = _
          rw [Nat.min_eq_left inside])
        rfl rfl rfl rfl rfl (withEntry_entries last _)) ?_ ?_
    · intro net known
      refine endpointTraceUntimed_snoc_dataUser (.inr (.inl ⟨t, _, rfl⟩)) (trace net known) pending
        time (.inr answer) trivial ?_ trivial
      refine ⟨by rw [given]; omega, fun i lt => ?_⟩
      rw [given] at lt
      rw [tcpOcts_take_getD (bufLaw laws) row.recv_buffer slotWf.recv_ring inside lt]
      exact keeps.bytes i (by omega)
    · intro allowed
      rw [← first] at allowed ⊢
      exact kept_snoc_call_receive hrel.kept t nm count data out n allowed

end TcpLayerTopDataRecv
