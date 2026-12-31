import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Accept.TcpReadable
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicTcpReportReads
import TcpLayer.Top.Calls.IoSendAnswers

/-! # Shared helpers for the send and receive arms of `TellsTcp`

Bridges `PublicReached`, `RecordsOf`, `HoldsSettings` and `ProgramOf` to the boundary facts in
`TcpLayer.Top.Calls.IoReadAnswers` and `TcpLayer.Top.Calls.IoSendAnswers` without referencing any
internal TCP layer module or declaration.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpError TcpState)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open StackAcceptJoin (HoldsSettings)

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r : Records}

/-- Two prefixes of the same list agree (one is a prefix of the other). -/
theorem agree_of_prefixes {a b c : List U8} (ha : a <+: c) (hb : b <+: c) : Agree a b :=
  List.prefix_or_prefix_of_prefix ha hb

theorem ConnectionNow.mono {o : Offsets} {nm : TcpName} {P Q : Inc fictionet_interface_datagrams.IcmpMessage →
    List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage) → Prop}
    (now : ConnectionNow o s r nm P) (weaker : ∀ c log, P c log → Q c log) : ConnectionNow o s r nm Q := by
  obtain ⟨cs, c, log, named, reads, at_, took, holds⟩ := now
  exact ⟨cs, c, log, named, reads, at_, took, weaker c log holds⟩

/-- The TCP layer reads "past LISTEN" of a log as the program does. -/
theorem pastListen_log (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) :
    pastListen log = TcpTop.pastListenLog log := by
  refine congrArg (_ || List.any _ ·) (funext fun e => ?_)
  cases e with
  | user _ call => cases call <;> rfl
  | _ => rfl

/-- And so "takes data from its user". -/
theorem takesData_log (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) :
    takesData log = TcpTop.takesDataLog log := by
  unfold takesData; rw [pastListen_log]; rfl

/-- `Tcp::readable` always succeeds on a reached TCP state. -/
theorem readable_ok (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : HoldsSettings s m) (nm : TcpName) :
    ∃ first second, fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second) :=
  TcpTop.readable_ok (tcpRel_of_reached reached records base) nm

/-- Any prefix of `Tcp::readable`'s two runs agrees with `g.shown handle`. -/
theorem agree_with_shown (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : HoldsSettings s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} {nm : TcpName} (hasNm : g.nm handle = some nm)
    (owns : TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    {octets : List U8} (pref : octets <+: first.val ++ second.val) :
    Agree octets (g.shown handle) := by
  by_cases hShown : g.shown handle = []
  · right; rw [hShown]; exact List.nil_prefix
  · obtain ⟨nm', hasNm', may⟩ := program.shown handle hShown
    obtain rfl : nm' = nm := Option.some.inj (hasNm'.symm.trans hasNm)
    rcases may with may | ⟨none_, -⟩
    · exact agree_of_prefixes pref
        (readable_prefix_of_receivable (tcpRel_of_reached reached records base) owns runs may)
    · obtain rfl : octets = [] := by
        by_contra some_
        exact none_ octets some_ (receivable_of_readable (tcpRel_of_reached reached records base) runs pref some_)
      exact .inl List.nil_prefix

/-- Where nothing waits on a connection that is not over, the program was shown nothing it did not take. -/
theorem shown_nil_of_noneWaits (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} {nm : TcpName} (hasNm : g.nm handle = some nm)
    (none_ : NoneWaits codeOffsets s r nm)
    (going : TcpTop.StillGoing s.tcp s.tcpKey s.cookieKey s.mtu r.tcpLog nm) : g.shown handle = [] := by
  by_contra hShown
  obtain ⟨nm', hasNm', may⟩ := program.shown handle hShown
  obtain rfl : nm' = nm := Option.some.inj (hasNm'.symm.trans hasNm)
  rcases may with may | ⟨-, cs, c, log, -, reads, now, -, over⟩
  · exact none_ (g.shown handle) hShown may
  · rw [tcpHost_code, codeOffsets_cookie] at reads
    exact nomatch (going cs reads c log now).symm.trans over

/-- `sockets.tcp_data.recv_error` maps every `TcpError` to a matching `RecvError` under `endOf`. -/
theorem endOf_recv_error {e : TcpError} {re : sockets.tcp.RecvError}
    (mapped : sockets.tcp_data.recv_error e = ok re) : endOf re e := by
  unfold sockets.tcp_data.recv_error at mapped
  cases e <;> obtain rfl := Library.ok_inj mapped <;> simp [endOf]

/-- When `read_refusal` returns `some e` on an owned empty row, `ReceiveRefused` holds for
`recv_error e`. -/
theorem receiveRefused_of_read_refusal (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : HoldsSettings s m) {handle : sockets.TcpHandle} {nm : TcpName}
    (hasNm : g.nm handle = some nm)
    (owns : TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    (empty : first.val = [] ∧ second.val = [])
    {e : TcpError} {re : sockets.tcp.RecvError}
    (refusal : fictionet_layer_tcp.stream.Tcp.read_refusal p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (some e))
    (mapped : sockets.tcp_data.recv_error e = ok re) (count : Option Usize) :
    ReceiveRefused codeOffsets s r g handle count re := by
  have rel := tcpRel_of_reached reached records base
  obtain ⟨steps, data, out, kept⟩ := TcpTop.read_refusal_answers rel refusal
  refine .over re nm e hasNm (noneWaits_of_empty_readable rel owns runs empty)
    ⟨1#usize, by decide, steps, data, out, rfl, ?_⟩ (endOf_recv_error mapped)
  rw [tcpRules_code]; exact kept

/-- When `TcpSockets.listens` returns `true` on an owned row, `ReceiveRefused` holds for
`.InvalidState`. -/
theorem receiveRefused_of_listen (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : HoldsSettings s m) {handle : sockets.TcpHandle} {nm : TcpName}
    (hasNm : g.nm handle = some nm)
    (owns : TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    (listens : sockets.tcp_data.TcpSockets.listens p.tcp before.sockets.tcp nm.row = ok true)
    (count : Option Usize) :
    ReceiveRefused codeOffsets s r g handle count .InvalidState := by
  have hState : fictionet_layer_tcp.stream.Tcp.row_state p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm.row = ok (some .Listen) := by
    unfold sockets.tcp_data.TcpSockets.listens at listens
    obtain ⟨st, hst, listens⟩ := Library.bind_ok_inv listens
    cases st with
    | none => cases Library.ok_inj listens
    | some s0 =>
      cases s0 <;> simp at listens
      exact hst
  have rel := tcpRel_of_reached reached records base
  obtain ⟨hEmpty, steps, data, out, kept⟩ := TcpTop.listen_refusal_answers rel owns hState
  refine .over .InvalidState nm .InsufficientResources hasNm
    (noneWaits_of_empty_readable rel owns runs (hEmpty first second runs))
    ⟨1#usize, by decide, steps, data, out, rfl, ?_⟩ (by simp [endOf])
  rw [tcpRules_code]; exact kept

/-- When `read_refusal` returns `none` on an empty `Tcp::readable`, `NoneYet` holds. -/
theorem noneYet_of_read_refusal_none (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : HoldsSettings s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} {nm : TcpName} (hasNm : g.nm handle = some nm)
    {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    (empty : first.val = [] ∧ second.val = [])
    (noRefusal : fictionet_layer_tcp.stream.Tcp.read_refusal p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok none) :
    NoneYet codeOffsets s r g handle nm := by
  have rel := tcpRel_of_reached reached records base
  obtain ⟨owns, going, hLog⟩ := TcpTop.read_refusal_none_log rel runs empty.1 noRefusal
  have hNoneWaits := noneWaits_of_empty_readable rel owns runs empty
  exact ⟨shown_nil_of_noneWaits program hasNm hNoneWaits going, hNoneWaits, connectionNow_of_log hLog⟩

/-- A read that found no octet is refused: the connection listens, gives no more octets, or has none yet. -/
theorem receiveRefused_of_empty (stands : StandsWith codeOffsets s n before m g r) {handle : sockets.TcpHandle}
    {nm : TcpName} (hasNm : g.nm handle = some nm) {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    (empty : first.val = [] ∧ second.val = []) {e : sockets.tcp.RecvError}
    (asked : sockets.tcp_data.TcpSockets.recv_empty p.tcp before.sockets.tcp nm = ok e) :
    ReceiveRefused codeOffsets s r g handle none e := by
  have owns := stands.program.row_owns stands.table hasNm
  unfold sockets.tcp_data.TcpSockets.recv_empty at asked
  obtain ⟨listens, heard, asked⟩ := Library.bind_ok_inv asked
  cases listens with
  | true =>
    obtain rfl := Library.ok_inj asked
    exact receiveRefused_of_listen stands.reached stands.records stands.holds hasNm owns runs heard none
  | false =>
    obtain ⟨refusal, read, asked⟩ := Library.bind_ok_inv asked
    cases refusal with
    | none =>
      obtain rfl := Library.ok_inj asked
      exact .none_ nm hasNm (noneYet_of_read_refusal_none stands.reached stands.records stands.holds stands.program
        hasNm runs empty read)
    | some why =>
      exact receiveRefused_of_read_refusal stands.reached stands.records stands.holds hasNm owns runs empty read asked none

/-- If every RFC reading has `ended = false` and `userEnded = false`, then `g.over handle = none`. -/
theorem g_over_none_of_not_ended (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} {nm : TcpName} (hasNm : g.nm handle = some nm)
    (openAll : ∀ ds, HostReads (tcpNamedConfigOf (s.tcp.after r.tcpLog).receive_bytes s.mtu) s.tcpKey 0 tcpEndpointConfig
        (toHostLog (TcpLayerTopJoin.project r.tcpLog)) ds (tcpCookieTags s.cookieKey) →
      ∀ c log, current (ds (tcpNameId nm))
          (subLog (tcpNameId nm) (toHostLog (TcpLayerTopJoin.project r.tcpLog))).length = some (c, log) →
        ended (proj (entries log)) = false ∧ TcpTop.userEndedLog log = false) :
    g.over handle = none := by
  by_contra hOver
  obtain ⟨_, hOver⟩ := Option.ne_none_iff_exists'.mp hOver
  obtain ⟨cs, c, log, -, reads, now, -, hEnded⟩ := program.over handle nm hOver hasNm
  rw [tcpHost_code, codeOffsets_cookie] at reads
  obtain ⟨hNotEnded, hNotUser⟩ := openAll cs reads c log now
  rcases hEnded with h1 | ⟨-, h2⟩
  · rw [hNotEnded] at h1; cases h1
  · change TcpTop.userEndedLog log = true at h2
    rw [hNotUser] at h2; cases h2

/-- `recv_name` reads the connection the program knows for the handle. -/
theorem recv_name_says (program : ProgramOf codeOffsets s before g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {slot : Usize} {answer : core.result.Result TcpName sockets.tcp.RecvError}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot))
    (ran : sockets.tcp_data.TcpSockets.recv_name p.tcp before.sockets.tcp slot = ok answer) :
    g.nm handle = match answer with | .Ok nm => some nm | .Err _ => none := by
  unfold sockets.tcp_data.TcpSockets.recv_name at ran
  rw [program.tcp_name_at minted row, Std.bind_ok] at ran
  cases has : g.nm handle <;> rw [has] at ran <;> obtain rfl := Library.ok_inj ran <;> rfl

/-- The row a handle was found at is owned by the connection the program knows for the handle, or, if it opened
none, has generation 0. -/
theorem StandsWith.found (stands : StandsWith codeOffsets s n before m g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {slot : Usize}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) :
    (g.nm handle = none ∧ ∀ held, fictionet_core.layer.Rows.row
      p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before.sockets.tcp.host.rows slot = ok (some held) → held.generation = 0#u64) ∨
    ∃ nm, g.nm handle = some nm ∧ nm.row = slot ∧
      TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm := by
  obtain ⟨es, entry, read, here, -, inUse, connection⟩ := stands.program.tcp_row minted row
  cases opened : entry.opened with
  | some generation =>
    rw [opened, Option.map_some] at connection
    exact .inr ⟨_, connection, rfl, stands.program.row_owns stands.table connection⟩
  | none =>
    rw [opened, Option.map_none] at connection
    refine .inl ⟨connection, fun held there => ?_⟩
    obtain ⟨seat, at_⟩ := stands.table.seated.row es read slot entry here
    have kept := stands.table.named es read slot entry seat here inUse at_
    obtain ⟨_, _, _, place⟩ := at_
    obtain rfl := Option.some.inj (Library.ok_inj (place.symm.trans there))
    rw [opened] at kept
    exact kept.generation

/-- The row a handle was found at. It is held for the connection the program knows for the handle, or no OPEN has named
it and the handle has none. -/
theorem StandsWith.row_at (stands : StandsWith codeOffsets s n before m g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {slot : Usize}
    (at_ : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) :
    ∃ row, fictionet_core.layer.Rows.row
        p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        before.sockets.tcp.host.rows slot = ok (some row) ∧
      (g.nm handle = none ∧ TcpEffect.Unopened row ∨
        g.nm handle = some ⟨slot, row.generation⟩ ∧ row.generation ≠ 0#u64 ∧ row.orphaned = false) := by
  rcases stands.found minted at_ with ⟨none_, zero⟩ | ⟨nm, has, rfl, numbered, row, read, same, owned⟩
  · obtain ⟨es, e, read, here, -⟩ := stands.program.tcp_row minted at_
    obtain ⟨row, there⟩ := stands.table.seated.row es read slot e here
    have place := there.choose_spec.2.2
    exact ⟨row, place, .inl ⟨none_, stands.reached.tcpLive.unopened slot row there (zero row place)⟩⟩
  · rw [← same] at numbered
    exact ⟨row, read, .inr ⟨by rw [has, same], numbered, owned⟩⟩

/-- `recv_slice` wrote as many octets as it says. -/
theorem StandsWith.read_size (stands : StandsWith codeOffsets s n before m g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {out filled : Slice U8} {at_ count : Usize} {owes : Bool}
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (read : fictionet_layer_tcp.stream.Tcp.read_recv_at p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host
      before.sockets.tcp.now at_ out = ok (.Ok (count, owes), host, filled)) :
    (filled.val.take count.val).length = count.val := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  rcases stands.found minted row with ⟨-, unnamed⟩ | ⟨nm, -, rfl, owns⟩
  · exact nomatch TcpTop.read_recv_at_unnamed (mtu := before.sockets.tcp.host.device_mtu) rel unnamed read
  obtain ⟨first, second, runs⟩ := readable_ok stands.reached stands.records stands.holds nm
  obtain ⟨-, -, octets⟩ := TcpTop.read_recv_at_outcome_top (mtu := before.sockets.tcp.host.device_mtu) rel owns read
  rcases Nat.eq_zero_or_pos count.val with zero | some_
  · simp [zero]
  obtain ⟨is, held⟩ := (octets count owes rfl some_).2 _ _ runs
  rw [is, List.length_take]
  omega

/-- `userCalls` of a single in-place TCP host call. -/
theorem userCalls_single_inl (call : fictionet_interface_streams.tcp.TcpHostCall) (data : Slice U8)
    (answer : fictionet_interface_streams.tcp.TcpHostAnswer) (out : List U8) :
    userCalls (tcpHostEvents [(.inl (call, data), .inl (answer, out))]) =
      [userCallOf call data answer out] := rfl

end StackAccept
