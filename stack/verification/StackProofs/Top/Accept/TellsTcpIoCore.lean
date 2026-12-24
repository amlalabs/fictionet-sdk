import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.BaseAsAsked
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.TcpRulesOfCode
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicTcpReportReads
import StackProofs.Top.Glue.PollPublicTcpSplitSendRoom
import TcpLayer.Top.Calls.IoReadAnswers
import TcpLayer.Top.Calls.IoSendAnswers

/-! # Shared helpers for the send and receive arms of `TellsTcp`

Bridges `PublicReached`, `RecordsOf`, `BaseAsAsked` and `ProgramOf` to the boundary facts in
`TcpLayer.Top.Calls.IoReadAnswers` and `TcpLayer.Top.Calls.IoSendAnswers` without referencing any
internal TCP layer module or declaration.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpError TcpState)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r : Records}

/-- Two prefixes of the same list agree (one is a prefix of the other). -/
theorem agree_of_prefixes {a b c : List U8} (ha : a <+: c) (hb : b <+: c) : Agree a b := by
  by_cases h : a.length ≤ b.length
  · left
    rw [List.prefix_iff_eq_take] at ha hb ⊢
    rw [ha, hb, List.take_take, Nat.min_eq_left h]
  · right
    rw [List.prefix_iff_eq_take] at ha hb ⊢
    rw [ha, hb, List.take_take, Nat.min_eq_left (Nat.le_of_not_ge h)]

/-- `TcpTop.TcpRel` at the settings `s` and records `r` from `PublicReached`, `RecordsOf` and
`BaseAsAsked`. -/
theorem tcpRel_of_reached (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) :
    TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey
      s.cookieKey s.mtu (tcpAtMtu before.sockets.tcp.host s.mtu) r.tcpLog r.tcpEvents := by
  rw [base.tcp, base.tcpKey, base.cookieKey, base.mtu, records.tcpLog, records.tcpEvents]
  exact reached.tcp

/-- Lift `TcpTop.ConnectionLog` to `ConnectionNow codeOffsets s r nm P`. -/
theorem connectionNow_of_log {nm : TcpName} {P : Inc fictionet_interface_datagrams.IcmpMessage →
    List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage) → Prop}
    (log : TcpTop.ConnectionLog s.tcp s.tcpKey s.cookieKey s.mtu r.tcpLog nm P) :
    ConnectionNow codeOffsets s r nm P := by
  obtain ⟨cs, c, clog, inNames, reads, now, first, hp⟩ := log
  refine ⟨cs, c, clog, inNames, ?_, now, ?_, hp⟩
  · rw [tcpHost_code, codeOffsets_cookie]; exact reads
  · intro syn rest syns
    obtain ⟨hmss, hws⟩ := first syn rest syns
    exact ⟨hmss, fun h => .inl (hws h)⟩

/-- `Tcp::readable` always succeeds on a reached TCP state. -/
theorem readable_ok (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (nm : TcpName) :
    ∃ first second, fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second) :=
  TcpTop.readable_ok (tcpRel_of_reached reached records base) nm

/-- Lift `TcpTop.readable_receivable` to `Receivable codeOffsets s r nm octets`. -/
theorem receivable_of_readable (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) {nm : TcpName} {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    {octets : List U8} (pref : octets <+: first.val ++ second.val) (some_ : octets ≠ []) :
    Receivable codeOffsets s r nm octets := by
  have rel := tcpRel_of_reached reached records base
  have runs' : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu before.sockets.tcp.host s.mtu) nm = ok (first, second) := runs
  obtain ⟨count, countVal, steps, data, out, taken, kept⟩ :=
    TcpTop.readable_receivable rel runs' pref some_
  refine ⟨count, countVal, steps, data, out, taken, ?_⟩
  rw [tcpRules_code]; exact kept

/-- Every `Receivable` list on an owned row is a prefix of `Tcp::readable`'s two runs. -/
theorem readable_prefix_of_receivable (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) {nm : TcpName}
    (owns : TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    {octets : List U8} (may : Receivable codeOffsets s r nm octets) :
    octets <+: first.val ++ second.val := by
  have rel := tcpRel_of_reached reached records base
  obtain ⟨count, countVal, steps, data, out, taken, kept⟩ := may
  rw [tcpRules_code] at kept
  have pref := TcpTop.readable_prefix_of_kept rel owns runs kept
  rw [← countVal, taken] at pref
  exact pref

/-- On an owned row whose `Tcp::readable` runs are both empty, `NoneWaits` holds. -/
theorem noneWaits_of_empty_readable (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) {nm : TcpName}
    (owns : TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    (empty : first.val = [] ∧ second.val = []) :
    NoneWaits codeOffsets s r nm := by
  intro octets some_ may
  have pref := readable_prefix_of_receivable reached records base owns runs may
  rw [empty.1, empty.2, List.nil_append] at pref
  exact some_ (List.prefix_nil.mp pref)

/-- Any prefix of `Tcp::readable`'s two runs agrees with `g.shown handle`. -/
theorem agree_with_shown (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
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
    exact agree_of_prefixes pref (readable_prefix_of_receivable reached records base owns runs may)

/-- When `NoneWaits` holds for `g.nm handle = some nm`, `g.shown handle = []`. -/
theorem shown_nil_of_noneWaits (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} {nm : TcpName} (hasNm : g.nm handle = some nm)
    (none_ : NoneWaits codeOffsets s r nm) : g.shown handle = [] := by
  by_contra hShown
  obtain ⟨nm', hasNm', may⟩ := program.shown handle hShown
  obtain rfl : nm' = nm := Option.some.inj (hasNm'.symm.trans hasNm)
  exact none_ (g.shown handle) hShown may

/-- `sockets.tcp_data.recv_error` maps every `TcpError` to a matching `RecvError` under `endOf`. -/
theorem endOf_recv_error {e : TcpError} {re : sockets.tcp.RecvError}
    (mapped : sockets.tcp_data.recv_error e = ok re) : endOf re e := by
  unfold sockets.tcp_data.recv_error at mapped
  cases e <;> obtain rfl := Library.ok_inj mapped <;> simp [endOf]

/-- `recv_error` names an end of the connection, never an unknown handle or a wait. -/
theorem recv_error_ends {e : TcpError} {re : sockets.tcp.RecvError} (mapped : sockets.tcp_data.recv_error e = ok re) :
    re ≠ .InvalidHandle ∧ re ≠ .WouldBlock := by
  unfold sockets.tcp_data.recv_error at mapped
  cases e <;> obtain rfl := Library.ok_inj mapped <;> exact ⟨nofun, nofun⟩

/-- When `read_refusal` returns `some e` on an owned empty row, `ReceiveRefused` holds for
`recv_error e`. -/
theorem receiveRefused_of_read_refusal (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) {handle : sockets.TcpHandle} {nm : TcpName}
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
  refine .over re nm e hasNm (noneWaits_of_empty_readable reached records base owns runs empty)
    ⟨1#usize, by decide, steps, data, out, rfl, ?_⟩ (endOf_recv_error mapped)
  rw [tcpRules_code]; exact kept

/-- When `TcpSockets.listens` returns `true` on an owned row, `ReceiveRefused` holds for
`.InvalidState`. -/
theorem receiveRefused_of_listen (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) {handle : sockets.TcpHandle} {nm : TcpName}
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
    (noneWaits_of_empty_readable reached records base owns runs (hEmpty first second runs))
    ⟨1#usize, by decide, steps, data, out, rfl, ?_⟩ (by simp [endOf])
  rw [tcpRules_code]; exact kept

/-- When `read_refusal` returns `none` on an empty `Tcp::readable`, `NoneYet` holds. -/
theorem noneYet_of_read_refusal_none (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} {nm : TcpName} (hasNm : g.nm handle = some nm)
    {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    (empty : first.val = [] ∧ second.val = [])
    (noRefusal : fictionet_layer_tcp.stream.Tcp.read_refusal p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok none) :
    NoneYet codeOffsets s r g handle nm := by
  have rel := tcpRel_of_reached reached records base
  obtain ⟨owns, hLog⟩ := TcpTop.read_refusal_none_log rel runs empty.1 noRefusal
  have hNoneWaits := noneWaits_of_empty_readable reached records base owns runs empty
  exact ⟨shown_nil_of_noneWaits program hasNm hNoneWaits, hNoneWaits, connectionNow_of_log hLog⟩

/-- If every RFC reading has `ended = false` and `userEnded = false`, then `g.over handle = none`. -/
theorem g_over_none_of_not_ended (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} {nm : TcpName} (hasNm : g.nm handle = some nm)
    (openAll : ∀ ds, HostReads (tcpLocalConfigOf s.tcp.receive_bytes s.mtu) s.tcpKey 0 tcpEndpointConfig
        (toHostLog (TcpLayerTopJoin.project r.tcpLog)) ds (tcpCookieTags s.cookieKey) →
      ∀ c log, current (ds (tcpNameId nm))
          (subLog (tcpNameId nm) (toHostLog (TcpLayerTopJoin.project r.tcpLog))).length = some (c, log) →
        ended (proj (entries log)) = false ∧ TcpTop.userEndedLog log = false) :
    g.over handle = none := by
  by_contra hOver
  obtain ⟨cs, c, log, -, reads, now, -, hEnded⟩ := program.over handle nm hOver hasNm
  rw [tcpHost_code, codeOffsets_cookie] at reads
  obtain ⟨hNotEnded, hNotUser⟩ := openAll cs reads c log now
  rcases hEnded with h1 | h2
  · rw [hNotEnded] at h1; cases h1
  · change TcpTop.userEndedLog log = true at h2
    rw [hNotUser] at h2; cases h2

/-- The place a handle was found at is its row. -/
theorem place_of_selected {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (selected : StackGlue.Poll.TcpEntryAt p.tcp before.sockets.tcp handle slot entry) :
    UScalar.cast .Usize handle.row = slot :=
  UScalar.eq_of_val_eq ((handleRow_val handle.row).trans selected.row.symm)

/-- `recv_name` reads the connection the program knows for the handle. -/
theorem recv_name_says (program : ProgramOf codeOffsets s before g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {slot : Usize} {answer : core.result.Result TcpName sockets.tcp.RecvError}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot))
    (ran : sockets.tcp_data.TcpSockets.recv_name p.tcp before.sockets.tcp slot = ok answer) :
    g.nm handle = match answer with | .Ok nm => some nm | .Err _ => none := by
  obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of row
  obtain ⟨entries, read, at_⟩ := selected.read
  have named := (program.tcp handle entry (tcpNamed_of_selected minted selected)).nm
  have place := place_of_selected selected
  unfold sockets.tcp_data.TcpSockets.recv_name sockets.tcp.TcpSockets.name_at at ran
  simp only [read, Std.bind_ok, core.slice.Slice.get, at_] at ran
  cases opened : entry.opened with
  | none =>
    simp only [opened, Std.bind_ok] at ran
    obtain rfl := Library.ok_inj ran
    rw [named, opened, Option.map_none]
  | some generation =>
    simp only [opened, Std.bind_ok] at ran
    obtain rfl := Library.ok_inj ran
    rw [named, opened, place, Option.map_some]

/-- The row a handle was found at has the generation of the connection the program knows for the handle, or 0 if it
opened none. -/
theorem StandsWith.found (stands : StandsWith codeOffsets s n before m g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {slot : Usize}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) :
    (g.nm handle = none ∧ ∀ held, fictionet_core.layer.Rows.row
      p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before.sockets.tcp.host.rows slot = ok (some held) → held.generation = 0#u64) ∨
    ∃ nm, g.nm handle = some nm ∧ nm.row = slot ∧ ∀ held, fictionet_core.layer.Rows.row
      p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before.sockets.tcp.host.rows slot = ok (some held) → held.generation = nm.generation := by
  obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of row
  have sock := stands.program.tcp handle entry (tcpNamed_of_selected minted selected)
  have place := place_of_selected selected
  obtain ⟨entries, read, here⟩ := selected.read
  obtain ⟨⟨rows, counted, -⟩, -⟩ := stands.program.tcpPlaces
  unfold sockets.tcp.TcpSockets.rows fictionet_layer_tcp.Tcp.memory at counted
  simp only [lift, Std.bind_ok] at counted
  have numbered held there := stands.table.named entries read slot entry held here sock.named
    (TcpLayerTopJoin.slotSome_of_read p.storage.tcpLayer ⟨rows, counted⟩ there)
  cases opened : entry.opened with
  | none =>
    rw [opened] at numbered
    exact .inl ⟨by rw [sock.nm, opened, Option.map_none], numbered⟩
  | some generation =>
    rw [opened] at numbered
    exact .inr ⟨⟨slot, generation⟩, by rw [sock.nm, opened, place, Option.map_some], rfl, numbered⟩

/-- The connection a handle names still has its row, numbered with its name and not released.

AN OPEN FACT: nothing here proves it of a run. The number is proved (`StandsWith.found`); open are that the row is
there, that the number is not 0 and that the row is not released. A theorem that takes it is not proved of a run for
the answers it takes it for. -/
def HoldsItsRow (set : p.Sockets) (handle : sockets.TcpHandle) : Prop :=
  ∀ entry generation, TcpNamed set handle entry → entry.opened = some generation →
    TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host
      ⟨UScalar.cast .Usize handle.row, generation⟩

theorem HoldsItsRow.owns {handle : sockets.TcpHandle} (holds : HoldsItsRow before.sockets handle)
    (program : ProgramOf codeOffsets s before g r) (minted : handle.tag ≠ 0#u64) {slot : Usize} {nm : TcpName}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot))
    (has : g.nm handle = some nm) :
    TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm := by
  obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of row
  have named := tcpNamed_of_selected minted selected
  rw [(program.tcp handle entry named).nm] at has
  obtain ⟨generation, opened, rfl⟩ := Option.map_eq_some_iff.mp has
  exact holds entry generation named opened

/-- `userCalls` of a single in-place TCP host call. -/
theorem userCalls_single_inl (call : fictionet_interface_streams.tcp.TcpHostCall) (data : Slice U8)
    (answer : fictionet_interface_streams.tcp.TcpHostAnswer) (out : List U8) :
    userCalls (tcpHostEvents [(.inl (call, data), .inl (answer, out))]) =
      [userCallOf call data answer out] := rfl

end StackAccept
