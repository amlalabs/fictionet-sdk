import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.BaseAsAsked
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.TcpRulesOfCode
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicTcpReportReads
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
    rcases may with may | ⟨none_, -⟩
    · exact agree_of_prefixes pref (readable_prefix_of_receivable reached records base owns runs may)
    · obtain rfl : octets = [] := by
        by_contra some_
        exact none_ octets some_ (receivable_of_readable reached records base runs pref some_)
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
  obtain ⟨owns, going, hLog⟩ := TcpTop.read_refusal_none_log rel runs empty.1 noRefusal
  have hNoneWaits := noneWaits_of_empty_readable reached records base owns runs empty
  exact ⟨shown_nil_of_noneWaits program hasNm hNoneWaits going, hNoneWaits, connectionNow_of_log hLog⟩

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

/-- A selected handle's `g.nm` agrees with `TcpSockets.recv_name` at its slot. -/
theorem recv_name_at_selected (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize}
    {entry : sockets.TcpEntry} (selected : StackGlue.Poll.TcpEntryAt p.tcp before.sockets.tcp handle slot entry)
    {answer : core.result.Result TcpName sockets.tcp.RecvError}
    (ran : sockets.tcp_data.TcpSockets.recv_name p.tcp before.sockets.tcp slot = ok answer) :
    (answer = .Err .InvalidState ∧ g.nm handle = none) ∨
    ∃ nm, answer = .Ok nm ∧ nm.row = slot ∧ g.nm handle = some nm := by
  obtain ⟨entries, read, at_⟩ := selected.read
  have hSock := program.tcp handle entry (tcpNamed_of_selected minted selected)
  have hSlotEq : UScalar.cast .Usize handle.row = slot :=
    UScalar.eq_of_val_eq ((handleRow_val handle.row).trans selected.row.symm)
  unfold sockets.tcp_data.TcpSockets.recv_name sockets.tcp.TcpSockets.name_at at ran
  simp only [read, Std.bind_ok, core.slice.Slice.get, at_] at ran
  cases hOpen : entry.opened with
  | none =>
    simp only [hOpen, Std.bind_ok] at ran
    obtain rfl := Library.ok_inj ran
    left; exact ⟨rfl, by rw [hSock.nm, hOpen]; rfl⟩
  | some gen =>
    simp only [hOpen, Std.bind_ok] at ran
    obtain rfl := Library.ok_inj ran
    right; exact ⟨⟨slot, gen⟩, rfl, rfl, by rw [hSock.nm, hOpen, hSlotEq]; rfl⟩

/-- `userCalls` of a single in-place TCP host call. -/
theorem userCalls_single_inl (call : fictionet_interface_streams.tcp.TcpHostCall) (data : Slice U8)
    (answer : fictionet_interface_streams.tcp.TcpHostAnswer) (out : List U8) :
    userCalls (tcpHostEvents [(.inl (call, data), .inl (answer, out))]) =
      [userCallOf call data answer out] := rfl

end StackAccept
