import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.TcpRulesOfCode
import TcpLayer.Top.Calls.IoReadAnswers

/-! # What TCP's rows say, in the words of the text

The relation of TCP at the settings and the records of the run (`tcpRel_of_reached`), what it says of a connection as
`ConnectionNow` says it, and the octets `Tcp::readable` shows as the ones a RECEIVE may give.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open StackAcceptJoin (HoldsSettings)

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat} {s : Settings} {r : Records}

/-- `TcpTop.TcpRel` at the settings `s` and records `r` from `PublicReached`, `RecordsOf` and
`HoldsSettings`. -/
theorem tcpRel_of_reached (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : HoldsSettings s m) :
    TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey
      s.cookieKey s.mtu (tcpAtMtu before.sockets.tcp.host s.mtu) r.tcpLog r.tcpEvents := by
  rw [base.tcp, base.tcpKey, base.cookieKey, base.mtu, records.tcpLog, records.tcpEvents]
  exact reached.tcp.1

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

/-- Lift `TcpTop.readable_receivable` to `Receivable codeOffsets s r nm octets`. -/
theorem receivable_of_readable {set : p.TcpTable}
    (rel : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey
      s.cookieKey s.mtu (tcpAtMtu set.host s.mtu) r.tcpLog r.tcpEvents) {nm : TcpName} {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      set.host nm = ok (first, second))
    {octets : List U8} (pref : octets <+: first.val ++ second.val) (some_ : octets ≠ []) :
    Receivable codeOffsets s r nm octets := by
  have runs' : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu set.host s.mtu) nm = ok (first, second) := runs
  obtain ⟨count, countVal, steps, data, out, taken, kept⟩ :=
    TcpTop.readable_receivable rel runs' pref some_
  refine ⟨count, countVal, steps, data, out, taken, ?_⟩
  rw [tcpRules_code]; exact kept

/-- Every `Receivable` list on an owned row is a prefix of `Tcp::readable`'s two runs. -/
theorem readable_prefix_of_receivable {set : p.TcpTable}
    (rel : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey
      s.cookieKey s.mtu (tcpAtMtu set.host s.mtu) r.tcpLog r.tcpEvents) {nm : TcpName}
    (owns : TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst set.host nm)
    {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      set.host nm = ok (first, second))
    {octets : List U8} (may : Receivable codeOffsets s r nm octets) :
    octets <+: first.val ++ second.val := by
  obtain ⟨count, countVal, steps, data, out, taken, kept⟩ := may
  rw [tcpRules_code] at kept
  have pref := TcpTop.readable_prefix_of_kept rel owns runs kept
  rw [countVal, taken] at pref
  exact pref

/-- On an owned row whose `Tcp::readable` runs are both empty, `NoneWaits` holds. -/
theorem noneWaits_of_empty_readable {set : p.TcpTable}
    (rel : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey
      s.cookieKey s.mtu (tcpAtMtu set.host s.mtu) r.tcpLog r.tcpEvents) {nm : TcpName}
    (owns : TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst set.host nm)
    {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      set.host nm = ok (first, second))
    (empty : first.val = [] ∧ second.val = []) :
    NoneWaits codeOffsets s r nm := by
  intro octets some_ may
  have pref := readable_prefix_of_receivable rel owns runs may
  rw [empty.1, empty.2, List.nil_append] at pref
  exact some_ (List.prefix_nil.mp pref)

#print axioms tcpRel_of_reached
#print axioms receivable_of_readable
#print axioms noneWaits_of_empty_readable

end StackAccept
