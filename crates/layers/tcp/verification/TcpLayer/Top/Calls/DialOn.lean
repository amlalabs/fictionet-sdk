import TcpLayer.Top.Calls.NameOver
import TcpLayer.Top.Calls.SegmentRan

/-! # An active OPEN and what came for it

`DialOn mem s l nm pair n seq window`: what stands of the active OPEN `nm` at a host `s` with the log `l`. The OPEN of a
name stays (`DialOn.step`), its record ran no more segments than came (`DialOn.ran`), and while a row holds its
connection open its SYN is among what the record sent (`DialOn.sent`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.Lookup TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}
  {pair : Lookup.Pair Address} {n k seq window : Nat} {row : conn.Conn Bf Rn}

/-- The log has the active OPEN `nm` between the two sockets of `pair`. At most `n` segments and ICMP errors came for
it. Its SYN went out with the sequence number `seq` and the window `window`, or no row holds its connection open. -/
structure DialOn (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (l : List TcpSettleEv) (nm : TcpName)
    (pair : Lookup.Pair Address) (n seq window : Nat) : Prop where
  opened : ∃ ends t b route, .conn (tcpNameId nm) ⟨ends, some (.active pair.localSocket.port pair.remoteSocket),
    .entry (.user t (.openActive (some pair.localSocket.address) b route))⟩ ∈ toHostLog (project l)
  heard : (subLog (tcpNameId nm) (toHostLog (project l))).countP (Heard ·.ev) ≤ n
  syn : NameClosed mem s nm ∨ ∃ y tx more, .conn (tcpNameId nm) y ∈ toHostLog (project l) ∧
    y.ev = .entry (.sent tx more) ∧ tx.seg.header.flags.syn = true ∧ tx.seg.header.seq = UInt32.ofNat seq ∧
    tx.seg.header.window.toNat = window

theorem DialOn.step (on : DialOn mem s l nm pair n seq window) (kept : NameKept mem s s' nm)
    (came : (subLog (tcpNameId nm) (toHostLog (project es))).countP (Heard ·.ev) ≤ k) :
    DialOn mem s' (l ++ es) nm pair (n + k) seq window := by
  have joined : toHostLog (project (l ++ es)) = toHostLog (project l) ++ toHostLog (project es) := by
    rw [project_append, toHostLog_append]
  refine ⟨?_, ?_, ?_⟩ <;> rw [joined]
  · obtain ⟨ends, t, b, route, opened⟩ := on.opened
    exact ⟨ends, t, b, route, List.mem_append_left _ opened⟩
  · rw [TcpLayerTopRecoverable.subLog_append, List.countP_append]
    exact Nat.add_le_add on.heard came
  · exact on.syn.imp kept.closed fun ⟨y, tx, more, entry, syn⟩ => ⟨y, tx, more, List.mem_append_left _ entry, syn⟩

theorem DialOn.named (on : DialOn mem s l nm pair n seq window) :
    tcpNameId nm ∈ HostForm.names (toHostLog (project l)) :=
  let ⟨_, _, _, _, opened⟩ := on.opened
  mem_names_of_conn_mem opened

theorem DialOn.ran (on : DialOn mem s l nm pair n seq window)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) :
    (rxs (ranIn (toHostLog (project l)) (tcpNameId nm))).length ≤ n := by
  obtain ⟨_, _, _, _, opened⟩ := on.opened
  exact (heard_ran (dial_shaped rel opened)).trans on.heard

theorem DialOn.unheard (on : DialOn mem s l nm pair 0 seq window)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) :
    rxs (ranIn (toHostLog (project l)) (tcpNameId nm)) = [] :=
  List.length_eq_zero_iff.mp (Nat.le_zero.mp (on.ran rel))

theorem DialOn.sent (on : DialOn mem s l nm pair n seq window) (slot : SlotSome mem s nm.row row)
    (same : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed) :
    ∃ tx, .sent tx ∈ ranIn (toHostLog (project l)) (tcpNameId nm) ∧ tx.seg.header.flags.syn = true ∧
      tx.seg.header.seq = UInt32.ofNat seq ∧ tx.seg.header.window.toNat = window := by
  obtain ⟨y, tx, more, entry, sent, syn⟩ := on.syn.resolve_left fun closed => open_ (closed row slot same)
  exact ⟨tx, List.mem_filterMap.mpr ⟨_, mem_entries (.inl sent)
    (List.mem_map_of_mem (f := Tagged.ev) (mem_subLog_of_entry entry)), rfl⟩, syn⟩

end TcpTop
