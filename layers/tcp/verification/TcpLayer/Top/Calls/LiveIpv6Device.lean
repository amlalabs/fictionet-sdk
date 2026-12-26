import TcpLayer.Lemmas.NothingLeft.OpenRow
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.RecordEveryReading

/-! # The device MTU of a live IPv6 connection -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

/-- A live IPv6 connection with a TCB has a device that supports IPv6. -/
theorem live_ipv6_device {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {mtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : TcpRel mem laws config key cookieKey mtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes mtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    (begun : phase c.agreed (proj (entries log)) ≠ .start ∨ activeOpen log = true)
    {destination : BitVec 128} (six : c.pair.remoteSocket.address = .v6 destination) :
    mtu = 0#u32 ∨ 1280 ≤ mtu.val := by
  obtain ⟨last, rfl⟩ := last_now reads named now_
  obtain ⟨_, _, inv, _⟩ := rel
  obtain ⟨_, own, rows, _⟩ := inv.witness
  obtain ⟨_, row, _, active, rfl, four, -⟩ :=
    TcpLayerNothingLeft.row_of_open inv.toRel own rows.rows reads named (List.mem_of_getLast? last)
      live (TcpLayerNothingLeft.holds_tcb live begun)
  have same := congrArg (·.tcbs) (recordAt_same_reading inv.toRel own rows.rows reads named)
  rw [Uniq.recordAt_tcbs (reads.1 _ named) last,
    TcpLayerTopHandshakeArriveDispatch.recordAt_tcb own rows.rows active.1 four] at same
  have pair : c.pair = endsToPair row.ends := by
    unfold Uniq.tcbsOf at same
    rw [show ended c.proto = false from live] at same
    simp only [Bool.false_eq_true, ↓reduceIte] at same
    split at same
    · split at same
      · cases same
      · split at same <;> simp_all
    · simpa using same
  have device := active.2.2.2.v6_device four
  rw [pair] at six
  cases network : row.ends.network with
  | V4 => simp [endsToPair, network] at six
  | V6 => simpa [TcpEffect.V6Device, network, tcpV6Device] using device

#print axioms live_ipv6_device

end TcpTop
