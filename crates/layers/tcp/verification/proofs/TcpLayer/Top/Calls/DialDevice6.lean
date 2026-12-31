import TcpLayer.Lemmas.NothingLeft.OpenRow
import TcpLayer.Top.Calls.DialNow

/-! # IPv6 runs on the device of a connection that was opened over IPv6

TCP opens a connection over IPv6 only on a device whose MTU is 1280 octets or more, or not known. So a connection of an
active OPEN over IPv6 that goes on and has sent its SYN is on such a device (`TcpRel.dial_device6`). -/

open Aeneas.Std (U8 U32)
open fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem TcpRel.dial_device6 (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm t : Nat}
    {pair : Option (Lookup.Pair Address)} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : .conn nm ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈
      toHostLog (project l))
    {a : BitVec 128} (six : remote.address = .v6 a) {cs : Nat → List (Inc Msg)} {c : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    (last : (cs nm).getLast? = some c) (live : ended c.proto = false) {tx : Tx} (sent : tx ∈ txs c.proto)
    (syn : tx.seg.isSyn = true) : deviceMtu = 0#u32 ∨ 1280 ≤ deviceMtu.val := by
  have begun : phase c.agreed c.proto ≠ .start := fun start => by
    have ours : tx.seg ∈ ourSyns c.proto := List.mem_filter.mpr ⟨List.mem_map_of_mem sent, syn⟩
    have none_ := Uniq.phase_eq_start_iff c.agreed c.proto
    simp [start, Uniq.isStartPhase, List.ne_nil_of_mem ours] at none_
  obtain ⟨own, inc, reads₀, rows, last₀, opens⟩ := dial_last rel opened
  obtain ⟨-, _, base, -⟩ := rel
  have named := mem_names_of_conn_mem opened
  obtain ⟨at_, row, _, active, rfl, four, -⟩ := TcpLayerNothingLeft.row_of_open base.toRel reads₀ rows reads named
    (List.mem_of_getLast? last) live (TcpLayerNothingLeft.holds_tcb live (.inl begun))
  obtain rfl := Option.some.inj (last₀.symm.trans active.latest)
  have matched := active.2.2.2
  have opens := opens.resolve_left (Bool.eq_false_iff.mp matched.not_ended)
  have ends := (log_of_active reads₀ (base.opened.first _) (rows.listen_start_clean _ named)
    (TcpLayerCookie.mem_subLog_of_conn_mem' opened) _ (List.mem_of_getLast? last₀)).resolve_right
      fun quiet => quiet_log quiet.1 quiet.2 opens
  have device := matched.v6_device four
  have remote_ := congrArg (·.remoteSocket.address) ((matched.pair_eq four).trans ends)
  cases network : row.ends.network with
  | V4 => simp [endsToPair, network, six] at remote_
  | V6 => rw [network] at device; exact device

end TcpTop
