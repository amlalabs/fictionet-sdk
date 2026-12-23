import TcpLayer.Effect.Tcp.InUse
import TcpLayer.Effect.Tcp.New
import TcpLayer.Effect.Tcp.SetCookieKey
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec

/-! A new TCP host, its device MTU and its cookie key set or not, is not in use. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp Machines.Storage

set_option autoImplicit false

namespace TcpLayerTopStart

variable {M B E R O : Type} (mem : memory.Memory M B E R O)

theorem tcp_new_not_in_use (rows : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {cfg : memory.Config} {arenas : memory.Arenas M B E R O} {key : Std.Array U8 32#usize}
    {tcp : fictionet_layer_tcp.Tcp M B E R O}
    (new : fictionet_layer_tcp.Tcp.new mem cfg arenas key = ok (some tcp)) :
    stream.Tcp.in_use mem tcp = ok false := by
  obtain ⟨-, -, ⟨count, counted, -⟩, -, -, ⟨table, reset, rfl⟩⟩ :=
    (TcpEffect.Tcp.new_some _ _ _ _ _).mp new
  obtain ⟨countRead, cleared⟩ := reset_rows_spec rows counted reset
  refine (TcpEffect.Tcp.in_use_false_iff mem rows countRead).mpr ⟨rfl, fun i row inside present => ?_⟩
  obtain ⟨_, _, clear⟩ := cleared i inside row present
  obtain ⟨state, _, _, _, _, _, noReset, _, _, _, _, unread, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, ⟨fin, ended⟩, _⟩ := reset_closed_in_place_spec _ _ _ _ _ _ clear
  exact (TcpEffect.Conn.in_use_false_iff _ _ _ _ row).mpr ⟨state, noReset, unread, fin, Or.inl ended⟩

theorem set_device_mtu_in_use (tcp : fictionet_layer_tcp.Tcp M B E R O) (mtu : U32) :
    stream.Tcp.in_use mem { tcp with device_mtu := mtu } = stream.Tcp.in_use mem tcp :=
  TcpEffect.Tcp.in_use_congr mem rfl rfl

/-- `Tcp::set_cookie_key` answers, keeps the rows, and does not change whether the host is in use. -/
theorem set_cookie_key_in_use (tcp : fictionet_layer_tcp.Tcp M B E R O) (key : fictionet_core.entropy.CookieKey) :
    ∃ keyed, fictionet_layer_tcp.Tcp.set_cookie_key mem tcp key = ok keyed ∧ keyed.rows = tcp.rows ∧
      stream.Tcp.in_use mem keyed = stream.Tcp.in_use mem tcp :=
  ⟨_, TcpEffect.set_cookie_key_eq mem tcp key, rfl, TcpEffect.Tcp.in_use_congr mem rfl rfl⟩

end TcpLayerTopStart
