import TcpLayer.Effect.Conn.EcnStateOff
import TcpLayer.Effect.Conn.IncarnationEmpty
import TcpLayer.Effect.Conn.ResetClosedInPlace
import TcpLayer.Effect.Conn.SettingsDefault
import TcpLayer.Effect.Tcp.New
import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Top.Wake.PutOffOnly

/-! # A new TCP put nothing off

Its rows are emptied and it owes no reset, whatever the memory held that it was given. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopStart TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

private theorem emptied_plain {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row emptied : conn.Conn B E} (run : conn.Conn.reset_closed_in_place bR bM eR eM row = ok emptied) :
    PlainRow emptied := by
  rw [conn.Conn.reset_closed_in_place_eq, conn.Incarnation.EMPTY_eq] at run
  obtain ⟨_, empty, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, empty⟩ := Library.bind_ok_inv empty
  obtain ⟨_, -, empty⟩ := Library.bind_ok_inv empty
  cases Library.ok_inj empty
  iterate 5 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  constructor <;> simp [conn.Settings.DEFAULT_eq, conn.EcnState.OFF_eq, PlainReset]

theorem PutOffOnly.start (laws : TcpStorageLaws mem) {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {new s : Tcp M Bf Rn Rw Ow}
    (made : Tcp.new mem config arenas key = ok (some new)) (installed : InstallsCookieKey mem new s cookieKey) {t : Nat}
    {Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop} : PutOffOnly mem t Q s := by
  obtain ⟨-, -, ⟨count, counted, -⟩, -, -, _, emptied, rfl⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  obtain ⟨counts, rows⟩ := reset_rows_spec laws.rows counted emptied
  rw [installs_eq installed rfl rfl]
  refine .none_ ⟨count, counts⟩ ⟨fun i row read => ?_, fun _ ⟨_, _, _, lt, _⟩ => absurd lt (Nat.not_lt_zero _)⟩ rfl
  have inside : i.val < count.val := lt_of_not_ge fun past =>
    nomatch Library.ok_inj ((laws.rows.2.2.1 _ count i counts past).symm.trans read)
  obtain ⟨_, -, run⟩ := rows i inside row read
  exact emptied_plain run

#print axioms PutOffOnly.start

end TcpTop
