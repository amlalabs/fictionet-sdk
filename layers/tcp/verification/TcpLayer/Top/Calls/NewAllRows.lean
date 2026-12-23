import TcpLayer.Lemmas.Reads.NewTotal
import TcpLayer.Lemmas.Start.KeyedStart

/-! # The configured number of connections is a lower bound

`Tcp::new` refuses fewer rows than `config.connections` and uses every row it is given. So the host it
gives is also the one it gives for a configuration that asks for all of them. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem new_all_rows (laws : TcpLayerTopInv.TcpStorageLaws mem) {config : memory.Config}
    {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {made host : Tcp M Bf Rn Rw Ow} (new : Tcp.new mem config arenas key = ok (some made))
    (installed : TcpLayerTopStart.InstallsCookieKey mem made host cookieKey) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok n ∧
      Tcp.new mem { config with connections := n } arenas key = ok (some made) := by
  have run := (TcpEffect.Tcp.new_some _ _ _ _ _).mp new
  obtain ⟨n, counted, _⟩ := run.rows_enough
  obtain ⟨table, reset, eq⟩ := run.rows
  obtain ⟨after, _⟩ := TcpLayerTopStart.reset_rows_spec laws.rows counted reset
  have rows : host.rows = table := by
    subst eq
    rw [TcpLayerTopStart.installs_eq installed rfl rfl]
  obtain ⟨_, checked, fits⟩ := buffers_fit_answers laws config counted
  obtain ⟨_, checked', fits'⟩ := buffers_fit_answers laws { config with connections := n } counted
  cases Library.ok_inj (checked.symm.trans run.buffers)
  -- What a row must hold does not depend on how many connections are asked for.
  obtain ⟨pop, all⟩ := fits.mp rfl
  obtain rfl := fits'.mpr ⟨pop, fun m counted i below row read =>
    let fit := all m counted i below row read
    ⟨fit.receive, fit.send, fit.early, fit.sacked⟩⟩
  exact ⟨n, by rw [rows]; exact after, (TcpEffect.Tcp.new_some _ _ _ _ _).mpr
    { run with rows_enough := ⟨n, counted, le_refl n⟩, buffers := checked' }⟩

#print axioms new_all_rows

end TcpTop
