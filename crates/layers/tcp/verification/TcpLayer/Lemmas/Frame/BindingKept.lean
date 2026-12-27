import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Log.ReleasedIn

/-! # The binding clauses past entries that are no user calls

A step that appends only entries that are no user calls to a record's log, keeps the row's
listener port, bound address, released flag and recorded end, and leaves what the record's passive OPEN
awaits, keeps `passive_binding_sync` and `release_orphaned`: neither the record's last OPEN
nor a RELEASE changes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopFrame

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

theorem listens_of_entries_noUser {l l' : List (Ev Msg)} {es : List (Entry Msg)}
    (ent : entries l' = entries l ++ es) (hes : ∀ e ∈ es, ∀ t c, e ≠ .user t c) :
    listens l' = listens l := by
  unfold listens
  rw [ent, TcpLayerTopDataGeneralGoAdvCong.lastCall_append_noUser _ _ _ hes]

/-- `passive_binding_sync` past entries that are no user calls. -/
theorem passive_binding_sync_kept {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (h : Fld.passive_binding_sync.holds deviceMtu lwB lwE l nm row inc)
    (ent : entries inc'.log = entries inc.log ++ es) (hes : ∀ e ∈ es, ∀ t c, e ≠ .user t c)
    (port : row'.listener_port = row.listener_port) (bound : row'.bound = row.bound)
    (awaits : awaitsAt nm' (toHostLog l') = awaitsAt nm (toHostLog l)) :
    Fld.passive_binding_sync.holds deviceMtu lwB lwE l' nm' row' inc' := by
  dsimp only [Fld.holds] at h ⊢
  rw [listens_of_entries_noUser ent hes, awaits, port, bound]
  exact h

/-- `release_orphaned` past entries that are no user calls. -/
theorem release_orphaned_kept {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (h : Fld.release_orphaned.holds deviceMtu lwB lwE l nm row inc)
    (ent : entries inc'.log = entries inc.log ++ es) (hes : ∀ e ∈ es, ∀ t c, e ≠ .user t c)
    (orphaned : row'.orphaned = row.orphaned)
    (ended : row'.incarnation.ended = row.incarnation.ended) :
    Fld.release_orphaned.holds deviceMtu lwB lwE l' nm' row' inc' := by
  dsimp only [Fld.holds] at h ⊢
  rw [TcpLayerLogReleased.releasedIn_of_entries_noUser ent hes, orphaned, ended]
  exact h

end TcpLayerTopFrame
