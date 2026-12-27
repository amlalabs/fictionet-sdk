import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Frame.BindingKept
import TcpLayer.Lemmas.Frame.Events

/-! # The passive binding past a quiet reaction

A quiet reaction (`QuietEntry`: congestion, cwndReduced, lossDetected or an urgent report)
appended after an arrival is no user call and opens nothing: the record's last OPEN and its
await are the ones before, so `passive_binding_sync` of a row that keeps its listener port and
bound address carries over it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoSameAckReact

open TcpLayerTopFrame
open TcpLayerTopDataGeneralGoReact (reactCall)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- The urgent report and the quiet reaction calls of record `nm` open nothing. -/
theorem nonOpen_urgent_react (nm t : Nat) (u : Option Nat) (rs : List (Entry Msg))
    (hrs : ∀ e ∈ rs, QuietEntry e) :
    ∀ h0 ∈ toHostLog ((match u with
        | none => []
        | some n => [.queueReport nm t (.urgent n)] : List (CallsEv Msg)) ++
        rs.map (reactCall nm)), NonOpenOf nm h0 := by
  intro h0 member
  rw [toHostLog_append, TcpLayerTopDataGeneralGoReact.toHostLog_reactCalls] at member
  rcases List.mem_append.mp member with urgent | reaction
  · cases u with
    | none => cases urgent
    | some n =>
      rw [show toHostLog [CallsEv.queueReport nm t (.urgent n) (Message := Msg)] =
          [HostEv.conn nm ⟨none, none, .entry (.report t (.urgent n))⟩] from rfl,
        List.mem_singleton] at urgent
      subst urgent
      exact ⟨_, rfl, rfl⟩
  · obtain ⟨e, inRs, rfl⟩ := List.mem_map.mp reaction
    refine ⟨_, rfl, ?_⟩
    rcases hrs e inRs with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl

/-- `passive_binding_sync` past a quiet reaction whose calls open nothing. -/
theorem passive_binding_sync_quiet {l rest : List (CallsEv Msg)} {nm nm' : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {es : List (Entry Msg)}
    (h : Fld.passive_binding_sync.holds deviceMtu lwB lwE l nm' row inc)
    (hes : ∀ e ∈ es, QuietEntry e)
    (hrest : ∀ h0 ∈ toHostLog rest, NonOpenOf nm h0) :
    Fld.passive_binding_sync.holds deviceMtu lwB lwE (l ++ rest) nm' row
      (Inc.appendOwn inc (es.map Ev.entry)) :=
  passive_binding_sync_kept h
    (by rw [appendOwn_entries, TcpLayerTopDataGeneralGoLog.entries_map_entry])
    (fun e he t c same => by
      subst same
      rcases hes _ he with (⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h)
    rfl rfl
    (by rw [toHostLog_append]; exact awaitsAt_append_nonOpen hrest)

end TcpLayerTopDataGeneralGoSameAckReact
