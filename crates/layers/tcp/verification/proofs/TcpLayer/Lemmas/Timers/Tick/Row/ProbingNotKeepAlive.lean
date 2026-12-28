import TcpLayer.Lemmas.Timers.Tick.Row.WindowWaitsOfProbing
import TcpLayer.Effect.Output.ProbingFinNotSent

/-! # A keep-alive of the log is a segment sent while the row does not probe

A segment of the keep-alive form (RFC 9293 section 3.8.4) with no text, sent with nothing
outstanding, is the probe of a closed window (`isWindowProbe`, RFC 9293 section 3.8.6.1)
exactly when the row probes one (output.rs `probing`): the log's window waits exactly then
(`windowWaits_true_of_probing`, `windowWaits_false_of_not_probing`). So the log counts it as
a keep-alive exactly when `idle_sent` (alive.rs) does. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickRow

/-- An empty keep-alive-form segment with nothing outstanding is a window probe of the log
exactly when the row probes. -/
theorem isWindowProbe_eq_probing {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {seg : Segment}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.incarnation.state)
    (hntw : row.incarnation.state ≠ conn.State.TimeWait)
    (past : ∀ at' : U64, row.incarnation.send.fin = conn.Fin.Sent at' →
      at'.val < row.incarnation.send.max.val)
    (acked : ∀ at' : U64, row.incarnation.send.fin = conn.Fin.Sent at' →
      at'.val < row.incarnation.send.una.val → row.send_buffer.len.val = 0)
    (hiss : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hmax : row.incarnation.send.max = row.incarnation.send.una)
    (hnext : row.incarnation.send.next = row.incarnation.send.una)
    (hka : keepAliveForm (sndState inc.agreed inc.proto) seg = true)
    (hempty : seg.data.length = 0) :
    isWindowProbe inc.agreed (entries inc.log) seg = TcpEffect.probing row := by
  have hmv : row.incarnation.send.max.val = row.incarnation.send.una.val := congrArg UScalar.val hmax
  have hnv : row.incarnation.send.next.val = row.incarnation.send.una.val := congrArg UScalar.val hnext
  cases hpr : TcpEffect.probing row with
  | false =>
    change (windowWaits inc.agreed (entries inc.log) &&
      keepAliveForm (sndState inc.agreed inc.proto) seg && seg.data.isEmpty) = false
    rw [windowWaits_false_of_not_probing hrm hft hntw hiss hmax hnext hpr]
    rfl
  | true =>
    have hnf := TcpEffect.fin_not_sent_of_probing hpr past acked (by omega)
    have hww := windowWaits_true_of_probing hrm hft hntw ⟨by omega, by omega⟩ hpr hnf
    have he : seg.data.isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr hempty
    change (windowWaits inc.agreed (entries inc.log) &&
      keepAliveForm (sndState inc.agreed inc.proto) seg && seg.data.isEmpty) = true
    rw [hww, hka, he]
    rfl

/-- The log counts a sent segment as a keep-alive (`keepAlivesUnanswered`,
`lastKeepAliveTime`) exactly when it has the keep-alive form `P` of the row and the row does
not probe a closed window, as `idle_sent` (alive.rs) counts it. -/
theorem keepAlive_counted_iff {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {seg : Segment}
    {P : Prop}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.incarnation.state)
    (past : ∀ at' : U64, row.incarnation.send.fin = conn.Fin.Sent at' →
      at'.val < row.incarnation.send.max.val)
    (acked : ∀ at' : U64, row.incarnation.send.fin = conn.Fin.Sent at' →
      at'.val < row.incarnation.send.una.val → row.send_buffer.len.val = 0)
    (hiff : keepAliveForm (sndState inc.agreed inc.proto) seg = true ↔ P)
    (hP : P → row.incarnation.state ≠ conn.State.TimeWait ∧
      row.incarnation.send.iss.val ≤ row.incarnation.send.una.val ∧
      row.incarnation.send.max = row.incarnation.send.una ∧
      row.incarnation.send.next = row.incarnation.send.una ∧ seg.data.length = 0) :
    (keepAliveForm (sndState inc.agreed inc.proto) seg &&
        !isWindowProbe inc.agreed (entries inc.log) seg) = true ↔
      (P ∧ TcpEffect.probing row = false) := by
  constructor
  · intro hkf
    have hka : keepAliveForm (sndState inc.agreed inc.proto) seg = true := by
      revert hkf; cases keepAliveForm (sndState inc.agreed inc.proto) seg <;> simp
    have hp := hiff.mp hka
    obtain ⟨hntw, hiss, hmax, hnext, hempty⟩ := hP hp
    refine ⟨hp, ?_⟩
    rw [← isWindowProbe_eq_probing hrm hft hntw past acked hiss hmax hnext hka hempty]
    revert hkf; rw [hka]; cases isWindowProbe inc.agreed (entries inc.log) seg <;> simp
  · rintro ⟨hp, hpr⟩
    have hka := hiff.mpr hp
    obtain ⟨hntw, hiss, hmax, hnext, hempty⟩ := hP hp
    rw [hka, isWindowProbe_eq_probing hrm hft hntw past acked hiss hmax hnext hka hempty, hpr]
    rfl

end TcpLayerTopTimersTickRow
