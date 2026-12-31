import TcpLayer.Lemmas.Flight.GrownKeeps
import TcpLayer.Lemmas.Timers.RowUnsent.Told

/-! # A segment's call, after its step

The last thing that `emit` and `unsent` do is `Tcp::grow_sent`. It answers, and keeps the relation of the
host to its log and what the log says of a wait. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerTopTimersRowUnsentCond (SegmentTold)

set_option autoImplicit false

namespace TcpLayerFlight

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}

theorem grow_sent_keeps_plus (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (chosen : Prepared) :
    ∃ after, Tcp.grow_sent mem s chosen = ok after ∧ Grown mem (Moved (runsLaw laws)) s after ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after l h := by
  obtain ⟨_, _, rows, _⟩ := inv.toRel.witness
  have tables := tablesWf_of_rows rows
  obtain ⟨after, run⟩ := grow_sent_total laws (chosen := chosen) fun i row _ => tables i row
  have grown := (grow_sent_grown laws run).moved laws tables
  exact ⟨after, run, grown, grown.keeps_plus inv⟩

theorem _root_.TcpLayerTopTimersRowUnsentCond.SegmentTold.grown {R} {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {es : List (CallsEv Msg)} (told : SegmentTold mem at_ before s es)
    (grown : Grown mem R s after) : SegmentTold mem at_ before after es := by
  obtain ⟨row, slot, waits | sent⟩ := told
  · obtain ⟨next, there, same⟩ := waits
    obtain ⟨_, now⟩ := grown.forth there
    exact ⟨row, slot, .inl ⟨_, now, same⟩⟩
  · exact ⟨row, slot, .inr sent⟩

end TcpLayerFlight
