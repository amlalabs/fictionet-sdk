import FictionetLayerTcp
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.Take.Predicted
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle

/-! # `take` through `takeGeneral`, up to the flow table and the row table's form

`take_route_rows`: there are rows `rows'` that read as the host's rows such
that whatever `takeGeneral` answers from the clock-stepped host with `rows'`,
`take` answers the same arrival and a host that differs from `takeGeneral`'s
only in its flow table and in how its row table holds the rows (`TcpObsEq`
with the flows set aside). A segment marked CE runs `takeGeneral` itself; for
an unmarked one this is `take_route`. A pure ACK that
`take_predicted_state_ack` takes on a row in SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT,
CLOSING or LAST-ACK files the row in the flow table, which `takeGeneral`
does not.

`rowsEquiv_of_obsEq_flows`: such a host is `TcpRowsEquiv` to `takeGeneral`'s,
which reads neither the flow table nor the row table's form.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralDefs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUntaken

variable {M Bf Rn Rw Ow : Type}
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem rowsEquiv_of_obsEq_flows {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (h : TcpObsEq mem { a with flows := b.flows } b) :
    TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem a b := by
  obtain ⟨h1, hc, hr⟩ := h
  have e : ∀ {β : Type} (f : Tcp M Bf Rn Rw Ow → β),
      f { ({ a with flows := b.flows } : Tcp M Bf Rn Rw Ow) with rows := b.rows } = f b :=
    fun f => congrArg f h1
  exact ⟨e Tcp.owed, e Tcp.owed_start, e Tcp.owed_len, e Tcp.key, e Tcp.turn, e Tcp.prepared,
    e Tcp.built, e Tcp.reports_owed, e Tcp.advice_owed, e Tcp.deferred_mask, e Tcp.deferred_at,
    e Tcp.clock, hc, hr, e Tcp.generation, e Tcp.cookies, e Tcp.cookie_sent_at, e Tcp.device_mtu,
      e Tcp.micros⟩

theorem take_route_rows {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hq : HostQueueInv mem laws s l)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (traffic : U8)
    (now : U64) (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d)) :
    let now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
    let sClk : Tcp M Bf Rn Rw Ow := { s with clock := now1 }
    ∃ rows', SameRows mem rows' s.rows ∧ ∀ arr sg,
      TcpEffect.takeGeneral mem { sClk with rows := rows' } net bytes sy traffic now1 deviceMtu = ok (arr, sg) →
      ∃ sf, Tcp.take mem s net bytes sy traffic now deviceMtu = ok (arr, sf) ∧
        TcpObsEq mem { sf with flows := sg.flows } sg := by
  intro now1 sClk
  cases marked : TcpEffect.ceOf traffic
  · obtain ⟨s0, hobs, hfold⟩ := TcpLayerTopDataTakePredicted.take_route hRows hNB hq net bytes sy traffic marked
      now d hdec
    have hs1 : (if TcpLayerStepClock.clockAt now > s.clock then
        { s with clock := TcpLayerStepClock.clockAt now } else s) = sClk := by
      by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp [hgt, sClk, now1]
    rw [hs1] at hobs
    have hs0 : ({ sClk with rows := s0.rows } : Tcp M Bf Rn Rw Ow) = s0 := by
      rw [← hobs.1]
    refine ⟨s0.rows, ⟨hobs.2.1, hobs.2.2⟩, fun arr sg htg => hfold arr sg ?_⟩
    rw [← hs0]; exact htg
  · refine ⟨s.rows, ⟨rfl, fun _ => rfl⟩, fun arr sg htg => ⟨sg, ?_, TcpObsEq.refl mem sg⟩⟩
    rw [TcpEffect.Tcp.take_marked mem s net bytes sy now deviceMtu marked,
      TcpLayerTakeGeneral.take_general_step mem s]
    exact htg

end TcpLayerTopCloseArriveUntaken

#print axioms TcpLayerTopCloseArriveUntaken.rowsEquiv_of_obsEq_flows
