import FictionetLayerTcp
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.Take.Fast
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle

/-! # `take_with_ce` through `take_general`, up to the flow table and the row table's form

`take_with_ce_route`: `take_with_ce` with CE runs `take_general` on the
clock-stepped host; without CE it is `take`, which `take_route` folds onto
`take_general`. Either way there are rows `rows'` that read as the host's
rows such that whatever `take_general` answers from the clock-stepped host
with `rows'`, `take_with_ce` answers the same arrival and a host that differs
from `take_general`'s only in its flow table and in how its row table holds
the rows (`TcpObsEq` with the flows set aside). A pure ACK that
`take_fast_ack_state` takes on a row in SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT,
CLOSING or LAST-ACK files the row in the flow table, which `take_general`
does not.

`rowsEquiv_of_obsEq_flows`: such a host is `TcpRowsEquiv` to `take_general`'s,
which reads neither the flow table nor the row table's form.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralDefs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUntaken

variable {M Bf Rn Rw Ow : Type}

theorem rowsEquiv_of_obsEq_flows {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (h : TcpObsEq mem { a with flows := b.flows } b) :
    TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem a b := by
  obtain ⟨h1, hc, hr⟩ := h
  exact ⟨congrArg Tcp.owed h1, congrArg Tcp.owed_start h1, congrArg Tcp.owed_len h1,
    congrArg Tcp.key h1, congrArg Tcp.turn h1, congrArg Tcp.prepared h1, congrArg Tcp.built h1,
    congrArg Tcp.reports_owed h1, congrArg Tcp.advice_owed h1, congrArg Tcp.deferred_mask h1,
    congrArg Tcp.deferred_at h1, congrArg Tcp.clock h1, hc, hr, congrArg Tcp.generation h1⟩

theorem take_with_ce_route {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hq : HostQueueInv mem laws s l)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (now : U64) (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d)) :
    let now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
    let sClk : Tcp M Bf Rn Rw Ow := { s with clock := now1 }
    ∃ rows', SameRows mem rows' s.rows ∧ ∀ arr sg,
      Tcp.take_general mem { sClk with rows := rows' } net bytes sy ce now1 = ok (arr, sg) →
      ∃ sf, Tcp.take_with_ce mem s net bytes sy ce now = ok (arr, sf) ∧
        TcpObsEq mem { sf with flows := sg.flows } sg := by
  intro now1 sClk
  rw [TcpLayerTakeWithCe.take_with_ce_eq]
  cases ce
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s0, hobs, hfold⟩ := TcpLayerTopDataTakeFast.take_route hRows hNB hq net bytes sy now d hdec
    have hs1 : (if TcpLayerStepClock.clockAt now > s.clock then
        { s with clock := TcpLayerStepClock.clockAt now } else s) = sClk := by
      by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp [hgt, sClk, now1]
    rw [hs1] at hobs
    have hs0 : ({ sClk with rows := s0.rows } : Tcp M Bf Rn Rw Ow) = s0 := by
      first | (rw [← hobs.1]; done) | (rw [← hobs.1]; rfl)
    refine ⟨s0.rows, ⟨hobs.2.1, hobs.2.2⟩, fun arr sg htg => hfold arr sg ?_⟩
    rw [← hs0]; exact htg
  · simp only [↓reduceIte]
    refine ⟨s.rows, ⟨rfl, fun _ => rfl⟩, fun arr sg htg => ⟨sg, ?_, TcpObsEq.refl mem sg⟩⟩
    rw [TcpLayerTakeGeneral.take_general_step mem s]; exact htg

end TcpLayerTopCloseArriveUntaken

#print axioms TcpLayerTopCloseArriveUntaken.rowsEquiv_of_obsEq_flows
#print axioms TcpLayerTopCloseArriveUntaken.take_with_ce_route
