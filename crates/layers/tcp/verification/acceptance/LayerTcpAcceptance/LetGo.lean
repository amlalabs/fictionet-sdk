import LayerTcpAcceptance.CallAnswers
import TcpProtoSpec.Satisfiable

/-! # An ACK the layer below put off goes when that layer lets go

RFC 9293 3.8.6.3: "the delay MUST be less than 0.5 seconds (MUST-40)". Once the layer below has put off a
segment of the connection, the form drops the bound for good (`AckDeferredBelow`), and an ACK 600 s late
meets it. The log cannot say more: it does not hold when the layer
below lets go (`Layer::unblocked`). So `LetGo` says it of the host. From the moment the layer below lets go:

* the host wakes before an ACK it owes is 500 ms late, or at once;
* asked for its segments until it has none left, it owes no ACK of 500 ms or more.

The time the layer below takes is not TCP's delay; that is the deviation to write down in
`rfc/tcp/DEVIATIONS.md`. To prove: `LetGo tcpTakes Tcp.settle Tcp.refit`. Not in it: the answers to segments that TCP
does not accept, which `PawsAndRetry` bounds only while nothing is put off. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- After `tr` the connection is open and has not acknowledged what `x` brought (text or a FIN). -/
def OwesAck (a : Agreed) (tr : List Event) (x : Rx) : Prop :=
  ended tr = false ∧ ∃ i, tr[i]? = some (.received x) ∧ needsAck a (tr.take i) x = true ∧
    ∀ k t, i < k → tr[k]? = some (.sent t) → acksRx a (tr.take i) x t = false

/-- No ACK owed after `tr` is 500 ms late at `now`. -/
def NoneLate (a : Agreed) (tr : List Event) (now : Nat) : Prop :=
  ∀ x, OwesAck a tr x → now < x.t + ackDelayMs

/-- The layer `takes` with the settlements `settle` and `refit` meets RFC 9293, and no ACK is late by more than the time
the layer below took. -/
def LetGo
    (takes : ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
      fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr Unit)
    (settle : Settle) (refit : Refit) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (_ : TcpStorageLaws mem)
    (_ : Counts mem),
    ∃ Rel : TcpInit M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop,
      Starts (startTcp mem) Rel ∧
      ∀ memoryOf c, let form := settleForm (c.host mem) c.key c.cookieKey c.deviceMtu.val
        MeetsRfc (takes mem) (settlesBy mem memoryOf c.deviceMtu.val settle refit) form tcpReadingWithSettle
          TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (Rel c)
          (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val)) ∧
        ∀ s l h, Rel c s l h → ∀ free, (takes mem).LayerInst.unblocked s = ok free →
          (∀ w, (takes mem).LayerInst.wake free = ok w → w.val ≤ form.latest l ∨
            ∀ cs, Reads mem c l cs → ∀ nm ∈ names (toHostLog (project l)), ∀ i ∈ cs nm,
              NoneLate i.agreed (proj (entries i.log)) w.val) ∧
          ∀ now s' es, (takes mem).LayerInst.prepare free now = ok (none, s') → Rel c s' (l ++ es) h →
            ∀ cs, Reads mem c (l ++ es) cs → ∀ nm ∈ names (toHostLog (project (l ++ es))), ∀ i ∈ cs nm,
              NoneLate i.agreed (proj (entries i.log)) (form.clock l now)

/-! ## Late ACKs -/

open Satisfiable

/-- The peer's six octets came at 21 ms, and no ACK went. -/
private def unanswered : List Event := conn.take 5

private theorem owes : OwesAck agreed unanswered world := by
  refine ⟨by decide +kernel, 4, rfl, by decide +kernel, fun k t past found => ?_⟩
  have few := (List.getElem?_eq_some_iff.mp found).1
  simp [unanswered, conn] at few
  omega

/-- A TCP that has nothing to send at 600 s, or at 521 ms, and still owes the ACK is refused; the form takes
it once a segment was put off at 22 ms. -/
theorem kept_back_refused : ¬ NoneLate agreed unanswered 600000 ∧ ¬ NoneLate agreed unanswered 521 ∧
    AckDeferredBelow (Message := Unit) [.deferred 22 7] 7 world :=
  ⟨fun ok => absurd (ok world owes) (by decide), fun ok => absurd (ok world owes) (by decide),
    22, List.mem_cons_self, by decide, by decide⟩

/-- At 520 ms the ACK may still be owed, and once it went none is, at any time. -/
theorem in_time_accepted : NoneLate agreed unanswered 520 ∧ ∀ now, NoneLate agreed (conn.take 6) now := by
  constructor
  · rintro x ⟨-, i, found, needs, -⟩
    match i with
    | 0 | 2 => cases found
    | 1 | 3 => cases found; exact absurd needs (by decide +kernel)
    | 4 => cases found; decide
    | i + 5 => simp [unanswered, conn] at found
  · rintro now x ⟨-, i, found, needs, never⟩
    match i with
    | 0 | 2 | 5 => cases found
    | 1 | 3 => cases found; exact absurd needs (by decide +kernel)
    | 4 => cases found; exact absurd (never 5 worldAck (by decide) rfl) (by decide +kernel)
    | i + 6 => simp [conn] at found

end TcpLayerAcceptance
