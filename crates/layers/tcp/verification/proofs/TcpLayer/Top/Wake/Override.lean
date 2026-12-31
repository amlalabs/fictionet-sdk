import TcpLayer.Effect.Output.Constants
import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.Late.Connection
import TcpLayer.Lemmas.Late.HoldInLog
import TcpLayer.Top.Join.NamesKept
import TcpLayer.Top.Join.RowsKept
import TcpLayer.Top.Wake.TextSince

/-! # TCP's wake comes no later than the override timeout of held text

RFC 9293 3.8.6.2.1 (SHLD-6): text held back for a larger window goes when "the override timeout occurs", and "the
override timeout should be in the range 0.1 - 1.0 seconds". `wake_by_override`: when the text has waited since
`since` (`TextSince`), the wake is no later than one second after it, unless the hold of an ECN-Echo is not over by
then (RFC 3168 6.1.2) or the layer below put the connection off. What was due before the host's clock is due at that
clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerRtoWhole TcpLayerEcnEcho

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64}

/-- The wake is 0, or no later than a time that ends the hold of an echo or lies within the override timeout after
`since` or after the host's clock, unless the connection is put off. -/
private theorem wake_or_put_off (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) (waits : DataWaits c.agreed (entries log)) {since : Nat}
    (from_ : TextSince mem s nm since) :
    (w.val = 0 ∨ ∃ due : Nat, w.val ≤ due ∧
      (due ≤ s.clock.val + 60000 ∧ EchoHoldsUntil tcpEndpointConfig.rto c.agreed (entries log) due ∨
        due ≤ max s.clock.val (since + 1000))) ∨ PutOff mem s nm := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  have host := inv.toRel
  obtain ⟨own, reads₀, rows, notBefore, -⟩ := inv.witness
  obtain ⟨i, row, inc, active, rfl, four, waits, front₁, front₂, tail, log₁, log₂, one, -, along⟩ :=
    TcpLayerLate.row_of_wait host reads₀ rows.rows reads named member live first took waits
  obtain ⟨j, _, slot, called, counted⟩ := from_
  obtain rfl : j = i := UScalar.eq_of_val_eq (by rw [← slotRecordId_row j, called, slotRecordId_row])
  obtain rfl := SlotSome.unique active.1 slot
  by_cases putOff : RowPutOff s row
  · exact .inr ⟨putOff.2, j, _, active.1, rfl, active.2.1, putOff.1⟩
  left
  obtain ⟨timers, now⟩ := (wake_row rows.rows host.host_queue active.1 active.2.1 run).1 putOff
  rw [notBefore.timers_wake_eq j _ active.1] at timers
  have clock := host.clock_inv.row_now_le j _ active.1
  have override := output.SWS_OVERRIDE_MS_val
  have held := TcpLayerLate.hold_ends host rows active four waits
  rcases counted.waits with soon | kept | ⟨-, again, owes | kept | soon⟩
  · exact .inr ⟨_, timers, .inr (by omega)⟩
  · obtain ⟨ends, echo⟩ := held kept.1
    rw [log₁] at echo
    exact .inr ⟨_, by omega, .inl ⟨ends, log₂ ▸ TcpLayerLate.held_alike one (fun n => (along n).1) echo⟩⟩
  · exact .inl (now (TcpLayerLate.owes_now host rows.rows active four waits owes))
  · obtain ⟨ends, echo⟩ := held kept
    rw [log₁] at echo
    exact .inr ⟨_, by omega, .inl ⟨ends, log₂ ▸ TcpLayerLate.held_alike one (fun n => (along n).1) echo⟩⟩
  · exact .inr ⟨_, timers, .inr (by omega)⟩

theorem wake_by_override (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) (waits : TextWaits c.agreed (entries log))
    {since t : Nat} (from_ : TextSince mem s nm since) (over : since + 1000 ≤ t)
    (free : ¬ EchoHoldsUntil tcpEndpointConfig.rto c.agreed (entries log) t) :
    w.val ≤ max ((tcpForm config key cookieKey deviceMtu).clock l 0#u64) t ∨ PutOff mem s nm := by
  rw [clock_of_rel rel, show callTime 0#u64 = 0 from rfl, Nat.max_zero]
  refine (wake_or_put_off rel run reads named now_ live first took waits.1 from_).imp_left ?_
  rintro (zero | ⟨due, by_, ⟨-, i, x, m, came, echo, ends, quiet⟩ | soon⟩)
  · omega
  · refine (by_.trans (Nat.le_of_not_lt fun past => free ⟨i, x, m, came, echo, le_trans ?_ ends, quiet⟩)).trans
      (le_max_right _ _)
    exact_mod_cast past.le
  · omega

/-- There is such a wake, whatever the time. -/
theorem wake_set_by_override (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (early : (tcpForm config key cookieKey deviceMtu).clock l 0#u64 < U64.max / 2)
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) (waits : TextWaits c.agreed (entries log)) {since : Nat}
    (from_ : TextSince mem s nm since) (soon : since < U64.max / 2) : w.val ≠ U64.max ∨ PutOff mem s nm := by
  rw [clock_of_rel rel, show callTime 0#u64 = 0 from rfl, Nat.max_zero] at early
  have := U64.max_eq
  refine (wake_or_put_off rel run reads named now_ live first took waits.1 from_).imp_left ?_
  rintro (zero | ⟨due, by_, ⟨most, -⟩ | most⟩) <;> omega

end TcpTop
