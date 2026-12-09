import TcpLayer.Inv.PathRetry.Inert

/-! # The path retry of a row against its record (`RowRetry`)

`RowRetry lwE row L` is `RowPathRetry` of a row with a four-tuple against the
last log of its record `L`. It is the `retry` clause of `LastRecords`, so the
host invariant carries it for every seated row.

The frames:

* `RowRetry.of_not_four`: a row without a four-tuple;
* `RowRetry.of_kept`: the row keeps its table, SND.UNA, SND.MAX, the sent FIN
  and the MSS, and the record keeps its logs;
* `RowRetry.of_silent`: the same row facts, and the last log grows by
  entries outside the protocol log;
* `RowRetry.of_quiet`: the same row facts, and the last log grows by entries
  that are neither segments of ours nor path confirmations, while every
  position from SND.UNA to SND.MAX is still outstanding in the new log.

The tactic `retry_kept` is the default of the clause: it closes the goal from
a hypothesis about a row that the new row keeps by `rfl`.

A step that changes the table, SND.UNA, SND.MAX, the sent FIN or the MSS
gives `RowPathRetry` of the new row from the step lemmas in
`TcpLayer.Lemmas.PathRetry`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {Bf Rn : Type}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwE : PoolProofs.Lawful eR eM}

/-- The path retry of `row` against the last log of its record `L`. -/
def RowRetry (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (L : List (Inc Msg)) : Prop :=
  HasFourTuple row.state → ∀ inc, L.getLast? = some inc →
    RowPathRetry lwE row inc.agreed (entries inc.log)

/-- A row without a four-tuple (CLOSED, LISTEN) states nothing. -/
theorem RowRetry.of_not_four {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (idle : ¬ HasFourTuple row.state) : RowRetry lwE row L :=
  fun four => (idle four).elim

/-- The path retry against a record that ends with `inc`. -/
theorem RowRetry.snoc {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (retry : HasFourTuple row.state → RowPathRetry lwE row inc.agreed (entries inc.log)) :
    RowRetry lwE row (init ++ [inc]) := by
  intro four last isLast
  have same : inc = last := Option.some.inj (by simpa using isLast)
  subst same
  exact retry four

/-- The path retry against the last log of a record that ends with it. -/
theorem RowRetry.last {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (retry : RowRetry lwE row (init ++ [inc])) (four : HasFourTuple row.state) :
    RowPathRetry lwE row inc.agreed (entries inc.log) :=
  retry four inc (by simp)

/-- The frame of `RowRetry` under the same logs. -/
theorem RowRetry.of_kept {row row' : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (retry : RowRetry lwE row L)
    (tracked : row'.flight = row.flight)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (fin : row'.incarnation.send.fin = row.incarnation.send.fin)
    (mss : row'.agreed.send_mss = row.agreed.send_mss)
    (state : HasFourTuple row'.state → HasFourTuple row.state) :
    RowRetry lwE row' L :=
  fun four inc last => (retry (state four) inc last).of_row tracked una max fin mss

/-- The frame of `RowRetry` when the last log grows by entries outside the
protocol log. -/
theorem RowRetry.of_silent {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc]))
    (tracked : row'.flight = row.flight)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (fin : row'.incarnation.send.fin = row.incarnation.send.fin)
    (mss : row'.agreed.send_mss = row.agreed.send_mss)
    (state : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (silent : ∀ e ∈ es, e.event? = none) :
    RowRetry lwE row' (init ++ [inc']) :=
  RowRetry.snoc fun four => by
    rw [agreed, log]
    exact (retry.last (state four)).frame tracked una max fin mss silent

/-- The frame of `RowPathRetry` when the log grows by entries that are
neither segments of ours nor path confirmations (a received segment, a
timer, a path reduction that arms nothing): the table, the send positions,
the sent FIN and the MSS are kept, and every position from SND.UNA to
SND.MAX is still outstanding in the new log. -/
theorem RowPathRetry.quiet {B E Message : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr es : List (Entry Message)}
    (retry : RowPathRetry law before agreed tr)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin)
    (mss : after.agreed.send_mss = before.agreed.send_mss)
    (outstanding : ∀ pos : Nat, after.send.una.val ≤ pos → pos < after.send.max.val →
      TcpProtoSpec.outstanding (sndState agreed (proj (tr ++ es))) (UInt32.ofNat pos) = true)
    (unsent : ∀ e ∈ es, ∀ z m, e ≠ .sent z m)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowPathRetry law after agreed (tr ++ es) := by
  refine ⟨⟨outstanding, ?_, ?_⟩, by rw [tracked]; exact retry.marked, ?_,
    by rw [tracked, max]; exact retry.pending⟩
  · intro i pos indexed fromUna
    rw [tracked] at indexed ⊢
    rw [una] at fromUna
    intro group low high
    rw [lastTxOf_append_unsent agreed tr es _ unsent]
    exact retry.history.dataLast i pos indexed fromUna low high
  · intro at_ sent low stored
    rw [fin] at sent
    rw [una] at low
    rw [tracked] at stored ⊢
    rw [lastTxOf_append_unsent agreed tr es _ unsent]
    exact retry.history.finLast at_ sent low stored
  · intro active
    rw [tracked] at active
    obtain ⟨j, limit, armed⟩ := retry.armed active
    exact ⟨j, limit, armed.frame tracked (by rw [una]) mss (fun at_ sent => fin ▸ sent)
      unsent unconfirmed⟩

/-- The frame of `RowRetry` when the last log grows by entries that are
neither segments of ours nor path confirmations. -/
theorem RowRetry.of_quiet {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc]))
    (tracked : row'.flight = row.flight)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (fin : row'.incarnation.send.fin = row.incarnation.send.fin)
    (mss : row'.agreed.send_mss = row.agreed.send_mss)
    (state : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (outstanding : HasFourTuple row'.state →
      ∀ pos : Nat, row'.send.una.val ≤ pos → pos < row'.send.max.val →
        TcpProtoSpec.outstanding (sndState inc'.agreed (proj (entries inc'.log)))
          (UInt32.ofNat pos) = true)
    (unsent : ∀ e ∈ es, ∀ z m, e ≠ .sent z m)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowRetry lwE row' (init ++ [inc']) :=
  RowRetry.snoc fun four => by
    have out := outstanding four
    rw [agreed, log] at out ⊢
    exact (retry.last (state four)).quiet tracked una max fin mss out unsent unconfirmed

/-- The frame of `RowRetry` when the last log grows by inert entries
(`Inert`: received segments, timers, segments of ours that carry no position)
and no path confirmation, while every position from SND.UNA to SND.MAX is
still outstanding in the new log. -/
theorem RowRetry.of_inert {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc]))
    (tracked : row'.flight = row.flight)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (fin : row'.incarnation.send.fin = row.incarnation.send.fin)
    (mss : row'.agreed.send_mss = row.agreed.send_mss)
    (state : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (outstanding : HasFourTuple row'.state →
      ∀ pos : Nat, row'.send.una.val ≤ pos → pos < row'.send.max.val →
        TcpProtoSpec.outstanding (sndState inc'.agreed (proj (entries inc'.log)))
          (UInt32.ofNat pos) = true)
    (inert : Inert es)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowRetry lwE row' (init ++ [inc']) :=
  RowRetry.snoc fun four => by
    have out := outstanding four
    rw [agreed, log] at out ⊢
    exact (retry.last (state four)).inert tracked una max fin mss out inert unconfirmed

/-- The frame of `RowRetry` when the last log grows by inert entries that
leave the log's send state as it was (a user call, a received segment that
moves nothing): the table, SND.UNA, SND.MAX and the MSS kept, and a FIN the
new row has sent the old row had sent. -/
theorem RowRetry.of_inert_snd {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc]))
    (tracked : row'.flight = row.flight)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (fin : ∀ at_ : U64, row'.incarnation.send.fin = .Sent at_ →
      row.incarnation.send.fin = .Sent at_)
    (mss : row'.agreed.send_mss = row.agreed.send_mss)
    (state : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (snd : sndState inc.agreed (proj (entries inc.log ++ es)) =
      sndState inc.agreed (proj (entries inc.log)))
    (inert : Inert es)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowRetry lwE row' (init ++ [inc']) :=
  RowRetry.snoc fun four => by
    rw [agreed, log]
    exact (retry.last (state four)).inert_snd tracked una max fin mss snd inert unconfirmed

end TcpLayerPathRetry

/-- `RowRetry lwE row' L`, or `RowRetry lwE row L → RowRetry lwE row' L`, from
a hypothesis about a row whose flight table, SND.UNA, SND.MAX, sent FIN, MSS
and state `row'` keeps by `rfl`: the hypothesis is `RowRetry` of that row or
a structure with a `retry` clause. -/
elab "retry_kept_base" : tactic => do
  let frame : Lean.Elab.Tactic.TacticM Unit :=
    TcpLayerTopInv.FlightKept.fromHypotheses #[
      fun h => `(tactic| exact $h),
      fun h => `(tactic| exact TcpLayerPathRetry.RowRetry.of_kept $h rfl rfl rfl rfl rfl id),
      fun h => `(tactic| exact ($h).retry),
      fun h => `(tactic| exact TcpLayerPathRetry.RowRetry.of_kept ($h).retry rfl rfl rfl rfl rfl id)]
  (do Lean.Elab.Tactic.evalTactic (← `(tactic| intro old)); frame) <|> frame

/-- `retry_kept_base`, first as the goal stands and then with every
variable equation of the context substituted. -/
macro "retry_kept" : tactic =>
  `(tactic| first | retry_kept_base | (subst_vars; retry_kept_base))
