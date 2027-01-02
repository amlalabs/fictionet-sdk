import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.User.OpenPassive
import TcpLayer.Effect.User.ResetSettings
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff.ReportsAndUrgent
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Top.Calls.EmptyRing

/-! # The row that a passive OPEN makes of a CLOSED one -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  (law : PoolProofs.Lawful bR bM)

/-- `listener` listens on `port` with the memory of `row` and the default settings. What the next connection
sets anew is as `row` left it. -/
structure PassiveRow (row : conn.Conn B E) (port : U16) (bound : conn.Bound) (generation : U64)
    (listener : conn.Conn B E) : Prop where
  state : listener.incarnation.state = .Listen
  generation : listener.generation = generation
  listener_port : listener.listener_port = some port
  local_port : listener.incarnation.ends.local_port = port
  bound : listener.bound = bound
  owned : listener.orphaned = false
  settings : listener.settings = conn.Settings.DEFAULT
  send_ring : listener.send_buffer = emptyRing law row.send_buffer.storage
  recv_ring : listener.recv_buffer = emptyRing law row.recv_buffer.storage
  early_runs : listener.early.rows = row.early.rows
  recv_fin : listener.incarnation.recv.fin = false
  timers : listener.incarnation.timers = conn.Timers.NONE
  tw_at_far : listener.incarnation.tw_at_far = false
  from_tw : listener.reopen.from_tw = false
  keep_alive_owed : listener.incarnation.keep_alive_owed = .No
  negative_advice_owed : listener.incarnation.retrans.negative_advice_owed = false
  now : listener.now = row.now
  owes : listener.owes = row.owes
  reset : listener.reset = row.reset
  reports : listener.reports = row.reports
  next_rtt_config : listener.next_rtt_config = row.next_rtt_config
  resend : listener.incarnation.resend = row.incarnation.resend
  urgent_active : listener.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active
  last_keep_alive : listener.incarnation.last_keep_alive = row.incarnation.last_keep_alive
  limited : listener.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
    row.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val

/-- A passive OPEN of a CLOSED row is taken. -/
theorem open_passive_row {row : conn.Conn B E} (closed : row.incarnation.state = .Closed) (port : U16)
    (bound : conn.Bound) (generation : U64) :
    ∃ listener, user.Conn.open_passive bR bM eR eM row port bound generation = ok (.Ok (), listener) ∧
      PassiveRow law row port bound generation listener := by
  obtain ⟨mask, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM
    (TcpEffect.passiveInitialState (TcpEffect.settingsReset { row with orphaned := false }))
  have limited := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bR bM eR eM _ mask refreshed
  rw [TcpEffect.open_passive_eq, TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal, closed]
  dsimp only
  rw [bind_ok, TcpEffect.reset_settings_eq, bind_ok, refreshed, bind_ok, reset_ring law, bind_ok, reset_ring law,
    bind_ok, TcpEffect.listen_again_eq, bind_ok]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ?_⟩
  · unfold TcpEffect.passiveRow TcpEffect.passiveInitialState TcpEffect.settingsReset conn.RetransLimits.DEFAULT
    rfl
  · change (mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_LIMITED.val = _
    rw [UScalar.val_and, Nat.and_assoc, show (~~~conn.COLD_DEFERRED : U8).val &&& conn.COLD_LIMITED.val =
      conn.COLD_LIMITED.val by rw [conn.COLD_DEFERRED_eq, conn.COLD_LIMITED_eq]; decide]
    exact limited

/-- What a passive OPEN gave for a CLOSED row. -/
theorem passive_row_of_open {row listener : conn.Conn B E} {port : U16} {bound : conn.Bound} {generation : U64}
    (closed : row.incarnation.state = .Closed)
    (ran : user.Conn.open_passive bR bM eR eM row port bound generation = ok (.Ok (), listener)) :
    PassiveRow law row port bound generation listener := by
  obtain ⟨_, ran', made⟩ := open_passive_row law (eR := eR) (eM := eM) closed port bound generation
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran'.symm.trans ran)
  exact made

end TcpTop
