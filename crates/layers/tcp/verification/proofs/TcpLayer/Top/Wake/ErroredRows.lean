import DatagramsInterface.Effect.ErroredMessage
import DatagramsInterface.Lemmas.TellsNoMtu
import TcpLayer.Effect.Alive.PutOff
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.Icmp.HardIcmpClose
import TcpLayer.Effect.Icmp.IcmpErrorWithQuote
import TcpLayer.Effect.Tcp.LessonWalk
import TcpLayer.Effect.Tcp.Report
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Top.Join.RowsKept
import TcpLayer.Top.Wake.PutOffOnly

/-! # What an ICMP error does to the connections

Unless it reports a path MTU, an ICMP error is recorded, or it ends a connection that is not open yet: neither sets a
timer, and neither gives the connection anything to send. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock
open DatagramsEffect (TellsNoMtu)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s next : Tcp M Bf Rn Rw Ow}

/-- What an ICMP error that reports no path MTU leaves of a row. -/
structure RowErrored (old row : conn.Conn Bf Rn) : Prop where
  generation : row.generation = old.generation
  reset : row.reset = old.reset
  owes : row.owes = old.owes ∨ row.incarnation.state = .Closed ∧ row.owes = TcpEffect.closeRowOwes old.reset
  /-- Nothing that ends a wait is set anew. -/
  timers : (row.incarnation.timers = old.incarnation.timers ∧ row.incarnation.user_timeout_at = old.incarnation.user_timeout_at ∧
      row.incarnation.cold_mask = old.incarnation.cold_mask) ∨
    (row.incarnation.timers = conn.Timers.NONE ∧ row.incarnation.user_timeout_at = seq.FAR)
  /-- A closed row stays closed. -/
  open_ : row.incarnation.state ≠ .Closed → old.incarnation.state ≠ .Closed
  /-- A row that was not put off is not put off now. -/
  mark : row.incarnation.state ≠ .Closed → (old.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
    (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  ends : HasFourTuple row.incarnation.state →
    HasFourTuple old.incarnation.state ∧ row.incarnation.ends = old.incarnation.ends ∧ rowTos row = rowTos old

theorem RowErrored.refl (row : conn.Conn Bf Rn) : RowErrored row row :=
  ⟨rfl, rfl, .inl rfl, .inl ⟨rfl, rfl, rfl⟩, id, fun _ => id, fun paired => ⟨paired, rfl, rfl⟩⟩

private theorem RowErrored.trans {a b c : conn.Conn Bf Rn} (first : RowErrored a b) (then_ : RowErrored b c) :
    RowErrored a c where
  generation := then_.generation.trans first.generation
  reset := then_.reset.trans first.reset
  owes := by
    rcases then_.owes with same | ⟨closed, owes⟩
    · refine first.owes.imp same.trans fun ⟨closed, owes⟩ => ⟨?_, same.trans owes⟩
      exact Classical.byContradiction fun open_ => then_.open_ open_ closed
    · exact .inr ⟨closed, first.reset ▸ owes⟩
  timers := by
    rcases then_.timers with ⟨same, timeout, mask⟩ | none_
    · rw [same, timeout, mask]; exact first.timers
    · exact .inr none_
  open_ := first.open_ ∘ then_.open_
  mark open_ clear := then_.mark open_ (first.mark (then_.open_ open_) clear)
  ends paired :=
    let ⟨paired, ends, tos⟩ := then_.ends paired
    let ⟨paired, ends', tos'⟩ := first.ends paired
    ⟨paired, ends.trans ends', tos.trans tos'⟩

section Row

variable {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)} {row after : conn.Conn Bf Rn}

private theorem error_recorded {message v6 number total ihl effect}
    (other : ∀ mtu, icmp.reading message v6 ≠ ok (.TooBig mtu))
    (run : icmp.Conn.icmp_error_with_quote iR iM eR eM row message v6 number total ihl = ok (effect, after)) :
    RowErrored row after ∧ (effect = .Abort → after.incarnation.state ≠ .Closed) := by
  generalize result : (effect, after) = out at run
  cases (TcpEffect.icmp_error_with_quote_effect ..).mp run with
  | tooBig reading | tooBigRetry reading => exact absurd reading (other _)
  | quench | outside => obtain ⟨rfl, rfl⟩ := Prod.mk.inj result; exact ⟨.refl _, nofun⟩
  | ordinary =>
    unfold TcpEffect.icmpDisposition at result
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
    refine ⟨⟨rfl, rfl, .inl rfl, .inl ⟨rfl, rfl, rfl⟩, id, fun _ => id, fun paired => ⟨paired, rfl, rfl⟩⟩, fun aborts closed => ?_⟩
    dsimp only at aborts closed
    rw [closed] at aborts
    split at aborts <;> simp_all

private theorem error_closed (open_ : row.incarnation.state ≠ .Closed)
    (run : icmp.Conn.hard_icmp_close iR iM eR eM row = ok after) : RowErrored row after := by
  cases (TcpLayerHardIcmpClose.hard_icmp_close_effect ..).mp run with
  | @listen l _ _ listen refresh =>
    obtain ⟨_, shaped, mark⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM l
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect ..).mp listen with
    | mk back =>
      rw [TcpEffect.listen_again_eq] at back
      obtain rfl := Library.ok_inj back
      unfold TcpLayerPassiveBackToListen.abandon at mark ⊢
      split at mark <;> rename_i queued <;> simp only [queued, ↓reduceIte] <;>
        exact ⟨rfl, rfl, .inl rfl, .inr ⟨rfl, rfl⟩, fun _ => open_, fun _ _ => mark.trans (TcpEffect.cold_clear _), False.elim⟩
  | close _ closed _ _ refresh =>
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    rw [TcpEffect.close_row_eq] at closed
    obtain rfl := Library.ok_inj closed
    exact ⟨rfl, rfl, .inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, fun _ => open_, fun still => absurd rfl still, False.elim⟩

/-- What `Tcp::report` does to the row it finds, which it closes only when the error aborts (`aborts`). -/
private theorem row_reported {message v6 number total ihl effect} {closes : Bool} {ended : conn.Conn Bf Rn}
    (other : ∀ mtu, icmp.reading message v6 ≠ ok (.TooBig mtu))
    (run : icmp.Conn.icmp_error_with_quote iR iM eR eM row message v6 number total ihl = ok (effect, after))
    (aborts : closes = true → effect = .Abort)
    (close : (if closes then icmp.Conn.hard_icmp_close iR iM eR eM after else ok after) = ok ended) :
    RowErrored row ended := by
  obtain ⟨recorded, open_⟩ := error_recorded other run
  split at close <;> rename_i closed
  · exact recorded.trans (error_closed (open_ (aborts closed)) close)
  · exact Library.ok_inj close ▸ recorded

end Row

private theorem reads_no_mtu {e : fictionet_interface_datagrams.Errored (Slice U8)} {message v6} (quiet : TellsNoMtu e)
    (said : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok message)
    (family : fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e = ok v6) (mtu : U32) :
    icmp.reading message v6 ≠ ok (.TooBig mtu) := fun read => by
  cases Library.ok_inj ((DatagramsEffect.errored_message_eq e).symm.trans said)
  unfold TellsNoMtu at quiet
  rw [Library.ok_inj ((DatagramsEffect.errored_ipv6_eq e).symm.trans family)] at quiet
  cases (TcpEffect.reading_effect ..).mp read with
  | tooBigV4 kind code =>
    simp [DatagramsEffect.isTooBigMessage, show e.icmp.kind = _ from kind, show e.icmp.code = _ from code] at quiet
  | tooBigV6 kind => simp [DatagramsEffect.isTooBigMessage, show e.icmp.kind = _ from kind] at quiet

/-- What an ICMP error that reports no path MTU leaves of the host. -/
structure Errored (mem : memory.Memory M Bf Rn Rw Ow) (s next : Tcp M Bf Rn Rw Ow) : Prop where
  rows : RowsRel mem (fun _ => RowErrored) s next
  rest : next = { s with rows := next.rows, reports_owed := next.reports_owed, advice_owed := next.advice_owed, too_big :=
      next.too_big }

private theorem Errored.of_report (laws : TcpStorageLaws mem) {e : fictionet_interface_datagrams.Errored (Slice U8)}
    (quiet : TellsNoMtu e) (run : Tcp.report mem s e = ok next) : Errored mem s next := by
  have absent := laws.rows.2.2.2
  have same {t : Tcp M Bf Rn Rw Ow} (rows : t.rows = s.rows) : RowsRel mem (fun _ => RowErrored) s t :=
    .of_rows (fun _ => .refl) rows
  have wrote {t : Tcp M Bf Rn Rw Ow} {at_ : Usize} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      (rows : t.rows = back (some row))
      (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some old, back))
      (errored : RowErrored old row) : RowsRel mem (fun _ => RowErrored) s t := .of_write laws select rows (fun _ => .refl) errored
  rw [TcpEffect.Tcp.report_eq] at run
  walk_lesson with_reducible (obtain rfl := Library.ok_inj run; first
    | exact ⟨same rfl, rfl⟩
    | exact ⟨same (absent _ _ _ (by assumption)), rfl⟩
    | (refine ⟨wrote rfl (by assumption) (row_reported ?_ (by assumption) ?_ (by assumption)), rfl⟩
       · exact reads_no_mtu quiet (by assumption) (by assumption)
       · rintro rfl
         cases ‹icmp.Effect› with
         | Abort => rfl
         | Kept | Advise => cases Library.ok_inj (show ok false = ok true by with_unfolding_all assumption)))

/-- An ICMP error that reports no path MTU steps the clock, and leaves each row as `RowErrored` says. -/
theorem Errored.of_arrive (laws : TcpStorageLaws mem) {now protocol answer}
    {e : fictionet_interface_datagrams.Errored (Slice U8)} (quiet : TellsNoMtu e)
    (run : (tcpTakes mem).arrive s now (.Upward (.Error protocol e)) = ok (answer, next)) :
    Errored mem (stepped s now) next := by
  replace run := (TcpEffect.Tcp.arrive_ready_eq mem s now (.Upward (.Error protocol e))).symm.trans run
  rw [TcpEffect.Tcp.arrive_slow_eq] at run
  simp only [step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair] at run
  obtain ⟨_, report, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact .of_report laws quiet report

end TcpTop
