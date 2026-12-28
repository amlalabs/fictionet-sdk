import TcpLayer.Effect.Tcp.HeldTextWaits
import TcpLayer.Lemmas.NothingLeft.FinSent
import TcpLayer.Lemmas.RowsInvPlus.Prepare.PersistMoved
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SeatStep
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvWaited
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts

/-! # One turn of the walk of `Tcp::held_text_waits` (`held_row`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- One turn of the walk always has a result. -/
theorem exists_heldTextStep (laws : TcpStorageLaws mem) (key : Array U8 32#usize) (micros clock : U64) (i : Usize)
    (rows : Rw) : ∃ next, TcpEffect.HeldTextStep mem key micros clock i rows next := by
  obtain ⟨slot, back, -, read⟩ := laws.rows.1 rows i
  cases slot with
  | none => exact ⟨_, .vacant read⟩
  | some row =>
    cases owes : row.owes with
    | false => exact ⟨_, .row read (.still owes)⟩
    | true =>
      cases due : TcpEffect.synUnsent row with
      | false => exact ⟨_, .row read (.waits owes due)⟩
      | true =>
        obtain ⟨_, _, _, seat, -⟩ := TcpLayerTopTimersEmitRow.seat_syn_iss_spec _ _ _ _
          (TcpEffect.clockedRow clock row) key micros clock
        exact ⟨_, .row read (.opens owes due seat)⟩

/-- The row the walk leaves waits for the first probe at least. -/
private theorem probePast_waited {at_ clock : U64} {row : conn.Conn Bf Rn} (past : ProbePast at_ row)
    (closed : HasFourTuple row.state → row.retrans.una_since.val ≤ row.now.val) :
    ProbePast at_ (TcpEffect.waitedRow (TcpEffect.clockedRow clock row)) :=
  ProbePast.waited (row := TcpEffect.clockedRow clock row) past fun four =>
    (closed four).trans (TcpEffect.clockedRow_later clock row)

/-- One turn of the walk keeps the relation, and the log stays. -/
theorem held_row {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {count i : Usize} {next : Rw}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (inside : i.val < count.val) (turn : TcpEffect.HeldTextStep mem s.key s.micros s.clock i s.rows next) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with rows := next } l h := by
  cases turn with
  | vacant read => rwa [laws.rows.2.2.2 _ _ _ read]
  | @row row _ back read held =>
    obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
    obtain ⟨_, _, got, again⟩ := laws.rows.1 s.rows i
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (again.symm.trans read)
    have slot : SlotSome mem s i row := ⟨count, counted, inside, got⟩
    have old := TcpLayerTopTimersTickSlot.slotInv_of_invs H.clock_inv H.host_queue rows.1 notBefore due slot
    have behind := old.row_now_le
    have clocked := TcpLayerTopTimersTickNow.slotInv_now_bump old (TcpEffect.clockedRow_later s.clock row)
      (TcpEffect.clockedRow_now behind).le
    have update (row' : conn.Conn Bf Rn) :=
      TcpLayerTopTimersProgress.offer_slot_update mem (laws := laws) (row := row') read
    cases held with
    | still =>
      exact persist_moved H.toRel reads rows notBefore due slot (update _) le_rfl (.inl rfl) (fun _ => id) old
    | waits owes =>
      have went := TcpLayerNothingLeft.fin_sent_lt_max reads rows.1 slot
      have kept := TcpLayerTopTimersOfferRow.slotInv_waited clocked owes went
      have past := fun at_ (past : ProbePast at_ row) => probePast_waited (clock := s.clock) past
        fun four => ((rows.1.slot_wf i row slot).connected four).una_since
      obtain ⟨_, _, shape, synced⟩ := TcpEffect.waitedRow_shape (TcpEffect.clockedRow s.clock row)
      rw [shape] at kept past ⊢
      exact persist_moved H.toRel reads rows notBefore due slot (update _) (TcpEffect.clockedRow_later s.clock row)
        (synced.imp_right And.left) past kept
    | opens owes unsent seat =>
      -- First the row's clock moves, then its SYN gets the number.
      have moved := persist_moved H.toRel reads rows notBefore due slot (update (TcpEffect.clockedRow s.clock row))
        (TcpEffect.clockedRow_later s.clock row) (.inl rfl) (fun _ => id) clocked
      obtain ⟨cs, reads, rows, notBefore, due⟩ := moved.witness
      have atRow : SlotSome mem { s with rows := back (some (TcpEffect.clockedRow s.clock row)) } i
          (TcpEffect.clockedRow s.clock row) :=
        ⟨count, (update _).count.trans counted, inside, (update _).at_row⟩
      obtain ⟨-, seated⟩ := seat_syn_iss_step moved.toRel reads rows.1 notBefore due atRow (rows.2 i _ atRow).1 owes
        unsent (UScalar.eq_of_val_eq (TcpEffect.clockedRow_now behind)) seat
      obtain ⟨rel, step⟩ := seated _ ((update _).replaced (update _)) rfl rfl
      exact .of_step rel step rows.2

end TcpLayerTopRowsInvPlusPrepare
