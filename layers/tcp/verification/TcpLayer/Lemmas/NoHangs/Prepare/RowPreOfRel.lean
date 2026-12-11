import TcpLayer.Lemmas.NoHangs.Prepare.Host.Offer
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel
import TcpLayer.Lemmas.Timers.OfferRow.BuiltLengthTotal

/-! # Every row of a related host is `RowPre`

`rowPre_of_rel`: a row of a host related by `TcpTopInvPlus` is `QuietRowWf`
at the host clock (`quietRowWf_of_rel`) and `SeatReady`: with its first SYN
still to go, SND.UNA = SND.NXT = ISS (`BurstRowWf.ft`), no path repair
(`PlanningFlightWf.beforeSyn`), no FIN sent (`fin_not_sent_of_pre_sync`, from
the row's record), and a lost resend cursor a flight below the ISS. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false
-- While `sorry` stands (work in progress): a `sorry` must not stop the modules after it.
set_option warningAsError false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem rowPre_of_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s i row) :
    RowPre (runsLaw laws) s.clock row := by
  have q := TcpLayerTopTimersQuiet.quietRowWf_of_rel rel.toRel hslot
  refine ⟨q, fun hi hs hm => ?_⟩
  have four : HasFourTuple row.state := by
    show HasFourTuple row.incarnation.state
    rcases hs with h1 | h1 <;> rw [h1] <;> trivial
  obtain ⟨_, a2, a2', _, a4, a4', _⟩ := q.burst.ft four
  have hm' : row.send.max.val = row.send.iss.val := congrArg UScalar.val hm
  have hu : row.incarnation.send.una = row.incarnation.send.iss :=
    UScalar.eq_of_val_eq (by change row.send.una.val = row.send.iss.val; omega)
  have hn : row.incarnation.send.next = row.incarnation.send.iss :=
    UScalar.eq_of_val_eq (by change row.send.next.val = row.send.iss.val; omega)
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have slotWf := rows.1.slot_wf i row hslot
  have hrep : row.flight.retry_end = 0#u64 :=
    UScalar.eq_of_val_eq (slotWf.planning.beforeSyn hm).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, last, matched, _⟩ := slotWf.connected four
  have hmem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? last
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hfin := TcpLayerTopTimersOfferRow.fin_not_sent_of_pre_sync matched trace.events_ok hs hm
  refine ⟨hu, hn, hrep, hfin, fun _ => ?_⟩
  -- Not proved: no clause of `TcpTopInvPlus` bounds `send_cold.rxt` while the ISS is due.
  sorry

end TcpLayerNoHangs
