import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsHost
import TcpLayer.Lemmas.Advice.RowMatch
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Late.AnsweredKept

/-! # A slot's facts across a negative-advice entry

`slotInv_snoc_advice`: the slot's facts (`SlotInv`) for `advised row` (its negative advice
owed) on the log grown by the advice entry, with the host's advice flag raised, from the slot's
facts for `row` and the match of the advised row on the grown log
(`TcpLayerTopAdviceEntry.rmi_snoc_advice`). The advice flag is read only by
`advice_owed_sound`; the advice entry is no protocol event, so every clause that reads the
log reads it through the match or the protocol events, which it keeps.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopAdviceEntry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The entries of the log extended by the advice entry. -/
theorem entries_snoc_advice (inc : Inc Msg) (t : Nat) :
    entries ({ inc with own := inc.own ++ [.entry (.negativeAdvice t)] } : Inc Msg).log =
      entries inc.log ++ [.negativeAdvice t] := by
  show entries (inc.carried ++ (inc.own ++ [.entry (.negativeAdvice t)])) = _
  rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  rfl

/-- The log extended by the advice entry has the same protocol events. -/
theorem proto_snoc_advice (inc : Inc Msg) (t : Nat) :
    ({ inc with own := inc.own ++ [.entry (.negativeAdvice t)] } : Inc Msg).proto = inc.proto := by
  show proj (entries _) = proj (entries inc.log)
  rw [entries_snoc_advice, proj_snoc]

/-- **The slot's facts across a negative-advice entry.** -/
theorem slotInv_snoc_advice {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {t : Nat}
    {pair : Lookup.Pair AddressesRoutes.Address}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (notListen : row.state ≠ .Listen) (dated : clk.val ≤ t)
    (hcs : cs (slotRecordId i row) = init ++ [inc])
    (hcs' : cs' (slotRecordId i row) =
      init ++ [{ inc with own := inc.own ++ [.entry (.negativeAdvice t)] }])
    (hrm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [.negativeAdvice (slotRecordId i row) pair t]) (slotRecordId i row) (advised row)
      { inc with own := inc.own ++ [.entry (.negativeAdvice t)] }) :
    SlotInv laws config key cookieKey deviceMtu cs' (l ++ [.negativeAdvice (slotRecordId i row) pair t]) clk ro true i
      (advised row) := by
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.negativeAdvice t)] }
  have hproto : inc'.proto = inc.proto := proto_snoc_advice inc t
  have hid : slotRecordId i (advised row) = slotRecordId i row := rfl
  have last : (cs' (slotRecordId i (advised row))).getLast? = some inc' := by
    rw [hid, hcs']; simp [inc']
  have back : ∀ c, ActiveAt deviceMtu laws cs' (l ++ [.negativeAdvice (slotRecordId i row) pair t]) i
      (advised row) c → c = inc' ∧ ActiveAt deviceMtu laws cs l i row inc := by
    intro c ⟨hst, hlast, _⟩
    rw [last] at hlast
    have oldLast : (cs (slotRecordId i row)).getLast? = some inc := by rw [hcs]; simp
    exact ⟨(Option.some.inj hlast).symm, hst, oldLast, TcpLayerTopTimersTickNow.rmi_last_of_slot h hst oldLast⟩
  have wf := h.slot_wf
  refine { h with
    toRowClauses := h.toRowClauses.frame [] (by intro p _; cases p <;> rfl)
      (by intro f hf; cases f <;> exact absurd hf (by decide))
    advice_owed_sound := fun impossible => absurd impossible (by decide)
    slot_wf := ?_
    reopen_saved_sync := fun c ha => h.reopen_saved_sync inc (back c ha).2
    rto_floor := fun c ha => h.rto_floor inc (back c ha).2
    persist_floor := fun c ha => h.persist_floor inc (back c ha).2
    persist_at_una := fun c ha => h.persist_at_una inc (back c ha).2
    time_wait_exact := ?_
    owed_conn_replies := ?_
    active_open_syn_due := fun c ha => h.active_open_syn_due inc (back c ha).2
    ack_deadline_armed := ?_
    unacked_rto_armed := ?_
    unacked_retransmit_armed := fun c ha => h.unacked_retransmit_armed inc (back c ha).2
    zwp_armed := ?_
    window_waits := fun c ha => by
      rw [(back c ha).1, show entries inc'.log = entries inc.log ++ [.negativeAdvice t] by
        change entries (inc.carried ++ (inc.own ++ _)) = _
        rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]; rfl]
      have old := (back c ha).2
      exact ((h.window_waits inc old).at_slot h.slot_wf h.row_now_le old.1 old.2.2 (by simp [WaitQuiet])
        (by simpa [Entry.time] using dated)).of_frame id
    fin_queued_progress := fun c ha => h.fin_queued_progress inc (back c ha).2
    fin_queued_ready := fun c ha => h.fin_queued_ready inc (back c ha).2
    text_kept := fun c ha => (h.text_kept inc (back c ha).2).of_frame id
    resend_kept := fun c ha => by
      obtain ⟨rfl, old⟩ := back c ha
      exact (h.resend_kept inc old).of_frame id
        (blocked := fun held => .inr (held.frame_fields rfl rfl rfl rfl rfl rfl rfl rfl rfl))
        (answered := TcpLayerLetGo.answered_kept (entries_snoc_advice inc t) (by simp)
          (by rw [hproto]; exact fun _ => id))
    unsent_progress := fun c ha => h.unsent_progress inc (back c ha).2
    pending_report_pullable := fun c ha pending => by
      obtain ⟨rfl, _⟩ := back c ha
      exact (pending hrm'.no_pending_obl).elim }
  · refine RowSlotWfWith.frame wf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl wf.closed
      (fun hl => absurd hl notListen) (fun hf => ?_)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, _, _, _, gen⟩ := wf.connected hf
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc', last, hrm', gen⟩
  · intro c ha
    obtain ⟨rfl, old⟩ := back c ha
    rw [hproto]
    exact h.time_wait_exact inc old
  · intro c ha owed
    obtain ⟨rfl, old⟩ := back c ha
    rw [hproto] at owed
    rcases h.owed_conn_replies inc old owed with ready | held
    · exact Or.inl ready
    · right
      unfold SynAckHeld at held ⊢
      rw [hproto]
      exact held
  · intro c idx rx ha hrx hneed hnot
    obtain ⟨rfl, old⟩ := back c ha
    rw [hproto] at hrx hneed hnot
    obtain ⟨b1, b2, b3, hr⟩ := h.ack_deadline_armed inc idx rx old hrx hneed hnot
    refine ⟨b1, b2, b3, ?_⟩
    rcases hr with ha1 | ⟨hb1, hb2, hdef | hc⟩ | hc1
    · exact Or.inl ha1
    · exact Or.inr (Or.inl ⟨hb1, hb2,
        Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)⟩)
    · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inr hc⟩)
    · exact Or.inr (Or.inr hc1)
  · intro c t0 ha outstanding
    obtain ⟨rfl, old⟩ := back c ha
    rw [hproto] at outstanding
    exact h.unacked_rto_armed inc t0 old outstanding
  · intro c b ha window
    obtain ⟨rfl, old⟩ := back c ha
    rw [hproto] at window
    exact h.zwp_armed inc b old window

#print axioms slotInv_snoc_advice

end TcpLayerTopAdviceEntry
