import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveSyncSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveWalk

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem receive_ite_total {α β : Type} {cond : Prop} [Decidable cond]
    {yes no : Result (α × β)}
    (yesResult : cond → ∃ a b, yes = ok (a, b))
    (noResult : ¬ cond → ∃ a b, no = ok (a, b)) :
    ∃ a b, (if cond then yes else no) = ok (a, b) := by
  by_cases test : cond
  · rw [ite_eq_left test]
    exact yesResult test
  · rw [ite_eq_right test]
    exact noResult test

private theorem receive_bind_total {α β γ : Type} {call : Result α}
    {next : α → Result (β × γ)} {actual : α} (run : call = ok actual)
    (done : ∃ b c, next actual = ok (b, c)) :
    ∃ b c, Std.bind call next = ok (b, c) := by
  rw [run, bind_ok]
  exact done

private theorem receive_bind_exists {α β γ : Type} {call : Result α}
    {next : α → Result (β × γ)} (ready : ∃ actual, call = ok actual)
    (done : ∀ actual, ∃ b c, next actual = ok (b, c)) :
    ∃ b c, Std.bind call next = ok (b, c) := by
  obtain ⟨actual, run⟩ := ready
  exact receive_bind_total run (done actual)

/-- Completion of the receive walk from total native branch calls. The
SYN check returns its selected row directly. The text continuation receives the actual ACK row and the cold mask fact carried through the tail. -/
theorem arrive_open_general_with_total_of_branches (c : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce : Bool)
    (lower : 4294967296 ≤ c.incarnation.recv.next.val) (bounded : c.incarnation.recv.next.val < seq.LIMIT.val)
    (windowBound : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824) (text : seg.text.val ≤ 65535)
    (sendIssBound : c.incarnation.send.iss.val < seq.LIMIT.val)
    (reset : ∃ row, arrive.Conn.arrive_reset iR iM eR eM c seg.seq = ok row)
    (syn : ∃ row, arrive.Conn.arrive_open_syn iR iM eR eM c seg = ok row)
    (ack : ∃ step ackRow, arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen =
      ok (step, ackRow) ∧ (step = .Go →
        ackRow.incarnation.recv.next.val < seq.LIMIT.val ∧ ColdMaskSound ackRow ∧
        ∀ row, row.incarnation.state = ackRow.incarnation.state → row.incarnation.recv = ackRow.incarnation.recv →
          row.recv_buffer = ackRow.recv_buffer → row.early = ackRow.early →
          row.incarnation.recv_cold.early_fin = ackRow.incarnation.recv_cold.early_fin →
          ColdMaskSound row →
          ∃ final, arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok final)) :
    ∃ reply row, arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack sackLen ce =
      ok (reply, row) := by
  unfold arrive.Conn.arrive_open_general_with
  rw [TcpLayerHas.has_eq, bind_ok]
  by_cases rst : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · obtain ⟨row, run⟩ := reset
    simp only [rst, ↓reduceIte, run, bind_ok]
    exact ⟨_, _, rfl⟩
  simp only [rst, Bool.false_eq_true, ↓reduceIte]
  let unsent : Bool := match c.incarnation.state with
    | .SynReceived => decide (c.incarnation.send.max = c.incarnation.send.iss) &&
        decide (c.incarnation.send.una = c.incarnation.send.iss)
    | _ => false
  have unsentRun : user.Conn.syn_ack_unsent iR iM eR eM c = ok unsent :=
    TcpLayerArrive.syn_ack_unsent_spec iR iM eR eM c
  rw [unsentRun, bind_ok]
  have same (tag : conn.Stamps) (eq : c.incarnation.agreed.stamps = tag) :
      ({ c with incarnation.agreed := { c.incarnation.agreed with stamps := tag } } : conn.Conn B E) = c := by
    rw [← eq]
  cases hTag : c.incarnation.agreed.stamps
  all_goals
    simp only [hTag, bind_ok, uncurry_apply_pair, same _ hTag]
    by_cases missing : (((match c.incarnation.agreed.stamps with | .Off => false | .On => true) &&
        core.option.Option.is_none seg.stamps) && decide (¬ unsent = true)) = true
    · simp only [hTag] at missing
      simp only [missing, ↓reduceIte]
      exact ⟨_, _, rfl⟩
    simp only [hTag] at missing
    simp only [missing, Bool.false_eq_true, ↓reduceIte]
    have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    obtain ⟨len, lenRun, lenVal⟩ := segment_length_spec_sync seg text
    have lenBound : len.val ≤ 65537 := by
      rw [lenVal]
      split <;> split <;> omega
    obtain ⟨wnd, wndRun, wndVal⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    obtain ⟨acc, accRun, _⟩ := ok_of_spec
      (TcpLayerAcceptable.acceptable_spec c.incarnation.recv.next wnd seg.seq len lower
        (by rwa [← limit]) (by rw [wndVal]; omega) (by omega))
    obtain ⟨pos, posRun, _⟩ := ok_of_spec
      (lift_seq_spec c.incarnation.recv.next seg.seq (by rwa [← limit]))
    rw [lenRun, bind_ok, paws_rejects_spec, bind_ok, wndRun, bind_ok, accRun, bind_ok,
      posRun, bind_ok, TcpLayerHas.has_eq, bind_ok, TcpLayerHas.has_eq, bind_ok, TcpLayerHas.has_eq, bind_ok]
    have satRun : (lift (core.num.U64.saturating_add c.incarnation.recv.next 1#u64) : Result U64) =
        ok (core.num.U64.saturating_add c.incarnation.recv.next 1#u64) := rfl
    rw [satRun, bind_ok]
    refine receive_ite_total (fun _ => ?_) (fun _ => ?_)
    · refine receive_ite_total (fun _ => ?_) (fun _ => ?_)
      · exact ⟨_, _, rfl⟩
      · simp only [lift, bind_ok]
        let challenge : conn.Conn B E := { c with owes := true, incarnation.ack_owed := true }
        have crossing : ∃ row,
            (if seg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
              arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge seg
            else ok challenge) = ok row ∧ row.incarnation.recv = c.incarnation.recv := by
          split
          · obtain ⟨row, run, same | ⟨_, _, _, _, _, _, _, update⟩⟩ :=
              TcpLayerArrive.crossing_arrived_run iR iM eR eM challenge seg
                (by change c.incarnation.send.iss.val < 2 ^ 62; rwa [← limit])
            · have recv := congrArg (fun x : conn.Conn B E => x.incarnation.recv) same
              exact ⟨row, run, recv⟩
            · have recv := congrArg (fun x : conn.Conn B E => x.incarnation.recv) update
              exact ⟨row, run, recv⟩
          · exact ⟨challenge, rfl, rfl⟩
        obtain ⟨crossed, crossedRun, recv⟩ := crossing
        refine receive_bind_total (actual := crossed) ?_ ?_
        · simpa only [challenge, ← hTag] using crossedRun
        obtain ⟨row, run, _⟩ := time_wait_again_spec iR iM eR eM crossed
          seg.flags seg.seq seg.text (by rw [recv]; exact bounded) text
        exact receive_bind_total run ⟨_, _, rfl⟩
    · refine receive_ite_total (fun _ => ?_) (fun _ => ?_)
      · obtain ⟨row, run⟩ := syn
        exact receive_bind_total run ⟨_, _, rfl⟩
      · refine receive_ite_total (fun _ => ?_) (fun _ => ?_)
        · refine receive_ite_total (fun _ => ?_) (fun _ => ?_)
          · unfold arrive.Conn.ack_before_syn_ack
            split <;> exact ⟨_, _, rfl⟩
          · obtain ⟨step, row, run, onGo⟩ := ack
            rw [run, bind_ok, uncurry_apply_pair]
            cases step with
            | Drop | Reset _ =>
              simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
              cases row.incarnation.ack_owed <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
                exact ⟨_, _, rfl⟩
            | Go =>
              simp only [bind_ok, ↓reduceIte]
              obtain ⟨rxBound, initialSound, textTotal⟩ := onGo rfl
              obtain ⟨heard, heardRun, off, on⟩ := heard_spec iR iM eR eM row row.now
              rw [heardRun, bind_ok]
              have heardFrame : heard.incarnation.state = row.incarnation.state ∧
                  heard.incarnation.recv = row.incarnation.recv ∧
                  heard.recv_buffer = row.recv_buffer ∧ heard.early = row.early ∧
                  heard.incarnation.recv_cold.early_fin = row.incarnation.recv_cold.early_fin ∧
                  ColdMaskSound heard := by
                cases idle : row.idle
                · rw [off idle]
                  exact ⟨rfl, rfl, rfl, rfl, rfl, initialSound⟩
                · obtain ⟨_, eq, _⟩ := on idle
                  rw [eq]
                  exact ⟨rfl, rfl, rfl, rfl, rfl, initialSound⟩
              have stampStage : ∃ row',
                  (if acc = true then (do
                    let (tag, enabled) ← match heard.incarnation.agreed.stamps with
                      | conn.Stamps.Off => ok (conn.Stamps.Off, false)
                      | conn.Stamps.On => ok (conn.Stamps.On, true)
                    if enabled then
                      arrive.Conn.note_timestamp iR iM eR eM
                        { heard with incarnation.agreed := { heard.incarnation.agreed with stamps := tag } } seg
                    else ok { heard with incarnation.agreed := { heard.incarnation.agreed with stamps := tag } })
                  else ok heard) = ok row' ∧
                  row'.state = row.incarnation.state ∧ row'.recv = row.incarnation.recv ∧
                  row'.recv_buffer = row.recv_buffer ∧ row'.early = row.early ∧
                  row'.incarnation.recv_cold.early_fin = row.incarnation.recv_cold.early_fin ∧
                  ColdMaskSound row' := by
                cases accepted : acc <;> cases tag : heard.incarnation.agreed.stamps
                · exact ⟨heard, rfl, heardFrame⟩
                · exact ⟨heard, rfl, heardFrame⟩
                · have eta : ({ heard with incarnation.agreed := { heard.incarnation.agreed with stamps := .Off } } : conn.Conn B E) = heard := by rw [← tag]
                  exact ⟨heard, by simp only [accepted, tag, bind_ok, uncurry_apply_pair,
                    Bool.false_eq_true, ↓reduceIte, eta], heardFrame⟩
                · obtain ⟨stamped, ran, stampShape⟩ := note_timestamp_spec iR iM eR eM heard seg
                    (by rw [heardFrame.2.1]; exact rxBound)
                  have eta : ({ heard with incarnation.agreed := { heard.incarnation.agreed with stamps := .On } } : conn.Conn B E) = heard := by rw [← tag]
                  refine ⟨stamped, by simp only [accepted, tag, bind_ok, uncurry_apply_pair,
                    ↓reduceIte, eta, ran], ?_⟩
                  cases stamp : seg.stamps with
                  | none => rw [stamp] at stampShape; rw [stampShape]; exact heardFrame
                  | some pair =>
                    obtain ⟨value, echo⟩ := pair
                    rw [stamp] at stampShape
                    obtain ⟨_, _, shape⟩ := stampShape
                    rw [shape]
                    split <;> exact heardFrame
              obtain ⟨stamped, stampRun, stampState, stampRecv, stampBuffer, stampEarly, stampFin, stampSound⟩ := stampStage
              refine receive_bind_total (actual := stamped) ?_ ?_
              · cases a : acc <;> cases tag : heard.incarnation.agreed.stamps <;>
                  simpa only [a, tag, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] using stampRun
              let onEcn := match stamped.incarnation.agreed.ecn with | .Off => false | .On => true
              refine receive_bind_total (actual := (stamped.incarnation.agreed.ecn, onEcn)) ?_ ?_
              · dsimp only [onEcn]
                cases stamped.incarnation.agreed.ecn <;> rfl
              simp only [uncurry_apply_pair, TcpLayerHas.has_eq, bind_ok]
              let cleared := if onEcn && ((seg.flags &&& arrive.CWR) != 0#u8) then
                { stamped.incarnation.ecn with ece_owed := false } else stamped.incarnation.ecn
              have clearRun : (if onEcn && ((seg.flags &&& arrive.CWR) != 0#u8) then
                ok { stamped.incarnation.ecn with ece_owed := false } else ok stamped.incarnation.ecn) = ok cleared := by
                dsimp only [cleared]; split <;> rfl
              rw [clearRun, bind_ok]
              refine receive_bind_total (actual := onEcn) ?_ ?_
              · dsimp only [onEcn]
                cases stamped.incarnation.agreed.ecn <;> rfl
              have agreedEta :
                  { stamped.incarnation.agreed with ecn := stamped.incarnation.agreed.ecn } =
                    stamped.incarnation.agreed := rfl
              have markStage : ∃ edited,
                (if ce && acc && onEcn then conn.Conn.refresh_cold_mask iR iM eR eM
                    { stamped with
                      incarnation.agreed := { stamped.incarnation.agreed with ecn := stamped.incarnation.agreed.ecn }
                      incarnation.ecn := { cleared with ece_owed := true } }
                  else ok { stamped with
                    incarnation.agreed := { stamped.incarnation.agreed with ecn := stamped.incarnation.agreed.ecn }
                    incarnation.ecn := cleared }) = ok edited ∧
                edited.state = row.incarnation.state ∧ edited.recv = row.incarnation.recv ∧
                edited.recv_buffer = row.recv_buffer ∧ edited.early = row.early ∧
                edited.incarnation.recv_cold.early_fin = row.incarnation.recv_cold.early_fin ∧
                ColdMaskSound edited := by
                by_cases mark : (ce && acc && onEcn) = true
                · obtain ⟨cm, result, _, sound⟩ := refresh_cold_mask_spec iR iM eR eM
                    { stamped with incarnation.ecn := { cleared with ece_owed := true } }
                  refine ⟨{ stamped with incarnation.ecn := { cleared with ece_owed := true }, incarnation.cold_mask := cm },
                    ?_, stampState, stampRecv, stampBuffer, stampEarly, stampFin, sound⟩
                  simpa only [mark, ↓reduceIte, agreedEta] using result
                · refine ⟨{ stamped with incarnation.ecn := cleared }, ?_, stampState, stampRecv, stampBuffer, stampEarly, stampFin, ?_⟩
                  · simp only [mark, Bool.false_eq_true, ↓reduceIte, agreedEta]
                  · dsimp only [cleared]
                    by_cases clear : (onEcn && ((seg.flags &&& arrive.CWR) != 0#u8)) = true
                    · rw [ite_eq_left clear]
                      exact cold_mask_clear_ece stampSound
                    · rw [ite_eq_right clear]
                      exact stampSound
              obtain ⟨edit, editRun, editState, editRecv, editBuffer, editEarly, editFin, editSound⟩ := markStage
              obtain ⟨final, textRun⟩ := textTotal edit editState editRecv editBuffer editEarly editFin editSound
              rw [editRun, bind_ok, textRun, bind_ok]
              refine receive_bind_exists ?_ ?_
              · by_cases accepted : acc = true
                · rw [ite_eq_left accepted]
                  exact ⟨_, rfl⟩
                · rw [ite_eq_right accepted]
                  cases state : final.incarnation.state <;>
                    simp only [state, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] <;>
                    exact ⟨_, rfl⟩
              · intro debt
                let closed := match debt.incarnation.state with | .Closed => true | _ => false
                refine receive_bind_total (actual := (debt.incarnation.state, closed)) ?_ ?_
                · dsimp only [closed]
                  cases debt.incarnation.state <;> rfl
                simp only [uncurry_apply_pair]
                refine receive_ite_total (fun _ => ⟨_, _, rfl⟩) (fun _ => ?_)
                obtain ⟨u, unpaid, _⟩ := conn_unsent_spec iR iM eR eM debt
                refine receive_bind_total unpaid ?_
                refine receive_bind_exists ?_ ?_
                · cases debt.incarnation.send.fin <;> exact ⟨_, rfl⟩
                · rintro ⟨fin, finTag⟩
                  simp only [uncurry_apply_pair]
                  refine receive_bind_exists ?_ ?_
                  · cases debt.incarnation.resend <;> exact ⟨_, rfl⟩
                  · rintro ⟨resend, resendTag⟩
                    simp only [uncurry_apply_pair]
                    refine receive_bind_exists ?_ ?_
                    · cases debt.incarnation.keep_alive_owed <;> exact ⟨_, rfl⟩
                    · rintro ⟨keepAlive, aliveTag⟩
                      simp only [uncurry_apply_pair]
                      exact receive_ite_total (fun _ => ⟨_, _, rfl⟩) (fun _ => ⟨_, _, rfl⟩)
        · exact ⟨_, _, rfl⟩

#print axioms arrive_open_general_with_total_of_branches

end TcpLayerTopCloseArriveWalk
