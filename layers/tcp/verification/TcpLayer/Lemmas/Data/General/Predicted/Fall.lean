import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # `Conn::arrive_open` outside its header-predicted branches

`Conn::arrive_open` (layers/tcp/src/arrive.rs) computes the header
prediction (`PredHead`): an ESTABLISHED row with no FIN queued or sent, the
idle probe off, nothing held out of order and a nonzero send window, and a
segment whose control bits are exactly ACK among SYN, RST, FIN, URG, ECE,
CWR and ACK, at RCV.NXT, with a nonzero window, Timestamps present when
agreed and PAWS keeping it. It then takes the in-order data branch (`PredData`)
or the pure-ACK branch (`PredAck`); every other segment goes to
`arrive_open_general` on the row as it was.

* `arrive_open_fall`: when neither branch is taken, `arrive_open` answers
  what `arrive_open_general` answers on the same row and segment.

Unfolds only `arrive_open`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralPredictedFall

open TcpLayerArrive (ok_inj bind_ok_inv)

section
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The header prediction of `arrive_open` (arrive.rs `predicted`). -/
structure PredHead (c : conn.Conn B E) (seg : arrive.Seg) : Prop where
  state : c.state = .Established
  flags : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
    arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK
  seq : seq.wire c.recv.next = ok seg.seq
  early : c.early.len = 0#usize
  fin : c.send.fin = .None
  idle : c.idle = .Off
  keep_alive : c.incarnation.last_keep_alive = fictionet_layer_tcp.seq.FAR
  snd_wnd : c.send.window > 0#u64
  seg_wnd : seg.window > 0#u16
  stamps : seg.stamps.isSome = true ∨ c.agreed.stamps = .Off
  paws : arrive.Conn.paws_rejects_fields iR iM eR eM c seg.flags seg.stamps = ok false

/-- The in-order data branch: text acknowledging exactly SND.UNA that fits the
receive window `w` and the ring's room `rm`. -/
structure PredData (c : conn.Conn B E) (seg : arrive.Seg) (w rm : U64) : Prop where
  head : PredHead iR iM eR eM c seg
  text : seg.text > 0#usize
  ack : seq.wire c.send.una = ok seg.ack
  una_le_max : c.send.una ≤ c.send.max
  window : conn.Conn.receive_window iR iM eR eM c = ok w
  text_le_window : UScalar.cast .U64 seg.text ≤ w
  room : conn.Conn.room iR iM eR eM c = ok rm
  text_le_room : UScalar.cast .U64 seg.text ≤ rm

/-- The pure-ACK branch: no text, and an ACK (lifted to `ack`) that advances
SND.UNA within SND.MAX. -/
structure PredAck (c : conn.Conn B E) (seg : arrive.Seg) (ack : U64) : Prop where
  head : PredHead iR iM eR eM c seg
  no_text : ¬ seg.text > 0#usize
  lift : seq.lift_seq c.send.una seg.ack = ok ack
  advances : c.send.una < ack
  within : ack ≤ c.send.max

/-- The row `arrive_open` hands `arrive_open_general` is the row it was given. -/
theorem head_eta (x : conn.Conn B E) :
    ({ x with incarnation := { x.incarnation with
        state := x.state, idle := x.idle,
        agreed := { x.incarnation.agreed with stamps := x.agreed.stamps },
        send := { x.incarnation.send with fin := x.send.fin } } } : conn.Conn B E) = x := rfl

/-- Neither header-predicted branch: `arrive_open` is `arrive_open_general`. -/
theorem arrive_open_fall (c x : conn.Conn B E) (r : arrive.Reply) (seg : arrive.Seg)
    (bytes : Slice U8)
    (hd : ∀ w rm, ¬ PredData iR iM eR eM c seg w rm)
    (ha : ∀ ack, ¬ PredAck iR iM eR eM c seg ack)
    (h : arrive.Conn.arrive_open iR iM eR eM c seg bytes = ok (r, x)) :
    arrive.Conn.arrive_open_general iR iM eR eM c seg bytes = ok (r, x) := by
  unfold arrive.Conn.arrive_open at h
  -- the state test
  obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
  have hS : s = c.state ∧ (b = true → c.state = .Established) := by
    cases hc : c.state <;> simp only [hc] at hsb <;>
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hsb) <;> subst e1 e2 <;> simp
  obtain ⟨rfl, hb⟩ := hS
  simp only [lift, bind_ok] at h
  -- RCV.NXT on the wire
  obtain ⟨i7, hi7, h⟩ := bind_ok_inv h
  -- the FIN test
  obtain ⟨⟨f, b1⟩, hfb, h⟩ := bind_ok_inv h
  have hF : f = c.send.fin ∧ (b1 = true → c.send.fin = .None) := by
    cases hc : c.send.fin <;> simp only [hc] at hfb <;>
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hfb) <;> subst e1 e2 <;> simp
  obtain ⟨rfl, hb1⟩ := hF
  -- the idle test
  obtain ⟨⟨i8, b2⟩, hib, h⟩ := bind_ok_inv h
  have hI : i8 = c.idle ∧ (b2 = true → c.idle = .Off) := by
    cases hc : c.idle <;> simp only [hc] at hib <;>
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hib) <;> subst e1 e2 <;> simp
  obtain ⟨rfl, hb2⟩ := hI
  -- the Timestamps test
  obtain ⟨⟨s1, b4⟩, hsb4, h⟩ := bind_ok_inv h
  have hT : s1 = c.agreed.stamps ∧ (b4 = false → c.agreed.stamps = .Off) := by
    cases hc : c.agreed.stamps <;> simp only [hc] at hsb4 <;>
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hsb4) <;> subst e1 e2 <;> simp
  obtain ⟨rfl, hb4⟩ := hT
  -- PAWS
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  rw [head_eta c] at hb5
  rw [head_eta c] at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hflg⟩, hseq⟩, hearly⟩, hb10⟩, hb20⟩, hka⟩, hsw⟩, hwin⟩, hts⟩, hb50⟩ := hcond
    have hb5f : b5 = false := by simpa using hb50
    have hhead : PredHead iR iM eR eM c seg := by
      refine ⟨hb hb0, hflg, by rw [hseq]; exact hi7, hearly, hb1 hb10, hb2 hb20, hka, hsw, hwin, ?_,
        by rw [← hb5f]; exact hb5⟩
      rcases hts with h1 | h1
      · left; simpa [core.option.Option.is_some] using h1
      · right; apply hb4; simpa using h1
    split at h
    · rename_i htpos
      obtain ⟨i9, hi9, h⟩ := bind_ok_inv h
      obtain ⟨i10, hi10, h⟩ := bind_ok_inv h
      obtain ⟨i11, hi11, h⟩ := bind_ok_inv h
      split at h
      · rename_i hc2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
        obtain ⟨⟨⟨hack, huna⟩, htw⟩, htrm⟩ := hc2
        exact (hd i10 i11 ⟨hhead, htpos, by rw [hack]; exact hi9, huna, hi10, htw, hi11, htrm⟩).elim
      · exact h
    · rename_i htz
      obtain ⟨ack, hack, h⟩ := bind_ok_inv h
      split at h
      · rename_i hc2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
        exact (ha ack ⟨hhead, htz, hack, hc2.1, hc2.2⟩).elim
      · exact h
  · exact h

/-- A backed peer FIN has an early run, so the actual open arrival takes
the general path even if the segment is otherwise header-predictable. -/
theorem arrive_open_with_backed_fin (c final : conn.Conn B E) (reply : arrive.Reply)
    (seg : arrive.Seg) (bytes : Slice U8) (lwE : PoolProofs.Lawful eR eM)
    (backed : ∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val)
    (run : arrive.Conn.arrive_open iR iM eR eM c seg bytes = ok (reply, final)) :
    arrive.Conn.arrive_open_general iR iM eR eM c seg bytes = ok (reply, final) := by
  have heldRuns : c.early.len ≠ 0#usize := by
    intro empty
    obtain ⟨held, member, _⟩ := backed
    simp [TcpLayerSackInv.boardOf, empty] at member
  exact arrive_open_fall iR iM eR eM c final reply seg bytes
    (fun _ _ data => heldRuns data.head.early) (fun _ ack => heldRuns ack.head.early) run

/-- The option-aware arrival also reaches a general receive operation on
a row with a backed FIN. The selected arguments are either the decoded
SACK blocks and CE or the empty SACK list with CE off. -/
theorem arrive_open_options_with_backed_fin
    (c final : conn.Conn B E) (reply : arrive.Reply)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ends : conn.Ends) (ce : Bool) (now : U64) (lwE : PoolProofs.Lawful eR eM)
    (notWaiting : c.state ≠ .TimeWait)
    (inactive : c.state ≠ .SynReceived ∨ c.incarnation.send_cold.crossing ≠ .Awaited)
    (backed : ∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val)
    (run : arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      ok (reply, final)) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
      decoded.options.sack decoded.options.sack_len ce = ok (reply, final) ∨
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false = ok (reply, final) := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec _ _ _ _ c decoded seg bytes ends ce now
    notWaiting inactive] at run
  split_ifs at run
  · exact Or.inl run
  · exact Or.inr (arrive_open_with_backed_fin iR iM eR eM c final reply seg bytes lwE backed run)


#print axioms arrive_open_with_backed_fin
#print axioms arrive_open_options_with_backed_fin

end

end TcpLayerTopDataGeneralPredictedFall
